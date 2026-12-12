'use strict';

const http = require('node:http');
const path = require('node:path');
const fs = require('node:fs');
const { Worker } = require('node:worker_threads');
const { timingSafeEqual } = require('node:crypto');

const PORT = Number.parseInt(process.env.PORT || '3000', 10);
const MAX_BODY_BYTES = 110 * 1024 * 1024;
const WORKER_COUNT = Math.max(1, Math.min(2, Number.parseInt(process.env.WORKERS || '1', 10) || 1));
const TOKEN = process.env.ARENA_TOKEN || '';

class WorkerPool {
  constructor(size) {
    this.queue = [];
    this.nextId = 1;
    this.stopping = false;
    this.workers = Array.from({ length: size }, () => this.createSlot());
  }

  createSlot() {
    const slot = { worker: null, job: null };
    this.startSlot(slot);
    return slot;
  }

  startSlot(slot) {
    if (this.stopping) return;
    const worker = new Worker(path.join(__dirname, 'worker.js'));
    slot.worker = worker;
    worker.on('message', (message) => this.onMessage(slot, message));
    worker.on('error', (error) => this.onFailure(slot, error));
    worker.on('exit', (code) => {
      if (slot.worker !== worker) return;
      slot.worker = null;
      if (code !== 0) {
        this.onFailure(slot, new Error(`Рабочий процесс завершился с кодом ${code}.`));
      } else if (!this.stopping) {
        this.startSlot(slot);
        this.dispatch();
      }
    });
  }

  run(operation, input) {
    return new Promise((resolve, reject) => {
      if (this.queue.length >= this.workers.length * 2 && this.workers.every((slot) => slot.job)) {
        const error = new Error('Сервис занят обработкой других файлов.');
        error.code = 'busy';
        error.statusCode = 503;
        reject(error);
        return;
      }
      this.queue.push({ id: this.nextId++, operation, input, resolve, reject });
      this.dispatch();
    });
  }

  dispatch() {
    for (const slot of this.workers) {
      if (!slot.worker || slot.job || this.queue.length === 0) continue;
      const job = this.queue.shift();
      slot.job = job;
      const transfer = job.input.byteOffset === 0 && job.input.byteLength === job.input.buffer.byteLength
        ? job.input.buffer
        : job.input.slice().buffer;
      // The request buffer is no longer needed by the main thread after it is
      // transferred. This avoids a second 100 MiB copy for arena uploads.
      job.input = null;
      slot.worker.postMessage({ id: job.id, operation: job.operation, input: transfer }, [transfer]);
    }
  }

  onMessage(slot, message) {
    const job = slot.job;
    if (!job || message.id !== job.id) return;
    slot.job = null;
    if (message.error) {
      const error = new Error(message.error.message);
      error.code = message.error.code;
      job.reject(error);
    } else {
      job.resolve(Buffer.from(message.result));
    }
    this.dispatch();
  }

  onFailure(slot, error) {
    if (slot.job) {
      slot.job.reject(error);
      slot.job = null;
    }
    const worker = slot.worker;
    if (worker) {
      slot.worker = null;
      worker.terminate().catch(() => {});
    }
    if (!this.stopping && this.workers.includes(slot)) this.startSlot(slot);
    this.dispatch();
  }

  close() {
    this.stopping = true;
    for (const slot of this.workers) slot.worker?.terminate();
  }
}

const pool = new WorkerPool(WORKER_COUNT);

function sendJson(response, status, value) {
  const body = Buffer.from(JSON.stringify(value));
  response.writeHead(status, {
    'Content-Type': 'application/json; charset=utf-8',
    'Content-Length': body.length,
    'Cache-Control': 'no-store',
  });
  response.end(body);
}

function allowCors(request, response) {
  response.setHeader('Access-Control-Allow-Origin', '*');
  response.setHeader('Access-Control-Allow-Methods', 'GET, POST, OPTIONS');
  response.setHeader('Access-Control-Allow-Headers', 'Authorization, Content-Type, X-Arena-File, X-Arena-Size, X-Arena-Run, X-Arena-Spec, X-Arena-Mode, X-Arena-Seq');
  response.setHeader('Access-Control-Max-Age', '600');
  if (request.method === 'OPTIONS') {
    response.writeHead(204);
    response.end();
    return true;
  }
  return false;
}

function isAuthorized(request) {
  if (!TOKEN) return true;
  const match = /^Bearer\s+(.+)$/i.exec(request.headers.authorization || '');
  if (!match) return false;
  const actual = Buffer.from(match[1]);
  const expected = Buffer.from(TOKEN);
  return actual.length === expected.length && timingSafeEqual(actual, expected);
}

async function readBody(request) {
  const statedLength = Number(request.headers['content-length']);
  if (Number.isFinite(statedLength) && statedLength > MAX_BODY_BYTES) {
    const error = new Error('Размер запроса превышает 110 МиБ.');
    error.statusCode = 413;
    throw error;
  }
  const chunks = [];
  let total = 0;
  for await (const chunk of request) {
    total += chunk.length;
    if (total > MAX_BODY_BYTES) {
      const error = new Error('Размер запроса превышает 110 МиБ.');
      error.statusCode = 413;
      throw error;
    }
    chunks.push(chunk);
  }
  const body = new Uint8Array(total);
  let offset = 0;
  for (const chunk of chunks) {
    body.set(chunk, offset);
    offset += chunk.length;
  }
  return body;
}

const server = http.createServer(async (request, response) => {
  if (allowCors(request, response)) return;
  const url = new URL(request.url, 'http://localhost');

  if (request.method === 'GET' && url.pathname === '/v1/health') {
    return sendJson(response, 200, { status: 'ok' });
  }
  if (request.method === 'GET' && url.pathname === '/v1/info') {
    return sendJson(response, 200, {
      name: 'Свой архиватор',
      version: '1.0.0',
      project: 'svoi-arhivator',
      specVersion: 'v1',
    });
  }
  if (request.method === 'GET' && (url.pathname === '/README.md' || url.pathname === '/openapi.yaml')) {
    const filename = url.pathname === '/README.md' ? 'README.md' : 'openapi.yaml';
    const contentType = filename.endsWith('.yaml') ? 'text/yaml; charset=utf-8' : 'text/markdown; charset=utf-8';
    response.writeHead(200, { 'Content-Type': contentType, 'Cache-Control': 'no-store' });
    return response.end(fs.readFileSync(path.join(__dirname, filename)));
  }
  if (request.method === 'GET' && url.pathname === '/') {
    response.writeHead(200, { 'Content-Type': 'text/html; charset=utf-8', 'Cache-Control': 'no-store' });
    return response.end(fs.readFileSync(path.join(__dirname, 'public', 'index.html')));
  }

  const operation = request.method === 'POST' && url.pathname === '/v1/compress'
    ? 'compress'
    : request.method === 'POST' && url.pathname === '/v1/decompress'
      ? 'decompress'
      : null;
  if (!operation) return sendJson(response, 404, { error: { code: 'not_found', message: 'Метод не найден.' } });
  if (!isAuthorized(request)) return sendJson(response, 401, { error: { code: 'unauthorized', message: 'Неверный или отсутствующий Bearer-токен.' } });

  const contentType = (request.headers['content-type'] || '').split(';')[0].trim().toLowerCase();
  if (contentType && contentType !== 'application/octet-stream') {
    return sendJson(response, 415, { error: { code: 'unsupported_media_type', message: 'Ожидается application/octet-stream.' } });
  }

  try {
    const input = await readBody(request);
    if (operation === 'compress' && request.headers['x-arena-size'] !== undefined) {
      const expected = Number(request.headers['x-arena-size']);
      if (Number.isSafeInteger(expected) && expected !== input.length) {
        return sendJson(response, 400, { error: { code: 'size_mismatch', message: 'X-Arena-Size не совпадает с размером тела.' } });
      }
    }
    const result = await pool.run(operation, input);
    response.writeHead(200, {
      'Content-Type': 'application/octet-stream',
      'Content-Length': result.length,
      'Cache-Control': 'no-store',
      'X-Content-Type-Options': 'nosniff',
    });
    response.end(result);
  } catch (error) {
    if (response.headersSent) return response.destroy();
    const status = error.statusCode || (error.code === 'bad_archive' ? 400 : 500);
    sendJson(response, status, {
      error: {
        code: error.code || 'internal_error',
        message: error.message || 'Внутренняя ошибка сервиса.',
      },
    });
  }
});

server.requestTimeout = 0;
server.headersTimeout = 60_000;
server.keepAliveTimeout = 5_000;
server.listen(PORT, '0.0.0.0', () => {
  console.log(`Свой архиватор слушает порт ${PORT}; рабочих потоков: ${WORKER_COUNT}.`);
  if (TOKEN) console.log('Защита API Bearer-токеном включена.');
});

function shutdown() {
  server.close(() => process.exit(0));
  pool.close();
  setTimeout(() => process.exit(1), 5_000).unref();
}

process.on('SIGINT', shutdown);
process.on('SIGTERM', shutdown);
