'use strict';

const test = require('node:test');
const assert = require('node:assert/strict');
const { randomBytes } = require('node:crypto');
const fs = require('node:fs');
const path = require('node:path');
const vm = require('node:vm');
const { compressBuffer, decompressBuffer, inspectArchive, applyStridePredictor } = require('../codec');

function roundTrip(input) {
  const archive = compressBuffer(input);
  const output = decompressBuffer(archive);
  assert.deepEqual(output, input);
  assert.equal(inspectArchive(archive).size, input.length);
  return archive;
}

test('пустой файл и файлы из одного байта', () => {
  roundTrip(Buffer.alloc(0));
  roundTrip(Buffer.from([0]));
  roundTrip(Buffer.from([255]));
  roundTrip(Buffer.alloc(126, 7));
  roundTrip(Buffer.alloc(254, 8));
  roundTrip(Buffer.alloc(255, 9));
  roundTrip(Buffer.alloc(65535, 10));
});

test('текст, таблица и повторяющиеся двоичные данные', () => {
  const text = Buffer.from(('Строка,значение,описание\n' + 'архиватор,42,проверка без потерь\n').repeat(6000));
  const csv = Buffer.from(('id;name;value\n17;alpha;0.125\n18;beta;0.25\n').repeat(5000));
  const binary = Buffer.alloc(128 * 1024);
  for (let i = 0; i < binary.length; i++) binary[i] = (i * 13 + (i >>> 7)) & 0xff;
  const textArchive = roundTrip(text);
  roundTrip(csv);
  roundTrip(binary);
  assert.ok(textArchive.length < text.length / 3, `Ожидалось сжатие текста: ${textArchive.length}/${text.length}`);
});

test('разность и XOR-предикторы для бинарных потоков', () => {
  const counter = Buffer.alloc(256 * 1024);
  const xorPattern = Buffer.alloc(256 * 1024);
  for (let i = 0; i < counter.length; i++) {
    counter[i] = i & 0xff;
    xorPattern[i] = (i ^ (i >>> 8) ^ (i >>> 16)) & 0xff;
  }
  const deltaArchive = roundTrip(counter);
  const xorArchive = roundTrip(xorPattern);
  assert.ok(deltaArchive.length < counter.length / 100);
  assert.ok(xorArchive.length < xorPattern.length / 20);
});

test('транспонирование повторяющихся бинарных записей', () => {
  const records = Buffer.alloc(2048 * 32);
  let state = 0x12345678;
  const nextRandom = () => {
    state = (Math.imul(state, 1664525) + 1013904223) >>> 0;
    return state;
  };
  for (let index = 0; index < 2048; index++) {
    const offset = index * 32;
    records.writeUInt32LE(index, offset);
    records.writeUInt32LE(nextRandom(), offset + 4);
    records.writeUInt16LE(index % 17, offset + 8);
    records.writeUInt16LE(index % 365, offset + 10);
    records.writeUInt32LE(1700000000 + index * 60, offset + 12);
    records.writeUInt32LE(nextRandom() % 1000000, offset + 16);
    records[offset + 20] = nextRandom() % 6;
    records[offset + 21] = nextRandom() % 4;
    records.writeUInt16LE(nextRandom() % 4096, offset + 22);
    records.writeUInt32LE(nextRandom(), offset + 24);
    records.writeUInt32LE(index % 10000, offset + 28);
  }
  const archive = roundTrip(records);
  assert.ok(archive.length < records.length * 0.4, `Ожидалось сжатие колонковых записей: ${archive.length}/${records.length}`);
  assert.ok([2, 3, 7].includes(inspectArchive(archive).codec));
});

test('stride-предиктор сохраняет произвольную соль перед таблицей записей', () => {
  const salt = randomBytes(16);
  const body = Buffer.alloc(1024 * 32);
  for (let record = 0; record < 1024; record++) {
    const offset = record * 32;
    body.writeUInt32LE(record, offset);
    body.writeUInt32LE((record * 17) % 257, offset + 4);
    body.writeUInt32LE(Math.floor((record % 1000) * 1.25 * 100), offset + 8);
    body.writeUInt32LE(1700000000 + record * 60, offset + 12);
    body.writeUInt32LE((record % 13) * 999, offset + 16);
    body[offset + 20] = record % 5;
    body[offset + 21] = (record % 7) << 2;
  }
  const source = Buffer.concat([salt, body]);
  roundTrip(source);
});

test('stride-анализатор корректно обрабатывает большие смещения записей', () => {
  const salt = randomBytes(16);
  const body = Buffer.alloc(4096 * 32);
  for (let record = 0; record < 4096; record++) {
    const offset = record * 32;
    body.writeUInt32LE(record, offset);
    body.writeUInt32LE((record * 7919) % 65536, offset + 4);
    body.writeUInt32LE((record % 1000) * 17, offset + 8);
    body.writeUInt32LE(1700000000 + record * 13, offset + 12);
    body[offset + 16] = record % 7;
    body[offset + 17] = record % 11;
  }
  const source = Buffer.concat([salt, body]);
  roundTrip(source);
});

test('анализатор находит 32-байтовые записи после 16-байтового префикса', () => {
  const salt = randomBytes(16);
  const body = Buffer.alloc(1024 * 32);
  let state = 0x723a3419;
  const nextRandom = () => {
    state = (Math.imul(state, 1664525) + 1013904223) >>> 0;
    return state;
  };
  for (let record = 0; record < 1024; record++) {
    const offset = record * 32;
    body.writeUInt32LE(record, offset);
    body.writeUInt32LE(nextRandom() % 65536, offset + 4);
    body.writeUInt32LE((record % 1000) * 17, offset + 8);
    body.writeUInt32LE(1700000000 + record * 13, offset + 12);
    body[offset + 16] = record % 7;
    body[offset + 17] = record % 11;
    body.writeUInt16LE(record % 4096, offset + 18);
    body.writeUInt32LE(nextRandom(), offset + 20);
    body.writeUInt32LE(record % 9999, offset + 24);
    body.writeUInt32LE(record % 100, offset + 28);
  }
  const source = Buffer.concat([salt, body]);
  const archive = roundTrip(source);
  assert.ok(archive.length < source.length / 3, `Ожидалось сжатие записей после соли: ${archive.length}/${source.length}`);
});

test('двухступенчатый predictor-chain сохраняет байты и уменьшает размер записей', () => {
  const records = Buffer.alloc(1024 * 32);
  let state = 0x12345678;
  const nextRandom = () => {
    state = (Math.imul(state, 1664525) + 1013904223) >>> 0;
    return state;
  };
  for (let index = 0; index < 1024; index++) {
    const offset = index * 32;
    records.writeUInt32LE(index, offset);
    records.writeUInt32LE(nextRandom(), offset + 4);
    records.writeUInt16LE(index % 17, offset + 8);
    records.writeUInt16LE(index % 365, offset + 10);
    records.writeUInt32LE(1700000000 + index * 60, offset + 12);
    records.writeUInt32LE(nextRandom() % 1000000, offset + 16);
    records[offset + 20] = nextRandom() % 6;
    records[offset + 21] = nextRandom() % 4;
    records.writeUInt16LE(nextRandom() % 4096, offset + 22);
    records.writeUInt32LE(nextRandom(), offset + 24);
    records.writeUInt32LE(index % 10000, offset + 28);
  }
  const archive = roundTrip(records);
  assert.ok(archive.length < records.length * 0.4, `Ожидалось сжатие chain-записей: ${archive.length}/${records.length}`);
});

test('распаковщик сохраняет совместимость со старым форматом stride', () => {
  const zlib = require('node:zlib');
  const source = Buffer.from('ABC'.repeat(4096));
  const currentArchive = compressBuffer(source);
  const transformed = applyStridePredictor(source, 3, 2, false);
  const legacyCompressed = zlib.brotliCompressSync(transformed, {
    params: {
      [zlib.constants.BROTLI_PARAM_QUALITY]: 5,
      [zlib.constants.BROTLI_PARAM_LGWIN]: 10,
    },
  });
  const payload = Buffer.allocUnsafe(3 + legacyCompressed.length);
  payload.writeUInt16LE(3, 0);
  payload[2] = 2;
  legacyCompressed.copy(payload, 3);
  const archive = Buffer.allocUnsafe(16 + payload.length);
  archive.write('SARC', 0, 'ascii');
  archive[4] = 1;
  archive[5] = 3;
  archive[6] = 0;
  archive[7] = 0;
  archive.writeUInt32LE(source.length, 8);
  archive.writeUInt32LE(currentArchive.readUInt32LE(12), 12);
  payload.copy(archive, 16);
  assert.deepEqual(decompressBuffer(archive), source);
});

test('случайные байты остаются самодостаточным архивом', () => {
  const source = randomBytes(64 * 1024);
  const archive = roundTrip(source);
  assert.ok(archive.length <= 2 * source.length + 1024);
});

test('большой случайный файл быстро уходит в RAW без дорогих predictor-проходов', () => {
  const source = randomBytes(8 * 1024 * 1024);
  const started = performance.now();
  const archive = compressBuffer(source);
  const elapsed = performance.now() - started;
  assert.equal(inspectArchive(archive).codec, 0);
  assert.ok(archive.length <= source.length + 1024);
  assert.ok(elapsed < 5000, `Случайный файл 8 МиБ занял ${elapsed.toFixed(0)} мс`);
  assert.deepEqual(decompressBuffer(archive), source);
});

test('sparse-кодек эффективно хранит нулевой файл с солью в начале', () => {
  const source = Buffer.alloc(256 * 1024);
  randomBytes(16).copy(source);
  const archive = roundTrip(source);
  assert.ok(archive.length < 256, `Ожидался компактный архив для salt+zeros: ${archive.length} байт`);
});

test('некорректный архив отклоняется', () => {
  assert.throws(() => decompressBuffer(Buffer.from([0xff, 0xff])), { code: 'bad_archive' });
  const archive = compressBuffer(Buffer.from('контрольная сумма'));
  archive[archive.length - 1] ^= 1;
  assert.throws(() => decompressBuffer(archive), { code: 'bad_archive' });
});

test('веб-страница собирает один архив для нескольких файлов', async () => {
  const html = fs.readFileSync(path.join(__dirname, '..', 'public', 'index.html'), 'utf8');
  const script = html.match(/<script>([\s\S]*?)<\/script>/)?.[1];
  assert.ok(script, 'Веб-страница должна содержать клиентский скрипт.');
  assert.match(script, /buildMultiFileBundle\(files\)/);
  assert.match(script, /архив-\$\{files\.length\}-файлов\.sarc/);

  const elements = new Map();
  const document = {
    getElementById(id) {
      if (!elements.has(id)) {
        elements.set(id, {
          files: [],
          addEventListener() {},
          classList: { add() {}, remove() {} },
        });
      }
      return elements.get(id);
    },
  };
  const context = vm.createContext({
    document,
    Blob,
    File,
    TextEncoder,
    TextDecoder,
    Uint8Array,
    DataView,
    Array,
    Error,
    Math,
    Number,
    String,
    setTimeout,
    URL,
  });
  vm.runInContext(`${script}\nglobalThis.__codecTest = { buildMultiFileBundle, unpackMultiFileBundle };`, context);
  const files = [
    new File([Buffer.from('первый файл\0с бинарными данными')], 'первая.txt'),
    new File([randomBytes(257)], 'вторая.bin'),
    new File([Buffer.from('third repeated '.repeat(80))], 'third.csv'),
  ];
  const bundle = context.__codecTest.buildMultiFileBundle(files);
  const restored = await context.__codecTest.unpackMultiFileBundle(bundle);
  assert.equal(restored.length, files.length);
  for (let index = 0; index < files.length; index++) {
    assert.equal(restored[index].name, files[index].name);
    assert.deepEqual(Buffer.from(await restored[index].blob.arrayBuffer()), Buffer.from(await files[index].arrayBuffer()));
  }
});

test('Docker Compose настроен для production-запуска сервиса', () => {
  const compose = fs.readFileSync(path.join(__dirname, '..', 'docker-compose.yml'), 'utf8');
  const dockerfile = fs.readFileSync(path.join(__dirname, '..', 'Dockerfile'), 'utf8');
  const envExample = fs.readFileSync(path.join(__dirname, '..', '.env.example'), 'utf8');
  assert.match(compose, /dockerfile:\s*Dockerfile/);
  assert.match(compose, /restart:\s*unless-stopped/);
  assert.match(compose, /HTTP_PORT/);
  assert.match(compose, /ARENA_TOKEN/);
  assert.match(dockerfile, /CMD \["node", "server\.js"\]/);
  assert.match(envExample, /HTTP_PORT=3000/);
});
