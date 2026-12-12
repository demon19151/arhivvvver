'use strict';

const test = require('node:test');
const assert = require('node:assert/strict');
const { randomBytes } = require('node:crypto');
const { compressBuffer, decompressBuffer, inspectArchive } = require('../codec');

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

test('случайные байты остаются самодостаточным архивом', () => {
  const source = randomBytes(64 * 1024);
  const archive = roundTrip(source);
  assert.ok(archive.length <= 2 * source.length + 1024);
});

test('некорректный архив отклоняется', () => {
  assert.throws(() => decompressBuffer(Buffer.from([0xff, 0xff])), { code: 'bad_archive' });
  const archive = compressBuffer(Buffer.from('контрольная сумма'));
  archive[archive.length - 1] ^= 1;
  assert.throws(() => decompressBuffer(archive), { code: 'bad_archive' });
});
