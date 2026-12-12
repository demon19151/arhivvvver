'use strict';

const {
  brotliCompressSync,
  brotliDecompressSync,
  constants: zlibConstants,
} = require('node:zlib');
const { randomBytes } = require('node:crypto');

const MAGIC = Buffer.from('SARC');
const VERSION = 1;
const HEADER_SIZE = 16;
const CODEC_RAW = 0;
const CODEC_BROTLI = 1;
const CODEC_LZH = 2;
const FLAG_BMP_DELTA = 1;
const FLAG_BYTE_DELTA = 2;
const FLAG_BYTE_XOR = 4;
const KNOWN_FLAGS = FLAG_BMP_DELTA | FLAG_BYTE_DELTA | FLAG_BYTE_XOR;
const SHORT_RAW_MARKER = 0xff;
const MAX_OUTPUT_SIZE = 110 * 1024 * 1024;
// The LZ distance is stored in two bytes, so the representable window is
// 65,536 bytes (the encoded distance is distance - 1).
const WINDOW_SIZE = 1 << 16;
const HASH_SIZE = 1 << 18;
const MAX_CODE_LENGTH = 15;

class ArchiveError extends Error {
  constructor(message) {
    super(message);
    this.name = 'ArchiveError';
    this.code = 'bad_archive';
  }
}

function crc32(data) {
  let crc = 0xffffffff;
  for (let i = 0; i < data.length; i++) {
    crc = CRC_TABLE[(crc ^ data[i]) & 0xff] ^ (crc >>> 8);
  }
  return (crc ^ 0xffffffff) >>> 0;
}

const CRC_TABLE = (() => {
  const table = new Uint32Array(256);
  for (let n = 0; n < 256; n++) {
    let value = n;
    for (let bit = 0; bit < 8; bit++) {
      value = value & 1 ? 0xedb88320 ^ (value >>> 1) : value >>> 1;
    }
    table[n] = value >>> 0;
  }
  return table;
})();

function makeArchive(source, codec, flags, payload, checksum = crc32(source)) {
  const result = Buffer.allocUnsafe(HEADER_SIZE + payload.length);
  MAGIC.copy(result, 0);
  result[4] = VERSION;
  result[5] = codec;
  result[6] = flags;
  result[7] = 0;
  result.writeUInt32LE(source.length, 8);
  result.writeUInt32LE(checksum, 12);
  payload.copy(result, HEADER_SIZE);
  return result;
}

// Tiny files are dominated by metadata.  A one-byte length prefix is enough
// for raw files up to 126 bytes.  0xff introduces a two-byte form up to 254
// bytes and a four-byte form up to 65,535 bytes.  A CRC is kept after the
// payload, so the compact form still detects accidental damage.  The first
// byte can never be the SARC magic, so this representation is unambiguous.
function makeShortRawArchive(source) {
  const header = source.length <= 126
    ? Buffer.from([0x80 | source.length])
    : source.length <= 254
      ? Buffer.from([SHORT_RAW_MARKER, source.length])
      : Buffer.from([SHORT_RAW_MARKER, SHORT_RAW_MARKER, source.length & 0xff, source.length >>> 8]);
  const checksum = Buffer.allocUnsafe(4);
  checksum.writeUInt32LE(crc32(source), 0);
  return Buffer.concat([header, source, checksum]);
}

function inspectArchive(archive) {
  if (!Buffer.isBuffer(archive)) archive = Buffer.from(archive);
  if (archive.length > 0 && archive[0] >= 0x80 && !archive.subarray(0, 4).equals(MAGIC)) {
    const extended = archive[0] === SHORT_RAW_MARKER && archive.length >= 2 && archive[1] === SHORT_RAW_MARKER;
    const headerSize = archive[0] === SHORT_RAW_MARKER ? (extended ? 4 : 2) : 1;
    if (archive.length < headerSize + 4) throw new ArchiveError('Обрезан компактный архив.');
    const size = extended ? archive.readUInt16LE(2) : archive[0] === SHORT_RAW_MARKER ? archive[1] : archive[0] & 0x7f;
    if (archive.length !== headerSize + size + 4) throw new ArchiveError('Размер компактного архива не совпадает с заголовком.');
    return {
      codec: CODEC_RAW,
      flags: 0,
      size,
      crc: archive.readUInt32LE(archive.length - 4),
      payload: archive.subarray(headerSize, archive.length - 4),
      short: true,
    };
  }
  if (archive.length < HEADER_SIZE || !archive.subarray(0, 4).equals(MAGIC)) {
    throw new ArchiveError('Неверная сигнатура архива.');
  }
  if (archive[4] !== VERSION) throw new ArchiveError('Версия архива не поддерживается.');
  if (archive[7] !== 0 || (archive[6] & ~KNOWN_FLAGS) !== 0) {
    throw new ArchiveError('В архиве указаны неизвестные параметры.');
  }
  if (archive[6] && (archive[6] & (archive[6] - 1))) {
    throw new ArchiveError('В архиве указано несколько несовместимых фильтров.');
  }
  const size = archive.readUInt32LE(8);
  if (size > MAX_OUTPUT_SIZE) throw new ArchiveError('Размер распаковки превышает допустимый.');
  return {
    codec: archive[5],
    flags: archive[6],
    size,
    crc: archive.readUInt32LE(12),
    payload: archive.subarray(HEADER_SIZE),
  };
}

function isTextLike(data) {
  const length = Math.min(data.length, 32768);
  if (length === 0) return false;
  let suspicious = 0;
  for (let i = 0; i < length; i++) {
    const byte = data[i];
    if (byte === 0 || (byte < 9) || (byte > 13 && byte < 32)) suspicious++;
  }
  return suspicious / length < 0.015;
}

function findBmpLayout(data) {
  if (data.length < 54 || data[0] !== 0x42 || data[1] !== 0x4d) return null;
  const pixelOffset = data.readUInt32LE(10);
  const dibSize = data.readUInt32LE(14);
  if (dibSize < 40 || pixelOffset >= data.length) return null;
  const width = data.readInt32LE(18);
  const signedHeight = data.readInt32LE(22);
  const bitsPerPixel = data.readUInt16LE(28);
  const compression = data.readUInt32LE(30);
  if (width <= 0 || signedHeight === 0 || ![24, 32].includes(bitsPerPixel) || compression !== 0) return null;
  const height = Math.abs(signedHeight);
  const bytesPerPixel = bitsPerPixel >>> 3;
  const rowSize = Math.floor((width * bitsPerPixel + 31) / 32) * 4;
  if (!Number.isSafeInteger(rowSize) || pixelOffset + rowSize * height > data.length) return null;
  return { pixelOffset, rowSize, height, bytesPerPixel };
}

function applyBmpDelta(data, layout, reverse) {
  const out = Buffer.from(data);
  const { pixelOffset, rowSize, height, bytesPerPixel } = layout;
  for (let row = 0; row < height; row++) {
    const start = pixelOffset + row * rowSize;
    if (reverse) {
      for (let i = start + bytesPerPixel; i < start + rowSize; i++) {
        out[i] = (out[i] + out[i - bytesPerPixel]) & 0xff;
      }
    } else {
      for (let i = start + rowSize - 1; i >= start + bytesPerPixel; i--) {
        out[i] = (out[i] - out[i - bytesPerPixel]) & 0xff;
      }
    }
  }
  return out;
}

// Reversible predictors for binary streams.  The forward pass runs backwards
// so that every difference is calculated from the original neighbouring byte.
function applyByteDelta(data, reverse) {
  const out = Buffer.from(data);
  if (reverse) {
    for (let i = 1; i < out.length; i++) out[i] = (out[i] + out[i - 1]) & 0xff;
  } else {
    for (let i = out.length - 1; i >= 1; i--) out[i] = (out[i] - out[i - 1]) & 0xff;
  }
  return out;
}

function applyByteXor(data, reverse) {
  const out = Buffer.from(data);
  if (reverse) {
    for (let i = 1; i < out.length; i++) out[i] ^= out[i - 1];
  } else {
    for (let i = out.length - 1; i >= 1; i--) out[i] ^= out[i - 1];
  }
  return out;
}

function predictorLooksPromising(data) {
  if (data.length < 1024) return true;
  const sampleLength = Math.min(data.length - 1, 262144);
  const step = Math.max(1, Math.floor((data.length - 1) / sampleLength));
  const deltaCounts = new Uint32Array(256);
  const xorCounts = new Uint32Array(256);
  let samples = 0;
  for (let position = step; position < data.length && samples < sampleLength; position += step) {
    const current = data[position];
    const previous = data[position - 1];
    deltaCounts[(current - previous) & 0xff]++;
    xorCounts[current ^ previous]++;
    samples++;
  }
  let deltaPeak = 0;
  let xorPeak = 0;
  for (let value = 0; value < 256; value++) {
    deltaPeak = Math.max(deltaPeak, deltaCounts[value]);
    xorPeak = Math.max(xorPeak, xorCounts[value]);
  }
  // Uniform random data usually has a peak around 0.4%.  A 1.2% peak gives
  // structured binary streams a chance without spending extra passes on noise.
  return deltaPeak / samples >= 0.012 || xorPeak / samples >= 0.012;
}

function pushByte(state, value) {
  if (state.length === state.buffer.length) {
    const next = Buffer.allocUnsafe(Math.max(1024, state.buffer.length * 2));
    state.buffer.copy(next, 0, 0, state.length);
    state.buffer = next;
  }
  state.buffer[state.length++] = value;
}

function hash3(data, position) {
  return (((data[position] * 251 + data[position + 1]) * 251 + data[position + 2]) & (HASH_SIZE - 1));
}

function buildTokenStream(input) {
  const heads = new Int32Array(HASH_SIZE);
  heads.fill(-1);
  const previous = new Int32Array(WINDOW_SIZE);
  previous.fill(-1);
  const state = { buffer: Buffer.allocUnsafe(Math.max(1024, input.length + 64)), length: 0 };

  function insert(position) {
    if (position + 2 >= input.length) return;
    const hash = hash3(input, position);
    const slot = position & (WINDOW_SIZE - 1);
    previous[slot] = heads[hash];
    heads[hash] = position;
  }

  let position = 0;
  while (position < input.length) {
    let bestLength = 0;
    let bestDistance = 0;

    if (position + 2 < input.length) {
      const hash = hash3(input, position);
      let candidate = heads[hash];
      const maxLength = Math.min(258, input.length - position);
      let attempts = 0;
      while (candidate >= 0 && position - candidate <= WINDOW_SIZE && attempts < 48) {
        const distance = position - candidate;
        if (input[candidate] === input[position]
          && input[candidate + 1] === input[position + 1]
          && input[candidate + 2] === input[position + 2]) {
          let length = 3;
          while (length < maxLength && input[candidate + length] === input[position + length]) length++;
          if (length > bestLength) {
            bestLength = length;
            bestDistance = distance;
            if (length === maxLength) break;
          }
        }
        candidate = previous[candidate & (WINDOW_SIZE - 1)];
        attempts++;
      }
    }

    if (bestLength >= 4) {
      pushByte(state, 0xff);
      pushByte(state, bestLength - 3);
      const encodedDistance = bestDistance - 1;
      pushByte(state, encodedDistance & 0xff);
      pushByte(state, encodedDistance >>> 8);
      const end = position + bestLength;
      while (position < end) insert(position++);
    } else {
      const value = input[position];
      pushByte(state, value);
      if (value === 0xff) pushByte(state, 0);
      insert(position++);
    }
  }
  return state.buffer.subarray(0, state.length);
}

class MinHeap {
  constructor() { this.items = []; }
  static less(a, b) { return a.frequency < b.frequency || (a.frequency === b.frequency && a.order < b.order); }
  push(value) {
    const items = this.items;
    let i = items.length;
    items.push(value);
    while (i > 0) {
      const parent = (i - 1) >>> 1;
      if (!MinHeap.less(value, items[parent])) break;
      items[i] = items[parent];
      i = parent;
    }
    items[i] = value;
  }
  pop() {
    const items = this.items;
    const root = items[0];
    const last = items.pop();
    if (items.length) {
      let i = 0;
      while (true) {
        const left = i * 2 + 1;
        if (left >= items.length) break;
        const right = left + 1;
        const child = right < items.length && MinHeap.less(items[right], items[left]) ? right : left;
        if (!MinHeap.less(items[child], last)) break;
        items[i] = items[child];
        i = child;
      }
      items[i] = last;
    }
    return root;
  }
  get length() { return this.items.length; }
}

function createCodeLengths(frequencies) {
  const heap = new MinHeap();
  for (let symbol = 0; symbol < 256; symbol++) {
    if (frequencies[symbol]) heap.push({ frequency: frequencies[symbol], order: symbol, symbol, left: null, right: null });
  }
  const lengths = new Uint8Array(256);
  if (heap.length === 0) return lengths;
  if (heap.length === 1) {
    lengths[heap.pop().symbol] = 1;
    return lengths;
  }

  let order = 256;
  while (heap.length > 1) {
    const left = heap.pop();
    const right = heap.pop();
    heap.push({
      frequency: left.frequency + right.frequency,
      order: Math.min(left.order, right.order),
      symbol: -1,
      left,
      right,
    });
    order++;
  }

  const counts = new Uint16Array(MAX_CODE_LENGTH + 1);
  const leaves = [];
  const stack = [[heap.pop(), 0]];
  let overflow = 0;
  while (stack.length) {
    const [node, depth] = stack.pop();
    if (node.symbol >= 0) {
      const boundedDepth = Math.min(depth, MAX_CODE_LENGTH);
      lengths[node.symbol] = boundedDepth;
      counts[boundedDepth]++;
      leaves.push({ symbol: node.symbol, frequency: node.frequency });
      if (depth > MAX_CODE_LENGTH) overflow++;
    } else {
      stack.push([node.right, depth + 1], [node.left, depth + 1]);
    }
  }

  while (overflow > 0) {
    let bits = MAX_CODE_LENGTH - 1;
    while (bits > 0 && counts[bits] === 0) bits--;
    if (bits === 0 || counts[MAX_CODE_LENGTH] === 0) throw new Error('Не удалось ограничить длины кодов Хаффмана.');
    counts[bits]--;
    counts[bits + 1] += 2;
    counts[MAX_CODE_LENGTH]--;
    overflow -= 2;
  }

  if (leaves.some((leaf) => lengths[leaf.symbol] > MAX_CODE_LENGTH)) {
    throw new Error('Некорректная длина кода Хаффмана.');
  }
  leaves.sort((a, b) => a.frequency - b.frequency || a.symbol - b.symbol);
  let index = 0;
  for (let bits = MAX_CODE_LENGTH; bits >= 1; bits--) {
    for (let count = 0; count < counts[bits]; count++) {
      if (index >= leaves.length) throw new Error('Некорректное дерево Хаффмана.');
      lengths[leaves[index++].symbol] = bits;
    }
  }
  if (index !== leaves.length) throw new Error('Некорректное дерево Хаффмана.');
  return lengths;
}

function makeCanonicalCodes(lengths) {
  const counts = new Uint16Array(MAX_CODE_LENGTH + 1);
  for (let symbol = 0; symbol < 256; symbol++) if (lengths[symbol]) counts[lengths[symbol]]++;
  const nextCode = new Uint16Array(MAX_CODE_LENGTH + 1);
  let code = 0;
  for (let bits = 1; bits <= MAX_CODE_LENGTH; bits++) {
    code = (code + counts[bits - 1]) << 1;
    nextCode[bits] = code;
  }
  const codes = new Uint16Array(256);
  for (let symbol = 0; symbol < 256; symbol++) {
    const length = lengths[symbol];
    if (length) codes[symbol] = nextCode[length]++;
  }
  return codes;
}

function encodeHuffman(tokens) {
  const frequencies = new Uint32Array(256);
  for (let i = 0; i < tokens.length; i++) frequencies[tokens[i]]++;
  const lengths = createCodeLengths(frequencies);
  const codes = makeCanonicalCodes(lengths);

  let runs = 0;
  for (let i = 0; i < 256;) {
    const value = lengths[i];
    let end = i + 1;
    while (end < 256 && lengths[end] === value && end - i < 65535) end++;
    runs++;
    i = end;
  }

  const header = Buffer.allocUnsafe(6 + runs * 3);
  header.writeUInt32LE(tokens.length, 0);
  header.writeUInt16LE(runs, 4);
  let offset = 6;
  for (let i = 0; i < 256;) {
    const value = lengths[i];
    let end = i + 1;
    while (end < 256 && lengths[end] === value && end - i < 65535) end++;
    header[offset++] = value;
    header.writeUInt16LE(end - i, offset);
    offset += 2;
    i = end;
  }

  let bitBuffer = 0;
  let bitCount = 0;
  let totalBits = 0;
  for (let symbol = 0; symbol < 256; symbol++) totalBits += frequencies[symbol] * lengths[symbol];
  const packed = Buffer.allocUnsafe(Math.ceil(totalBits / 8) + 1);
  let packedLength = 0;
  for (let i = 0; i < tokens.length; i++) {
    const symbol = tokens[i];
    const length = lengths[symbol];
    bitBuffer = (bitBuffer << length) | codes[symbol];
    bitCount += length;
    while (bitCount >= 8) {
      bitCount -= 8;
      packed[packedLength++] = (bitBuffer >>> bitCount) & 0xff;
      bitBuffer &= (1 << bitCount) - 1;
    }
  }
  if (bitCount) packed[packedLength++] = (bitBuffer << (8 - bitCount)) & 0xff;

  return Buffer.concat([header.subarray(0, offset), packed.subarray(0, packedLength)]);
}

function compressLzh(input) {
  if (input.length === 0) return null;
  const tokens = buildTokenStream(input);
  return encodeHuffman(tokens);
}

function decodeHuffman(payload, maxTokenLength = MAX_OUTPUT_SIZE * 2) {
  if (payload.length < 6) throw new ArchiveError('Повреждён поток Хаффмана.');
  const tokenLength = payload.readUInt32LE(0);
  const runCount = payload.readUInt16LE(4);
  if (tokenLength > maxTokenLength || runCount === 0 || runCount > 256) {
    throw new ArchiveError('Некорректный заголовок потока Хаффмана.');
  }
  const lengths = new Uint8Array(256);
  let offset = 6;
  let symbol = 0;
  for (let run = 0; run < runCount; run++) {
    if (offset + 3 > payload.length) throw new ArchiveError('Обрезана таблица Хаффмана.');
    const length = payload[offset++];
    const count = payload.readUInt16LE(offset);
    offset += 2;
    if (length > MAX_CODE_LENGTH || count === 0 || symbol + count > 256) {
      throw new ArchiveError('Некорректная таблица Хаффмана.');
    }
    lengths.fill(length, symbol, symbol + count);
    symbol += count;
  }
  if (symbol !== 256 || tokenLength === 0) {
    if (tokenLength === 0 && symbol === 256) return Buffer.alloc(0);
    throw new ArchiveError('Некорректная таблица Хаффмана.');
  }

  const codes = makeCanonicalCodes(lengths);
  const counts = new Uint16Array(MAX_CODE_LENGTH + 1);
  for (let i = 0; i < 256; i++) if (lengths[i]) counts[lengths[i]]++;
  const decodeMaps = Array.from({ length: MAX_CODE_LENGTH + 1 }, () => new Map());
  for (let i = 0; i < 256; i++) if (lengths[i]) decodeMaps[lengths[i]].set(codes[i], i);

  const fast = new Uint16Array(1 << 12);
  for (let i = 0; i < 256; i++) {
    const length = lengths[i];
    if (length > 0 && length <= 12) {
      const start = codes[i] << (12 - length);
      const repeat = 1 << (12 - length);
      const entry = (i << 4) | length;
      for (let j = 0; j < repeat; j++) fast[start + j] = entry;
    }
  }

  const packed = payload.subarray(offset);
  let bytePosition = 0;
  let bitBuffer = 0;
  let bitCount = 0;
  function ensureBits(count) {
    while (bitCount < count && bytePosition < packed.length) {
      bitBuffer = (bitBuffer << 8) | packed[bytePosition++];
      bitCount += 8;
    }
  }
  function peekBits(count) {
    ensureBits(count);
    if (bitCount < count) return -1;
    return (bitBuffer >>> (bitCount - count)) & ((1 << count) - 1);
  }
  function consumeBits(count) {
    bitCount -= count;
    bitBuffer &= (1 << bitCount) - 1;
  }
  function readOneBit() {
    ensureBits(1);
    if (bitCount < 1) return -1;
    const value = (bitBuffer >>> (bitCount - 1)) & 1;
    consumeBits(1);
    return value;
  }

  const output = Buffer.allocUnsafe(tokenLength);
  for (let out = 0; out < tokenLength; out++) {
    let entry = peekBits(12);
    if (entry >= 0 && fast[entry]) {
      const code = fast[entry];
      const length = code & 15;
      output[out] = code >>> 4;
      consumeBits(length);
      continue;
    }
    let code = 0;
    let found = -1;
    for (let length = 1; length <= MAX_CODE_LENGTH; length++) {
      const bit = readOneBit();
      if (bit < 0) throw new ArchiveError('Обрезаны данные Хаффмана.');
      code = (code << 1) | bit;
      const decoded = decodeMaps[length].get(code);
      if (decoded !== undefined) { found = decoded; break; }
    }
    if (found < 0) throw new ArchiveError('В потоке Хаффмана встретился неизвестный код.');
    output[out] = found;
  }
  return output;
}

function decompressLzh(payload, expectedSize) {
  const tokens = decodeHuffman(payload, Math.max(1, expectedSize * 2));
  const output = Buffer.allocUnsafe(expectedSize);
  let inputPosition = 0;
  let outputPosition = 0;
  while (inputPosition < tokens.length) {
    const value = tokens[inputPosition++];
    if (value !== 0xff) {
      if (outputPosition >= expectedSize) throw new ArchiveError('Данные длиннее заявленного размера.');
      output[outputPosition++] = value;
      continue;
    }
    if (inputPosition >= tokens.length) throw new ArchiveError('Обрезана LZ-команда.');
    const lengthCode = tokens[inputPosition++];
    if (lengthCode === 0) {
      if (outputPosition >= expectedSize) throw new ArchiveError('Данные длиннее заявленного размера.');
      output[outputPosition++] = 0xff;
      continue;
    }
    if (inputPosition + 2 > tokens.length) throw new ArchiveError('Обрезана LZ-команда.');
    const distance = (tokens[inputPosition++] | (tokens[inputPosition++] << 8)) + 1;
    const length = lengthCode + 3;
    if (distance > outputPosition || outputPosition + length > expectedSize) {
      throw new ArchiveError('Некорректная ссылка в LZ-потоке.');
    }
    for (let i = 0; i < length; i++) output[outputPosition + i] = output[outputPosition + i - distance];
    outputPosition += length;
  }
  if (outputPosition !== expectedSize) throw new ArchiveError('Распакованный размер не совпадает с заголовком.');
  return output;
}

function compressBuffer(input) {
  const source = Buffer.isBuffer(input) ? input : Buffer.from(input);
  if (source.length > 0xffffffff) throw new Error('Файл больше поддерживаемого размера.');

  const checksum = crc32(source);
  let best = source.length <= 65535 ? makeShortRawArchive(source) : null;
  let bestLength = best ? best.length : HEADER_SIZE + source.length;

  // Do not copy a large raw input before the compressed candidates are known:
  // on a random 100 MiB file that otherwise needlessly doubles the live heap.
  function consider(codec, flags, payload) {
    const candidateLength = HEADER_SIZE + payload.length;
    if (candidateLength >= bestLength) return;
    best = makeArchive(source, codec, flags, payload, checksum);
    bestLength = best.length;
  }

  const mode = isTextLike(source) ? zlibConstants.BROTLI_MODE_TEXT : zlibConstants.BROTLI_MODE_GENERIC;
  const qualityParams = {
    [zlibConstants.BROTLI_PARAM_MODE]: mode,
    [zlibConstants.BROTLI_PARAM_QUALITY]: 9,
    [zlibConstants.BROTLI_PARAM_LGWIN]: 24,
    [zlibConstants.BROTLI_PARAM_SIZE_HINT]: source.length,
  };

  let brotliLength = 0;
  {
    const brotli = brotliCompressSync(source, { params: qualityParams });
    brotliLength = brotli.length;
    consider(CODEC_BROTLI, 0, brotli);
  }

  // Quality 10/11 is much slower on high-entropy input.  Try it only when
  // the fast candidate has already shown useful structure.
  const hasRoomForHighQuality = brotliLength + HEADER_SIZE + 32 < source.length * 0.99
    || (source.length < 256 * 1024 && brotliLength + HEADER_SIZE + 32 < source.length * 0.999);
  if (hasRoomForHighQuality) {
    {
      const highQuality = brotliCompressSync(source, {
        params: { ...qualityParams, [zlibConstants.BROTLI_PARAM_QUALITY]: 11 },
      });
      consider(CODEC_BROTLI, 0, highQuality);
    }
  }

  const bmp = findBmpLayout(source);
  if (bmp) {
    const filtered = applyBmpDelta(source, bmp, false);
    {
      const filteredBrotli = brotliCompressSync(filtered, { params: qualityParams });
      consider(CODEC_BROTLI, FLAG_BMP_DELTA, filteredBrotli);
    }
  } else if (predictorLooksPromising(source)) {
    {
      const delta = applyByteDelta(source, false);
      const deltaBrotli = brotliCompressSync(delta, { params: qualityParams });
      consider(CODEC_BROTLI, FLAG_BYTE_DELTA, deltaBrotli);
    }

    {
      const xor = applyByteXor(source, false);
      const xorBrotli = brotliCompressSync(xor, { params: qualityParams });
      consider(CODEC_BROTLI, FLAG_BYTE_XOR, xorBrotli);
    }
  }

  // Keep the custom candidate on small and medium files.  On very large
  // inputs its extra token stream would need a second large allocation while
  // Brotli already handles the main candidates efficiently.
  if (source.length <= 32 * 1024 * 1024) {
    try {
      const lzh = compressLzh(source);
      if (lzh) {
        consider(CODEC_LZH, 0, lzh);
      }
    } catch {
      // A pathological frequency distribution must never make the complete
      // service fail: Brotli or raw mode is already a valid candidate.
    }
  }
  return best || makeArchive(source, CODEC_RAW, 0, source, checksum);
}

function decompressBuffer(archiveInput) {
  const archive = Buffer.isBuffer(archiveInput) ? archiveInput : Buffer.from(archiveInput);
  const meta = inspectArchive(archive);
  if (meta.codec === CODEC_RAW) {
    if (meta.flags !== 0 || meta.payload.length !== meta.size) throw new ArchiveError('Некорректный несжатый архив.');
    if (meta.short) return verifyChecksum(Buffer.from(meta.payload), meta.crc);
    return verifyChecksum(Buffer.from(meta.payload), meta.crc);
  }

  let output;
  if (meta.codec === CODEC_BROTLI) {
    if (meta.payload.length === 0) throw new ArchiveError('Пустой поток Brotli.');
    try {
      output = brotliDecompressSync(meta.payload, { maxOutputLength: MAX_OUTPUT_SIZE });
    } catch {
      throw new ArchiveError('Не удалось распаковать поток Brotli.');
    }
    if (output.length !== meta.size) throw new ArchiveError('Распакованный размер не совпадает с заголовком.');
    if (meta.flags & FLAG_BMP_DELTA) {
      const layout = findBmpLayout(output);
      if (!layout) throw new ArchiveError('Не удалось применить BMP-фильтр.');
      output = applyBmpDelta(output, layout, true);
    } else if (meta.flags & FLAG_BYTE_DELTA) {
      output = applyByteDelta(output, true);
    } else if (meta.flags & FLAG_BYTE_XOR) {
      output = applyByteXor(output, true);
    }
  } else if (meta.codec === CODEC_LZH) {
    if (meta.flags !== 0) throw new ArchiveError('Недопустимый фильтр для LZ-Huffman.');
    output = decompressLzh(meta.payload, meta.size);
  } else {
    throw new ArchiveError('Неизвестный алгоритм архива.');
  }
  return verifyChecksum(output, meta.crc);
}

function verifyChecksum(output, expectedCrc) {
  if (crc32(output) !== expectedCrc) throw new ArchiveError('Контрольная сумма не совпала: архив повреждён.');
  return output;
}

function createRandomBytes(length) {
  return randomBytes(length);
}

module.exports = {
  ArchiveError,
  compressBuffer,
  decompressBuffer,
  inspectArchive,
  createRandomBytes,
};
