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
const CODEC_BROTLI_STRIDE = 3;
const CODEC_BROTLI_SPARSE = 4;
const CODEC_BLOCK_DICTIONARY = 5;
const CODEC_LZH_STRIDE = 6;
const CODEC_BROTLI_CHAIN = 7;
const FLAG_BMP_DELTA = 1;
const FLAG_BYTE_DELTA = 2;
const FLAG_BYTE_XOR = 4;
const FLAG_STRIDE_PHASE = 8;
const KNOWN_FLAGS = FLAG_BMP_DELTA | FLAG_BYTE_DELTA | FLAG_BYTE_XOR | FLAG_STRIDE_PHASE;
const SHORT_RAW_MARKER = 0xff;
const MAX_OUTPUT_SIZE = 100 * 1024 * 1024;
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
  if (![CODEC_RAW, CODEC_BROTLI, CODEC_LZH, CODEC_BROTLI_STRIDE, CODEC_BROTLI_SPARSE, CODEC_BLOCK_DICTIONARY, CODEC_LZH_STRIDE, CODEC_BROTLI_CHAIN].includes(archive[5])) {
    throw new ArchiveError('Неизвестный алгоритм архива.');
  }
  if (archive[6] && (archive[6] & (archive[6] - 1))) {
    throw new ArchiveError('В архиве указано несколько несовместимых фильтров.');
  }
  if (archive[6] & FLAG_STRIDE_PHASE && ![CODEC_BROTLI_STRIDE, CODEC_LZH_STRIDE].includes(archive[5])) {
    throw new ArchiveError('Флаг stride-предиктора используется не с тем кодеком.');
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

function applyStridePredictor(data, stride, mode, reverse, phase = 0) {
  const out = Buffer.from(data);
  if (mode >= 2) {
    if (!Number.isSafeInteger(phase) || phase < 0 || phase >= stride || phase > data.length) throw new ArchiveError('Некорректное смещение stride-предиктора.');
    const tailLength = data.length - phase;
    const blockLengths = Array.from({ length: stride }, (_, column) => Math.max(0, Math.floor((tailLength - 1 - column) / stride) + 1));
    const blockStarts = new Uint32Array(stride);
    let total = 0;
    for (let column = 0; column < stride; column++) {
      blockStarts[column] = total;
      total += blockLengths[column];
    }

    if (reverse && mode >= 3) {
      for (let column = 0; column < stride; column++) {
        const start = phase + blockStarts[column];
        const end = start + blockLengths[column];
        if (mode === 3) {
          for (let i = start + 1; i < end; i++) out[i] = (out[i] + out[i - 1]) & 0xff;
        } else if (mode === 4) {
          for (let i = start + 1; i < end; i++) out[i] ^= out[i - 1];
        } else if (mode === 5) {
          for (let i = start + 1; i < end; i++) out[i] = (out[i] + out[i - 1]) & 0xff;
        } else if (mode === 6) {
          for (let i = start + 1; i < end; i++) out[i] ^= out[i - 1];
        } else {
          throw new ArchiveError('Неизвестный режим stride-предиктора.');
        }
      }
    }

    const restored = Buffer.allocUnsafe(data.length);
    let cursor = phase;
    if (!reverse) {
      data.copy(out, 0, 0, phase);
      for (let column = 0; column < stride; column++) {
        const start = phase + blockStarts[column];
        const end = start + blockLengths[column];
        for (let row = 0; row < blockLengths[column]; row++) out[cursor++] = data[phase + row * stride + column];
        if (mode === 3) {
          for (let i = end - 1; i > start; i--) out[i] = (out[i] - out[i - 1]) & 0xff;
        } else if (mode === 4) {
          for (let i = end - 1; i > start; i--) out[i] ^= out[i - 1];
        } else if (mode === 5) {
          for (let i = end - 1; i > start; i--) out[i] = (out[i] - out[i - 1]) & 0xff;
        } else if (mode === 6) {
          for (let i = end - 1; i > start; i--) out[i] ^= out[i - 1];
        }
      }
      return out;
    }

    data.copy(restored, 0, 0, phase);
    for (let column = 0; column < stride; column++) {
      for (let row = 0; row < blockLengths[column]; row++) restored[phase + row * stride + column] = out[cursor++];
    }
    return restored;
  }
  if (mode === 0) {
    if (reverse) {
      for (let i = stride; i < out.length; i++) out[i] = (out[i] + out[i - stride]) & 0xff;
    } else {
      for (let i = out.length - 1; i >= stride; i--) out[i] = (out[i] - out[i - stride]) & 0xff;
    }
  } else if (mode === 1) {
    if (reverse) {
      for (let i = stride; i < out.length; i++) out[i] ^= out[i - stride];
    } else {
      for (let i = out.length - 1; i >= stride; i--) out[i] ^= out[i - stride];
    }
  } else {
    throw new ArchiveError('Неизвестный режим stride-предиктора.');
  }
  return out;
}

function applyPredictorChain(data, first, second, reverse) {
  return reverse
    ? applyStridePredictor(applyStridePredictor(data, second.stride, second.mode, true, second.phase), first.stride, first.mode, true, first.phase)
    : applyStridePredictor(applyStridePredictor(data, first.stride, first.mode, false, first.phase), second.stride, second.mode, false, second.phase);
}

function encodePredictorChain(first, second, compressed) {
  const payload = Buffer.allocUnsafe(11 + compressed.length);
  payload.writeUInt16LE(first.stride, 0);
  payload[2] = first.mode;
  payload.writeUInt16LE(first.phase, 3);
  payload.writeUInt16LE(second.stride, 5);
  payload[7] = second.mode;
  payload.writeUInt16LE(second.phase, 8);
  compressed.copy(payload, 11);
  return payload;
}

function decodePredictorChain(payload, expectedSize) {
  if (payload.length < 12) throw new ArchiveError('Обрезана таблица predictor-chain.');
  const first = { stride: payload.readUInt16LE(0), mode: payload[2], phase: payload.readUInt16LE(3) };
  const second = { stride: payload.readUInt16LE(5), mode: payload[7], phase: payload.readUInt16LE(8) };
  for (const predictor of [first, second]) {
    if (predictor.stride === 0 || predictor.stride >= expectedSize || predictor.phase >= predictor.stride
      || predictor.mode < 0 || predictor.mode > 6 || (predictor.mode < 2 && predictor.phase !== 0)) {
      throw new ArchiveError('Некорректные параметры predictor-chain.');
    }
  }
  let intermediate;
  try {
    intermediate = brotliDecompressSync(payload.subarray(11), { maxOutputLength: expectedSize });
  } catch {
    throw new ArchiveError('Не удалось распаковать predictor-chain.');
  }
  if (intermediate.length !== expectedSize) throw new ArchiveError('Размер predictor-chain не совпадает с заголовком.');
  return applyPredictorChain(intermediate, first, second, true);
}

function shannonEntropy(counts, total) {
  let entropy = 0;
  for (let i = 0; i < counts.length; i++) {
    const count = counts[i];
    if (count) {
      const probability = count / total;
      entropy -= probability * Math.log2(probability);
    }
  }
  return entropy;
}

const STRIDE_CANDIDATES = [
  2, 3, 4, 5, 6, 7, 8, 10, 12, 14, 16, 20, 24, 28, 32, 40,
  48, 56, 64, 80, 96, 112, 128, 160, 192, 224, 256, 320,
  384, 448, 512, 640, 768, 1024, 1536, 2048, 3072, 4096,
];
const RECORD_SIZE_CANDIDATES = [
  12, 16, 20, 24, 28, 32, 36, 40, 48, 56, 64, 72, 80, 96,
  112, 120, 128, 144, 160, 192, 224, 240, 256,
];

function findStridePredictors(data) {
  if (data.length < 4096) return [];
  const sampleCount = Math.min(2048, data.length - 4096);
  const rawCounts = new Uint32Array(256);
  const samplesByStride = new Map();
  for (let sample = 0; sample < sampleCount; sample++) {
    const position = Math.floor((sample + 0.5) * data.length / sampleCount);
    rawCounts[data[position]]++;
  }
  for (const stride of STRIDE_CANDIDATES) {
    if (stride * 2 >= data.length) continue;
    const deltaCounts = new Uint32Array(256);
    const xorCounts = new Uint32Array(256);
    let rawCount = 0;
    for (let sample = 0; sample < sampleCount; sample++) {
      const position = stride + Math.floor((sample + 0.5) * (data.length - stride) / sampleCount);
      const current = data[position];
      const previous = data[position - stride];
      deltaCounts[(current - previous) & 0xff]++;
      xorCounts[current ^ previous]++;
      rawCount++;
    }
    samplesByStride.set(stride, { deltaCounts, xorCounts, rawCount });
  }
  const rawEntropy = shannonEntropy(rawCounts, sampleCount);
  if (!Number.isFinite(rawEntropy)) return [];
  const candidates = [];
  for (const [stride, sample] of samplesByStride) {
    for (const [mode, counts] of [[0, sample.deltaCounts], [1, sample.xorCounts]]) {
      const entropy = shannonEntropy(counts, sample.rawCount);
      const improvement = rawEntropy - entropy;
      if (improvement >= 0.12) candidates.push({ stride, mode, entropy, improvement });
    }
  }
  const denseDistribution = rawEntropy >= 7.75;
  candidates.sort((a, b) => b.improvement - a.improvement || a.stride - b.stride || a.mode - b.mode);
  const selected = [];
  for (const candidate of candidates) {
    if (denseDistribution && candidate.improvement < 0.55) continue;
    if (selected.some((entry) => entry.stride === candidate.stride || Math.abs(entry.stride - candidate.stride) < 2)) continue;
    selected.push(candidate);
    if (selected.length === 2) break;
  }
  return selected;
}

function findShuffleStrides(data) {
  if (data.length < 8192) return [];
  const rawSampleCount = Math.min(4096, data.length);
  const rawCounts = new Uint32Array(256);
  for (let sample = 0; sample < rawSampleCount; sample++) {
    const position = Math.floor((sample + 0.5) * data.length / rawSampleCount);
    rawCounts[data[position]]++;
  }
  const rawEntropy = shannonEntropy(rawCounts, rawSampleCount);
  const candidates = [];
  for (const stride of STRIDE_CANDIDATES) {
    if (stride > 256 || stride * 2 >= data.length) continue;
    const rowCount = Math.min(512, Math.floor(data.length / stride));
    if (rowCount < 32) continue;
    const frequencies = new Uint16Array(stride * 256);
    for (let row = 0; row < rowCount; row++) {
      const rowPosition = Math.floor((row + 0.5) * Math.floor(data.length / stride) / rowCount) * stride;
      for (let column = 0; column < stride && rowPosition + column < data.length; column++) {
        frequencies[column * 256 + data[rowPosition + column]]++;
      }
    }
    let weightedEntropy = 0;
    let observations = 0;
    for (let column = 0; column < stride; column++) {
      const base = column * 256;
      let distinct = 0;
      for (let value = 0; value < 256; value++) if (frequencies[base + value]) distinct++;
      const correction = distinct > 1 ? (distinct - 1) / (2 * rowCount * Math.LN2) : 0;
      const entropy = distinct <= 48
        ? Math.min(8, shannonEntropy(frequencies.subarray(base, base + 256), rowCount) + correction)
        : 8;
      weightedEntropy += entropy * rowCount;
      observations += rowCount;
    }
    const improvement = rawEntropy - weightedEntropy / observations;
    if (improvement >= 0.2) candidates.push({ stride, mode: 2, improvement });
  }
  candidates.sort((a, b) => b.improvement - a.improvement || a.stride - b.stride);
  const selected = [];
  for (const candidate of candidates) {
    if (selected.some((entry) => candidate.stride % entry.stride === 0 || entry.stride % candidate.stride === 0)) continue;
    selected.push(candidate);
    if (selected.length === 1) break;
  }
  return selected;
}

function findRecordSizeCandidates(data) {
  if (data.length < 4096) return [];
  const candidates = [];
  for (const recordSize of RECORD_SIZE_CANDIDATES) {
    const records = Math.min(256, Math.floor(data.length / recordSize));
    const remainder = data.length % recordSize;
    if (records < 24 || remainder > recordSize * 2) continue;
    let bestGain = 0;
    let bestRecordGain = 0;
    let columnarGain = 0;
    let bestMode = 3;
    const recordColumn = [];
    let bestColumn = -1;
    const samples = new Uint32Array(records);
    for (let record = 0; record < records; record++) {
      samples[record] = Math.floor((record + 0.5) * Math.floor(data.length / recordSize) / records);
    }
    for (let column = 0; column < recordSize; column++) {
      const counts = new Uint16Array(256);
      for (let record = 0; record < records; record++) {
        const position = samples[record] * recordSize + column;
        if (position < data.length) counts[data[position]]++;
      }
      let distinct = 0;
      for (let value = 0; value < 256; value++) if (counts[value]) distinct++;
      const deltaCounts = new Uint16Array(256);
      const xorCounts = new Uint16Array(256);
      for (let record = 0; record < records; record++) {
        const current = data[samples[record] * recordSize + column];
        if (record === 0) continue;
        const previousPosition = samples[record - 1] * recordSize + column;
        const previous = data[previousPosition];
        deltaCounts[(current - previous) & 0xff]++;
        xorCounts[current ^ previous]++;
      }
      let deltaDistinct = 0;
      let xorDistinct = 0;
      for (let value = 0; value < 256; value++) {
        if (deltaCounts[value]) deltaDistinct++;
        if (xorCounts[value]) xorDistinct++;
      }
      const transitionCount = records - 1;
      const deltaEntropy = shannonEntropy(deltaCounts, transitionCount)
        + (deltaDistinct - 1) / (2 * transitionCount * Math.LN2)
        + (deltaDistinct > 64 ? 1.5 : 0);
      const xorEntropy = shannonEntropy(xorCounts, transitionCount)
        + (xorDistinct - 1) / (2 * transitionCount * Math.LN2)
        + (xorDistinct > 64 ? 1.5 : 0);
      const deltaGain = Math.max(0, 8 - Math.min(8, deltaEntropy));
      const xorGain = Math.max(0, 8 - Math.min(8, xorEntropy));
      recordColumn.push({ column, deltaGain, xorGain, deltaEntropy, xorEntropy });
      let columnGain = 0;
      if (distinct <= 48) {
        const entropy = shannonEntropy(counts, records);
        const correctedEntropy = Math.min(8, entropy + (distinct - 1) / (2 * records * Math.LN2));
        columnGain = 8 - correctedEntropy;
        columnarGain += columnGain;
      }
      const gain = Math.max(columnGain, deltaGain, xorGain);
      if (gain > bestGain) {
        bestGain = gain;
        bestColumn = column;
        bestMode = deltaGain >= xorGain ? 3 : 4;
      }
      if (Math.max(deltaGain, xorGain) > bestRecordGain) bestRecordGain = Math.max(deltaGain, xorGain);
    }
    const recordDeltaEntropy = recordColumn.reduce((sum, column) => sum + column.deltaEntropy, 0);
    const recordXorEntropy = recordColumn.reduce((sum, column) => sum + column.xorEntropy, 0);
    const recordDeltaModeGain = Math.max(0, 8 * recordSize - recordDeltaEntropy);
    const recordXorModeGain = Math.max(0, 8 * recordSize - recordXorEntropy);
    let adjacentRecordGain = 0;
    for (let column = 0; column + 1 < recordSize; column++) {
      const current = recordColumn[column];
      const next = recordColumn[column + 1];
      adjacentRecordGain += Math.max(current.deltaGain, current.xorGain, next.deltaGain, next.xorGain);
    }
    let selectedMode;
    let selectedGain;
    if (recordDeltaModeGain > Math.max(bestGain, columnarGain) * 1.05) {
      selectedMode = 5;
      selectedGain = recordDeltaModeGain;
    } else if (recordXorModeGain > Math.max(bestGain, columnarGain) * 1.05) {
      selectedMode = 6;
      selectedGain = recordXorModeGain;
    } else {
      selectedMode = columnarGain > Math.max(bestGain, adjacentRecordGain) * 1.12 ? 2 : bestMode;
      selectedGain = Math.max(bestGain, selectedMode === 2 ? columnarGain : bestRecordGain);
    }
    // A random sample can make a single short column look slightly
    // predictable.  Require a substantial byte-level gain before spending
    // extra passes and memory on a record transform.
    if (selectedGain / recordSize >= 0.8) {
      candidates.push({ stride: recordSize, mode: selectedMode, improvement: selectedGain / recordSize, record: true, column: bestColumn });
    }
  }
  candidates.sort((a, b) => b.improvement - a.improvement || a.stride - b.stride);
  const bestImprovement = candidates[0]?.improvement || 0;
  const selected = [];
  for (const candidate of candidates) {
    // Prefer the smallest row width that retains most of the entropy gain;
    // larger multiples often alias several fields together and overfit a sample.
    if (candidate.improvement < bestImprovement * 0.88) continue;
    if (selected.some((entry) => candidate.stride % entry.stride === 0 || entry.stride % candidate.stride === 0)) continue;
    selected.push(candidate);
    if (selected.length === 2) break;
  }
  return selected;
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

function makeSparseZeroStream(data) {
  let nonZeroCount = 0;
  for (let i = 0; i < data.length; i++) if (data[i] !== 0) nonZeroCount++;
  if (nonZeroCount * 2 > data.length) return null;
  let encodedLength = 0;
  let zeroRun = 0;
  for (let i = 0; i < data.length; i++) {
    if (data[i] === 0) {
      zeroRun++;
      continue;
    }
    let remaining = zeroRun;
    do {
      encodedLength++;
      remaining >>>= 7;
    } while (remaining > 0);
    encodedLength++;
    zeroRun = 0;
  }
  if (encodedLength + HEADER_SIZE >= data.length) return null;
  const encoded = Buffer.allocUnsafe(encodedLength);
  let output = 0;
  zeroRun = 0;
  for (let i = 0; i < data.length; i++) {
    const value = data[i];
    if (value === 0) {
      zeroRun++;
      continue;
    }
    let remaining = zeroRun;
    while (remaining >= 0x80) {
      encoded[output++] = (remaining & 0x7f) | 0x80;
      remaining >>>= 7;
    }
    encoded[output++] = remaining;
    encoded[output++] = value;
    zeroRun = 0;
  }
  return encoded.subarray(0, output);
}

function isSparseFriendly(data) {
  if (data.length < 1024) return false;
  let nonZeroCount = 0;
  const sampleSize = Math.min(data.length, 65536);
  const step = Math.max(1, Math.floor(data.length / sampleSize));
  let samples = 0;
  for (let position = 0; position < data.length && samples < sampleSize; position += step) {
    if (data[position] !== 0) nonZeroCount++;
    samples++;
  }
  return nonZeroCount / samples < 0.4;
}

function restoreSparseZeroStream(encoded, expectedSize) {
  const output = Buffer.alloc(expectedSize);
  let encodedPosition = 0;
  let outputPosition = 0;
  while (encodedPosition < encoded.length) {
    let gap = 0;
    let shift = 0;
    let complete = false;
    while (encodedPosition < encoded.length && shift <= 28) {
      const byte = encoded[encodedPosition++];
      gap += (byte & 0x7f) * (2 ** shift);
      if ((byte & 0x80) === 0) {
        complete = true;
        break;
      }
      shift += 7;
    }
    if (!complete || encodedPosition >= encoded.length) throw new ArchiveError('Обрезан поток sparse-кодека.');
    outputPosition += gap;
    const value = encoded[encodedPosition++];
    if (value === 0 || outputPosition >= expectedSize) throw new ArchiveError('Некорректная разреженная запись.');
    output[outputPosition++] = value;
  }
  return output;
}

const BLOCK_SIZE = 4096;

function hashBlock(data, offset, length) {
  let hash = 0x811c9dc5;
  const end = offset + length;
  for (let i = offset; i < end; i++) hash = Math.imul(hash ^ data[i], 0x01000193) >>> 0;
  return hash;
}

function findRepeatedBlocks(data) {
  if (data.length < 3 * BLOCK_SIZE) return null;
  const blockCount = Math.floor(data.length / BLOCK_SIZE);
  const buckets = new Map();
  const references = new Int32Array(blockCount);
  references.fill(-1);
  const repeated = new Uint8Array(blockCount);
  let duplicateBytes = 0;
  const fingerprint = (block) => {
    const offset = block * BLOCK_SIZE;
    let a = 0x6d2b79f5;
    let b = 0x1b873593;
    for (let sample = 0; sample < 32; sample++) {
      const value = data[offset + sample * 127];
      a = Math.imul(a ^ value, 0x45d9f3b);
      b = Math.imul(b ^ (value + sample), 0x119de1f3);
    }
    return `${a >>> 0}:${b >>> 0}`;
  };

  for (let block = 0; block < blockCount; block++) {
    const offset = block * BLOCK_SIZE;
    const hash = fingerprint(block);
    const candidates = buckets.get(hash);
    let match = -1;
    if (candidates) {
      for (let i = candidates.length - 1; i >= 0; i--) {
        const candidate = candidates[i];
        let same = true;
        for (let byte = 0; byte < BLOCK_SIZE; byte++) {
          if (data[candidate * BLOCK_SIZE + byte] !== data[offset + byte]) { same = false; break; }
        }
        if (same) { match = candidate; break; }
      }
    }
    if (match >= 0) {
      references[block] = match;
      repeated[block] = 1;
      duplicateBytes += BLOCK_SIZE;
    } else {
      if (candidates) candidates.push(block);
      else buckets.set(hash, [block]);
    }
  }

  if (duplicateBytes < 2 * BLOCK_SIZE) return null;
  return { blockCount, references, repeated, duplicateBytes };
}

function mayContainRepeatedBlocks(data) {
  if (data.length < 3 * BLOCK_SIZE) return false;
  const blockCount = Math.floor(data.length / BLOCK_SIZE);
  const sampleCount = Math.min(96, blockCount);
  const seen = new Map();
  for (let sample = 0; sample < sampleCount; sample++) {
    const block = Math.floor((sample + 0.5) * blockCount / sampleCount);
    const offset = block * BLOCK_SIZE;
    let a = 0x6d2b79f5;
    let b = 0x1b873593;
    for (let index = 0; index < 32; index++) {
      const value = data[offset + index * 127];
      a = Math.imul(a ^ value, 0x45d9f3b);
      b = Math.imul(b ^ (value + index), 0x119de1f3);
    }
    const hash = `${a >>> 0}:${b >>> 0}`;
    const previous = seen.get(hash);
    if (previous !== undefined) {
      let same = true;
      const left = previous * BLOCK_SIZE;
      const right = block * BLOCK_SIZE;
      const firstHash = hashBlock(data, left, BLOCK_SIZE);
      const secondHash = hashBlock(data, right, BLOCK_SIZE);
      if (firstHash !== secondHash) same = false;
      if (same) for (let byte = 0; byte < BLOCK_SIZE; byte++) {
        if (data[left + byte] !== data[right + byte]) { same = false; break; }
      }
      if (same) return true;
    } else {
      seen.set(hash, block);
    }
  }
  return false;
}

function encodeBlockDictionary(data, index) {
  const tailLength = data.length - index.blockCount * BLOCK_SIZE;
  let uniqueBlocks = 0;
  for (let block = 0; block < index.blockCount; block++) if (index.references[block] < 0) uniqueBlocks++;
  const outputLength = 8 + index.blockCount * 4 + uniqueBlocks * BLOCK_SIZE + tailLength;
  const output = Buffer.allocUnsafe(outputLength);
  output.writeUInt32LE(BLOCK_SIZE, 0);
  output.writeUInt32LE(index.blockCount, 4);
  let offset = 8;
  for (let block = 0; block < index.blockCount; block++) {
    output.writeInt32LE(index.references[block], offset);
    offset += 4;
  }
  for (let block = 0; block < index.blockCount; block++) {
    if (index.references[block] < 0) {
      const sourceOffset = block * BLOCK_SIZE;
      data.copy(output, offset, sourceOffset, sourceOffset + BLOCK_SIZE);
      offset += BLOCK_SIZE;
    }
  }
  data.copy(output, offset, index.blockCount * BLOCK_SIZE);
  return output.subarray(0, offset + tailLength);
}

function decodeBlockDictionary(encoded, expectedSize) {
  if (encoded.length < 8) throw new ArchiveError('Обрезан заголовок словаря блоков.');
  const blockSize = encoded.readUInt32LE(0);
  const blockCount = encoded.readUInt32LE(4);
  if (blockSize !== BLOCK_SIZE || blockCount !== Math.floor(expectedSize / blockSize) || blockCount > 30000) {
    throw new ArchiveError('Некорректные параметры словаря блоков.');
  }
  const tableEnd = 8 + blockCount * 4;
  if (tableEnd > encoded.length) throw new ArchiveError('Обрезана таблица словаря блоков.');
  const references = new Int32Array(blockCount);
  let uniqueCount = 0;
  for (let block = 0; block < blockCount; block++) {
    const reference = encoded.readInt32LE(8 + block * 4);
    if (reference < -1 || reference >= block) throw new ArchiveError('Некорректная ссылка в словаре блоков.');
    references[block] = reference;
    if (reference === -1) uniqueCount++;
  }
  const tailLength = expectedSize - blockCount * blockSize;
  const expectedEncodedLength = tableEnd + uniqueCount * blockSize + tailLength;
  if (encoded.length !== expectedEncodedLength) throw new ArchiveError('Размер словаря блоков не совпадает с заголовком.');
  const output = Buffer.allocUnsafe(expectedSize);
  let dataOffset = tableEnd;
  for (let block = 0; block < blockCount; block++) {
    const targetOffset = block * blockSize;
    const reference = references[block];
    if (reference >= 0) {
      output.copy(output, targetOffset, reference * blockSize, (reference + 1) * blockSize);
    } else {
      encoded.copy(output, targetOffset, dataOffset, dataOffset + blockSize);
      dataOffset += blockSize;
    }
  }
  encoded.copy(output, blockCount * blockSize, dataOffset);
  return output;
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
  let bestRefinement = null;

  // Do not copy a large raw input before the compressed candidates are known:
  // on a random 100 MiB file that otherwise needlessly doubles the live heap.
  function consider(codec, flags, payload, refinement = null) {
    const candidateLength = HEADER_SIZE + payload.length;
    if (candidateLength >= bestLength) return;
    best = makeArchive(source, codec, flags, payload, checksum);
    bestLength = candidateLength;
    bestRefinement = refinement;
  }

  const mode = isTextLike(source) ? zlibConstants.BROTLI_MODE_TEXT : zlibConstants.BROTLI_MODE_GENERIC;
  const qualityParams = {
    [zlibConstants.BROTLI_PARAM_MODE]: mode,
    [zlibConstants.BROTLI_PARAM_QUALITY]: 9,
    [zlibConstants.BROTLI_PARAM_LGWIN]: 24,
    [zlibConstants.BROTLI_PARAM_SIZE_HINT]: source.length,
  };
  let directHighQualityTried = false;

  const rawEntropy = (() => {
    const counts = new Uint32Array(256);
    const samples = Math.min(8192, source.length);
    if (!samples) return 0;
    for (let sample = 0; sample < samples; sample++) {
      counts[source[Math.floor((sample + 0.5) * source.length / samples)]]++;
    }
    return shannonEntropy(counts, samples);
  })();
  // A dense byte histogram is a strong signal for incompressible input.  Keep
  // the cutoff below the maximum so binary formats with a small amount of
  // structure (for example WAV/SQLite) still get the quality-11 candidate;
  // truly random data remains on the fast RAW path.
  const highEntropyInput = rawEntropy >= 7.9;
  const isWaveData = source.length > 44
    && source.toString('ascii', 0, 4) === 'RIFF'
    && source.toString('ascii', 8, 12) === 'WAVE';
  const shouldRunHighQuality = !isSparseFriendly(source);

  if (isSparseFriendly(source)) {
    {
      const sparse = makeSparseZeroStream(source);
      if (sparse) {
        const compressed = brotliCompressSync(sparse, { params: qualityParams });
        consider(CODEC_BROTLI_SPARSE, 0, compressed);
      }
    }
  }

  {
    const brotli = brotliCompressSync(source, { params: qualityParams });
    consider(CODEC_BROTLI, 0, brotli, { kind: 'direct', flags: 0 });
  }

  // Quality 10/11 is much slower on high-entropy input.  Try it only when
  // the fast candidate has already shown useful structure.
  const hasRoomForHighQuality = !highEntropyInput && (bestLength + 32 < source.length * 0.99
    || (source.length < 256 * 1024 && bestLength + 32 < source.length * 0.999));
  if (hasRoomForHighQuality && shouldRunHighQuality && !isWaveData) {
    directHighQualityTried = true;
    const highQuality = brotliCompressSync(source, {
      params: { ...qualityParams, [zlibConstants.BROTLI_PARAM_QUALITY]: 11 },
    });
    consider(CODEC_BROTLI, 0, highQuality, null);
  }

  if (!highEntropyInput && mayContainRepeatedBlocks(source)) {
    const repeatedBlocks = findRepeatedBlocks(source);
    if (repeatedBlocks) {
      const encodedDictionary = encodeBlockDictionary(source, repeatedBlocks);
      const compressedDictionary = brotliCompressSync(encodedDictionary, { params: qualityParams });
      consider(CODEC_BLOCK_DICTIONARY, 0, compressedDictionary);
    }
  }

  const bmp = findBmpLayout(source);
  if (bmp) {
    const filtered = applyBmpDelta(source, bmp, false);
    {
      const filteredBrotli = brotliCompressSync(filtered, { params: qualityParams });
      consider(CODEC_BROTLI, FLAG_BMP_DELTA, filteredBrotli, { kind: 'bmp' });
    }
  } else if (!highEntropyInput && predictorLooksPromising(source)) {
    {
      const delta = applyByteDelta(source, false);
      const deltaBrotli = brotliCompressSync(delta, { params: qualityParams });
      consider(CODEC_BROTLI, FLAG_BYTE_DELTA, deltaBrotli, { kind: 'direct', flags: FLAG_BYTE_DELTA });
    }

    {
      const xor = applyByteXor(source, false);
      const xorBrotli = brotliCompressSync(xor, { params: qualityParams });
      consider(CODEC_BROTLI, FLAG_BYTE_XOR, xorBrotli, { kind: 'direct', flags: FLAG_BYTE_XOR });
    }
  }

  const stridePredictors = [
    ...(!highEntropyInput ? findStridePredictors(source) : []).map((candidate) => ({ ...candidate, phase: 0 })),
    ...(!highEntropyInput && !isWaveData ? findShuffleStrides(source) : []).map((candidate) => ({ ...candidate, phase: 0 })),
    ...(source.length <= 2 * 1024 * 1024 ? findRecordSizeCandidates(source) : []).map((candidate) => ({ ...candidate, phase: 0 })),
  ];
  if (!highEntropyInput && source.length <= 512 * 1024) {
    const recordWidths = stridePredictors.filter((candidate) => candidate.record).map((candidate) => candidate.stride);
    for (const width of recordWidths) {
      for (const stride of [width, width * 2]) {
        if (stride > 256 || stride >= source.length) continue;
        stridePredictors.push({ stride, mode: 3, phase: 0, improvement: 0.01, record: true });
        stridePredictors.push({ stride, mode: 4, phase: 0, improvement: 0.01, record: true });
      }
    }
  }
  if (!isWaveData && source.length > 4096 + 16 * 24 && source.length <= 2 * 1024 * 1024) {
    for (const candidate of findRecordSizeCandidates(source.subarray(16))) {
      if (candidate.stride > 16) stridePredictors.push({ ...candidate, phase: 16 });
    }
  }
  const uniquePredictors = new Map();
  for (const predictor of stridePredictors) {
    const key = `${predictor.stride}:${predictor.mode}:${predictor.phase || 0}`;
    const previous = uniquePredictors.get(key);
    if (!previous || predictor.improvement > previous.improvement) uniquePredictors.set(key, predictor);
  }
  const selectedPredictors = [...uniquePredictors.values()]
    .sort((a, b) => b.improvement - a.improvement || a.stride - b.stride || (a.phase || 0) - (b.phase || 0));
  const lzhPredictors = !highEntropyInput && source.length <= 512 * 1024
    ? [...uniquePredictors.values()]
      .filter((predictor) => [2, 5, 6].includes(predictor.mode))
      .sort((a, b) => b.improvement - a.improvement)
      .slice(0, 3)
    : [];
  const predictorsToTest = [...new Map([...selectedPredictors, ...lzhPredictors]
    .map((predictor) => [`${predictor.stride}:${predictor.mode}:${predictor.phase || 0}`, predictor])).values()];

  const predictorQ9Candidates = [];
  for (const predictor of predictorsToTest) {
    const transformed = applyStridePredictor(source, predictor.stride, predictor.mode, false, predictor.phase || 0);
    const compressed = brotliCompressSync(transformed, { params: qualityParams });
    predictorQ9Candidates.push({ predictor, length: compressed.length });
    // Keep predictor parameters outside the Brotli stream until it wins.
    const candidateLength = HEADER_SIZE + 5 + compressed.length;
    if (candidateLength < bestLength) {
      const payload = Buffer.allocUnsafe(5 + compressed.length);
      payload.writeUInt16LE(predictor.stride, 0);
      payload[2] = predictor.mode;
      payload.writeUInt16LE(predictor.phase || 0, 3);
      compressed.copy(payload, 5);
      best = makeArchive(source, CODEC_BROTLI_STRIDE, FLAG_STRIDE_PHASE, payload, checksum);
      bestLength = candidateLength;
      bestRefinement = { kind: 'stride', predictor };
    }
  }

  // Quality 10 is a useful middle ground for a single promising predictor.
  // Testing it for every candidate costs almost as much as a full quality-11
  // search, while the Q9 winner is usually enough to identify the right
  // transform.  Keep the extra pass limited to files where predictor analysis
  // is already bounded and the source is not a high-entropy fast-path input.
  if (!highEntropyInput && source.length <= 2 * 1024 * 1024 && predictorQ9Candidates.length) {
    const candidate = predictorQ9Candidates.reduce((bestCandidate, currentCandidate) => (
      currentCandidate.length < bestCandidate.length ? currentCandidate : bestCandidate
    ));
    const predictor = candidate.predictor;
    const transformed = applyStridePredictor(source, predictor.stride, predictor.mode, false, predictor.phase || 0);
    const compressed = brotliCompressSync(transformed, {
      params: { ...qualityParams, [zlibConstants.BROTLI_PARAM_QUALITY]: 10 },
    });
    const candidateLength = HEADER_SIZE + 5 + compressed.length;
    if (candidateLength < bestLength) {
      const payload = Buffer.allocUnsafe(5 + compressed.length);
      payload.writeUInt16LE(predictor.stride, 0);
      payload[2] = predictor.mode;
      payload.writeUInt16LE(predictor.phase || 0, 3);
      compressed.copy(payload, 5);
      best = makeArchive(source, CODEC_BROTLI_STRIDE, FLAG_STRIDE_PHASE, payload, checksum);
      bestLength = candidateLength;
      bestRefinement = { kind: 'stride', predictor };
    }
  }

  // Keep the custom candidate on small and medium files.  On very large
  // inputs its extra token stream would need a second large allocation while
  // Brotli already handles the main candidates efficiently.
  if (!highEntropyInput && source.length <= 2 * 1024 * 1024) {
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

  const shouldRefineWaveWinner = isWaveData && rawEntropy >= 7.0 && source.length <= 4 * 1024 * 1024;
  const needsRefinement = bestRefinement
    && !(bestRefinement.kind === 'direct' && bestRefinement.flags === 0 && directHighQualityTried)
    && (bestRefinement.kind !== 'stride' || bestRefinement.predictor.mode >= 2 || isWaveData);
  if (needsRefinement && (source.length <= 1024 * 1024 || shouldRefineWaveWinner)) {
    let transformed = source;
    let codec = CODEC_BROTLI;
    let flags = 0;
    if (bestRefinement.kind === 'bmp') {
      transformed = applyBmpDelta(source, bmp, false);
      flags = FLAG_BMP_DELTA;
    } else if (bestRefinement.kind === 'direct') {
      flags = bestRefinement.flags;
      if (flags === FLAG_BYTE_DELTA) transformed = applyByteDelta(source, false);
      else if (flags === FLAG_BYTE_XOR) transformed = applyByteXor(source, false);
    } else if (bestRefinement.kind === 'stride') {
      const predictor = bestRefinement.predictor;
      transformed = applyStridePredictor(source, predictor.stride, predictor.mode, false, predictor.phase || 0);
      codec = CODEC_BROTLI_STRIDE;
    }

    const highQualityParams = {
      ...qualityParams,
      [zlibConstants.BROTLI_PARAM_QUALITY]: 11,
    };
    const refined = brotliCompressSync(transformed, { params: highQualityParams });
    if (codec === CODEC_BROTLI_STRIDE) {
      const predictor = bestRefinement.predictor;
      const payload = Buffer.allocUnsafe(5 + refined.length);
      payload.writeUInt16LE(predictor.stride, 0);
      payload[2] = predictor.mode;
      payload.writeUInt16LE(predictor.phase || 0, 3);
      refined.copy(payload, 5);
      if (HEADER_SIZE + payload.length < bestLength) {
        best = makeArchive(source, CODEC_BROTLI_STRIDE, FLAG_STRIDE_PHASE, payload, checksum);
        bestLength = best.length;
      }
    } else {
      consider(codec, flags, refined, null);
    }
  }

  if (lzhPredictors.length) {
    for (const predictor of lzhPredictors) {
      try {
        const transformed = applyStridePredictor(source, predictor.stride, predictor.mode, false, predictor.phase || 0);
        const lzh = compressLzh(transformed);
        if (!lzh) continue;
        const payload = Buffer.allocUnsafe(5 + lzh.length);
        payload.writeUInt16LE(predictor.stride, 0);
        payload[2] = predictor.mode;
        payload.writeUInt16LE(predictor.phase || 0, 3);
        lzh.copy(payload, 5);
        const candidateLength = HEADER_SIZE + payload.length;
        if (candidateLength < bestLength) {
          best = makeArchive(source, CODEC_LZH_STRIDE, FLAG_STRIDE_PHASE, payload, checksum);
          bestLength = candidateLength;
        }
      } catch {
        // Other candidates remain valid if a Huffman tree is pathological.
      }
    }
  }
  return best || makeArchive(source, CODEC_RAW, 0, source, checksum);
}

function decompressBuffer(archiveInput) {
  const archive = Buffer.isBuffer(archiveInput) ? archiveInput : Buffer.from(archiveInput);
  const meta = inspectArchive(archive);
  if (meta.codec === CODEC_RAW) {
    if (meta.flags !== 0 || meta.payload.length !== meta.size) throw new ArchiveError('Некорректный несжатый архив.');
    return verifyChecksum(Buffer.from(meta.payload), meta.crc);
  }

  let output;
  if (meta.codec === CODEC_BROTLI_CHAIN) {
    if (meta.flags !== 0) throw new ArchiveError('Недопустимые флаги predictor-chain.');
    output = decodePredictorChain(meta.payload, meta.size);
  } else if (meta.codec === CODEC_LZH_STRIDE) {
    if (meta.flags !== FLAG_STRIDE_PHASE || meta.payload.length < 5) throw new ArchiveError('Повреждены параметры LZ-Huffman stride-кодека.');
    const stride = meta.payload.readUInt16LE(0);
    const strideMode = meta.payload[2];
    const stridePhase = meta.payload.readUInt16LE(3);
    if (stride === 0 || stride >= meta.size || stridePhase >= stride || strideMode < 2 || strideMode > 6) {
      throw new ArchiveError('Некорректные параметры LZ-Huffman stride-кодека.');
    }
    output = applyStridePredictor(decompressLzh(meta.payload.subarray(5), meta.size), stride, strideMode, true, stridePhase);
  } else if (meta.codec === CODEC_BROTLI || meta.codec === CODEC_BROTLI_STRIDE || meta.codec === CODEC_BROTLI_SPARSE || meta.codec === CODEC_BLOCK_DICTIONARY) {
    if (meta.codec === CODEC_BROTLI_SPARSE && meta.flags !== 0) throw new ArchiveError('Недопустимые флаги sparse-кодека.');
    let compressedPayload = meta.payload;
    let stride = 0;
    let strideMode = 0;
    let stridePhase = 0;
    if (meta.codec === CODEC_BROTLI_STRIDE) {
      const hasPhase = (meta.flags & FLAG_STRIDE_PHASE) !== 0;
      if ((meta.flags & ~FLAG_STRIDE_PHASE) !== 0 || compressedPayload.length < (hasPhase ? 6 : 4)) {
        throw new ArchiveError('Повреждены параметры stride-предиктора.');
      }
      stride = compressedPayload.readUInt16LE(0);
      strideMode = compressedPayload[2];
      if (hasPhase) {
        stridePhase = compressedPayload.readUInt16LE(3);
        compressedPayload = compressedPayload.subarray(5);
      } else {
        compressedPayload = compressedPayload.subarray(3);
      }
      if (stride === 0 || stride >= meta.size || stridePhase >= stride || strideMode > (hasPhase ? 6 : 2)) {
        throw new ArchiveError('Некорректные параметры stride-предиктора.');
      }
    }
    if (compressedPayload.length === 0) throw new ArchiveError('Пустой поток Brotli.');
    try {
      const maxIntermediateSize = meta.codec === CODEC_BLOCK_DICTIONARY
        ? MAX_OUTPUT_SIZE + Math.ceil(MAX_OUTPUT_SIZE / BLOCK_SIZE) * 4 + 16
        : MAX_OUTPUT_SIZE;
      output = brotliDecompressSync(compressedPayload, { maxOutputLength: maxIntermediateSize });
    } catch {
      throw new ArchiveError('Не удалось распаковать поток Brotli.');
    }
    if (meta.codec === CODEC_BROTLI_SPARSE) {
      if (meta.flags !== 0) throw new ArchiveError('Недопустимые флаги sparse-кодека.');
      output = restoreSparseZeroStream(output, meta.size);
    } else if (meta.codec === CODEC_BLOCK_DICTIONARY) {
      if (meta.flags !== 0) throw new ArchiveError('Недопустимые флаги словаря блоков.');
      if (output.length > MAX_OUTPUT_SIZE * 2) throw new ArchiveError('Словарь блоков превышает допустимый промежуточный размер.');
      output = decodeBlockDictionary(output, meta.size);
    } else if (meta.codec === CODEC_BROTLI_STRIDE) {
      if (output.length !== meta.size) throw new ArchiveError('Распакованный размер не совпадает с заголовком.');
      output = applyStridePredictor(output, stride, strideMode, true, stridePhase);
    } else if (meta.flags & FLAG_BMP_DELTA) {
      if (output.length !== meta.size) throw new ArchiveError('Распакованный размер не совпадает с заголовком.');
      const layout = findBmpLayout(output);
      if (!layout) throw new ArchiveError('Не удалось применить BMP-фильтр.');
      output = applyBmpDelta(output, layout, true);
    } else if (meta.flags & FLAG_BYTE_DELTA) {
      if (output.length !== meta.size) throw new ArchiveError('Распакованный размер не совпадает с заголовком.');
      output = applyByteDelta(output, true);
    } else if (meta.flags & FLAG_BYTE_XOR) {
      if (output.length !== meta.size) throw new ArchiveError('Распакованный размер не совпадает с заголовком.');
      output = applyByteXor(output, true);
    } else {
      if (output.length !== meta.size) throw new ArchiveError('Распакованный размер не совпадает с заголовком.');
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
  findStridePredictors,
  findShuffleStrides,
  findRecordSizeCandidates,
  applyStridePredictor,
  makeSparseZeroStream,
  restoreSparseZeroStream,
  findRepeatedBlocks,
  encodeBlockDictionary,
  decodeBlockDictionary,
  compressLzh,
};
