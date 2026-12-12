'use strict';

const { parentPort } = require('node:worker_threads');
const { compressBuffer, decompressBuffer } = require('./codec');

function copyForTransfer(buffer) {
  const result = new Uint8Array(buffer.length);
  result.set(buffer);
  return result;
}

parentPort.on('message', ({ id, operation, input }) => {
  try {
    const bytes = Buffer.from(input);
    const result = operation === 'compress'
      ? compressBuffer(bytes)
      : decompressBuffer(bytes);
    const transferable = copyForTransfer(result);
    parentPort.postMessage({ id, result: transferable.buffer }, [transferable.buffer]);
  } catch (error) {
    parentPort.postMessage({
      id,
      error: {
        code: error.code || 'internal_error',
        message: error.message || 'Не удалось обработать файл.',
      },
    });
  }
});
