// Stored-ZIP helpers. The engine returns the ZIP as base64; the browser turns it
// into a Blob for download and can read its entries back (stored, no compression)
// to show the raw files and recompute their hashes. No library is needed.

const MAX_ENTRIES = 64;
export const MAX_ENTRY_BYTES = 1024 * 1024;

export function base64ToBytes(b64: string): Uint8Array {
  const clean = b64.replace(/\s+/g, "");
  const bin = atob(clean);
  const out = new Uint8Array(bin.length);
  for (let i = 0; i < bin.length; i++) out[i] = bin.charCodeAt(i);
  return out;
}

export function base64ToBlob(b64: string, type = "application/zip"): Blob {
  const bytes = base64ToBytes(b64);
  return new Blob([bytes as BlobPart], { type });
}

// Package entries are flat, fixed, safe names. Anything else is listed as unsafe
// and its bytes are never decoded or offered.
const SAFE_NAME = /^[A-Za-z0-9][A-Za-z0-9._-]{0,63}$/;
export function isSafeEntryName(name: string): boolean {
  return SAFE_NAME.test(name) && !name.includes("..");
}

let CRC_TABLE: Uint32Array | null = null;
export function crc32(bytes: Uint8Array): number {
  if (!CRC_TABLE) {
    CRC_TABLE = new Uint32Array(256);
    for (let n = 0; n < 256; n++) {
      let c = n;
      for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
      CRC_TABLE[n] = c >>> 0;
    }
  }
  let c = 0xffffffff;
  for (let i = 0; i < bytes.length; i++) c = CRC_TABLE[(c ^ bytes[i]) & 0xff] ^ (c >>> 8);
  return (c ^ 0xffffffff) >>> 0;
}

export type ZipEntry = { name: string; safe: boolean; size: number; crcOk: boolean | null; bytes: Uint8Array | null };
export type ZipRead = { entries: ZipEntry[]; problems: string[] };

export function readStoredZip(data: Uint8Array): ZipRead {
  const problems: string[] = [];
  const entries: ZipEntry[] = [];
  const view = new DataView(data.buffer, data.byteOffset, data.byteLength);
  let eocd = -1;
  for (let i = data.length - 22; i >= Math.max(0, data.length - 22 - 65535); i--) {
    if (view.getUint32(i, true) === 0x06054b50) {
      eocd = i;
      break;
    }
  }
  if (eocd < 0) return { entries, problems: ["Not a ZIP file: no end-of-archive record."] };
  const count = view.getUint16(eocd + 10, true);
  const cdSize = view.getUint32(eocd + 12, true);
  let p = view.getUint32(eocd + 16, true);
  if (count > MAX_ENTRIES) return { entries, problems: [`The archive lists ${count} entries; at most ${MAX_ENTRIES} are read.`] };
  if (p + cdSize > data.length) return { entries, problems: ["The central directory runs past the end of the file."] };
  const decoder = new TextDecoder("utf-8", { fatal: false });
  for (let i = 0; i < count; i++) {
    if (p + 46 > data.length || view.getUint32(p, true) !== 0x02014b50) {
      problems.push("A central directory entry is malformed; reading stopped.");
      break;
    }
    const method = view.getUint16(p + 10, true);
    const crc = view.getUint32(p + 16, true);
    const csize = view.getUint32(p + 20, true);
    const usize = view.getUint32(p + 24, true);
    const nlen = view.getUint16(p + 28, true);
    const elen = view.getUint16(p + 30, true);
    const clen = view.getUint16(p + 32, true);
    const local = view.getUint32(p + 42, true);
    const name = decoder.decode(data.subarray(p + 46, p + 46 + nlen));
    p += 46 + nlen + elen + clen;
    const safe = isSafeEntryName(name);
    if (!safe) {
      entries.push({ name, safe: false, size: usize, crcOk: null, bytes: null });
      continue;
    }
    if (method !== 0 || csize !== usize) {
      problems.push(`${name}: not a stored entry, so it is not shown.`);
      entries.push({ name, safe, size: usize, crcOk: null, bytes: null });
      continue;
    }
    if (usize > MAX_ENTRY_BYTES || local + 30 > data.length || view.getUint32(local, true) !== 0x04034b50) {
      problems.push(`${name}: entry is too large or its header is malformed.`);
      entries.push({ name, safe, size: usize, crcOk: null, bytes: null });
      continue;
    }
    const start = local + 30 + view.getUint16(local + 26, true) + view.getUint16(local + 28, true);
    if (start + usize > data.length) {
      problems.push(`${name}: data runs past the end of the file.`);
      entries.push({ name, safe, size: usize, crcOk: null, bytes: null });
      continue;
    }
    const bytes = data.subarray(start, start + usize);
    entries.push({ name, safe, size: usize, crcOk: crc32(bytes) === crc, bytes });
  }
  return { entries, problems };
}

export async function sha256Hex(bytes: Uint8Array): Promise<string | null> {
  const subtle = globalThis.crypto?.subtle;
  if (!subtle) return null;
  const digest = await subtle.digest("SHA-256", bytes as BufferSource);
  return Array.from(new Uint8Array(digest), (b) => b.toString(16).padStart(2, "0")).join("");
}

export function decodeUtf8(bytes: Uint8Array): string {
  return new TextDecoder("utf-8", { fatal: false }).decode(bytes);
}
