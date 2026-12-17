// Fastest bulk IBAN checksum validator (ISO 13616 mod-97).
//
// One pass over the input bytes. Spaces are skipped and a-z upper-cased as
// they come; nothing is decoded to a string, so a non-ASCII letter is just
// bytes >= 128, which never match A-Z or 0-9 and so invalidate the line
// (or make it XX when they lead). Masking a byte with 223 upper-cases a-z
// and maps nothing else into A-Z ('[' and '{' land on 91, '`' on 64), so
// one range check settles letters.
//
// The checksum needs no division per character. For the rearranged
// digit string d0..d(m-1), the value is 10^(m-1) * sum(dk * 68^k) mod 97,
// because 68 is the inverse of 10 mod 97. So each character adds its
// value times a precomputed weight (a letter's two digits collapse to
// value * weight[k+1], since weight[k] is 10 * weight[k+1] mod 97), the
// sum stays under about 10^5, and only two mod operations run at the
// end of a line. Characters are fed from the fifth on, with the first
// four characters' values appended last. As soon as a line's answer is
// settled (fewer than two leading letters, a bad character, or a 35th
// character) the rest of the line is skipped by scanning for the LF,
// which benchmarked faster than a native indexOf call per such line.
// Answers are written byte by byte into one preallocated buffer.

import { readFileSync, writeFileSync, readdirSync } from 'node:fs';

const INV = new Int32Array(96);
const POW = new Int32Array(96);
for (let j = 0, a = 1, c = 1; j < 96; j++) {
  INV[j] = a;
  a = (a * 68) % 97;
  POW[j] = c;
  c = (c * 10) % 97;
}
// Shifted views of the weight tables: INV1[digitPos] is
// INV[digitPos + 1], and so on. The letter branch and the final
// checksum index the tables at fixed offsets from digitPos on every
// use, so the views drop that index arithmetic from the hot path.
// digitPos peaks at 60 (30 body letters), well inside 96.
const INV1 = INV.subarray(1);
const INV3 = INV.subarray(3);
const INV4 = INV.subarray(4);
const INV5 = INV.subarray(5);
const POW5 = POW.subarray(5);

const name = readdirSync('/input')[0];
const buf = readFileSync('/input/' + name);
const n = buf.length;

let cap = n > 1048576 ? n : 1048576;
let out = Buffer.allocUnsafe(cap);
let o = 0;
let i = 0;

while (i < n) {
  if (o + 11 > cap) {
    const bigger = Buffer.allocUnsafe(cap * 2);
    out.copy(bigger, 0, 0, o);
    out = bigger;
    cap *= 2;
  }

  // First non-space character.
  let b = buf[i];
  while (b === 32) {
    i++;
    if (i >= n) break;
    b = buf[i];
  }
  if (i >= n) {
    // Trailing spaces with no LF: one last spaces-only line.
    out[o++] = 88; out[o++] = 88; out[o++] = 32;
    out[o++] = 73; out[o++] = 78; out[o++] = 86; out[o++] = 65;
    out[o++] = 76; out[o++] = 73; out[o++] = 68; out[o++] = 10;
    break;
  }
  if (b === 10) {
    i++;
    out[o++] = 88; out[o++] = 88; out[o++] = 32;
    out[o++] = 73; out[o++] = 78; out[o++] = 86; out[o++] = 65;
    out[o++] = 76; out[o++] = 73; out[o++] = 68; out[o++] = 10;
    continue;
  }
  const c0 = b & 223;
  if (((c0 - 65) >>> 0) >= 26) {
    while (i < n && buf[i] !== 10) i++;
    if (i < n) i++;
    out[o++] = 88; out[o++] = 88; out[o++] = 32;
    out[o++] = 73; out[o++] = 78; out[o++] = 86; out[o++] = 65;
    out[o++] = 76; out[o++] = 73; out[o++] = 68; out[o++] = 10;
    continue;
  }
  i++;

  // Second non-space character.
  while (i < n && buf[i] === 32) i++;
  if (i >= n) {
    out[o++] = 88; out[o++] = 88; out[o++] = 32;
    out[o++] = 73; out[o++] = 78; out[o++] = 86; out[o++] = 65;
    out[o++] = 76; out[o++] = 73; out[o++] = 68; out[o++] = 10;
    break;
  }
  b = buf[i];
  if (b === 10) {
    i++;
    out[o++] = 88; out[o++] = 88; out[o++] = 32;
    out[o++] = 73; out[o++] = 78; out[o++] = 86; out[o++] = 65;
    out[o++] = 76; out[o++] = 73; out[o++] = 68; out[o++] = 10;
    continue;
  }
  const c1 = b & 223;
  if (((c1 - 65) >>> 0) >= 26) {
    while (i < n && buf[i] !== 10) i++;
    if (i < n) i++;
    out[o++] = 88; out[o++] = 88; out[o++] = 32;
    out[o++] = 73; out[o++] = 78; out[o++] = 86; out[o++] = 65;
    out[o++] = 76; out[o++] = 73; out[o++] = 68; out[o++] = 10;
    continue;
  }
  i++;

  // Rest of the line: two check digits, then alphanumerics whose values
  // feed the weighted checksum sum in rearranged order. charCount counts
  // non-space characters including the two country letters already read;
  // digitPos is the position in the rearranged digit string (a body
  // letter occupies two positions, a digit one), which is also the
  // index into the weight tables.
  let charCount = 2;
  let checkDigit1 = 0;
  let checkDigit2 = 0;
  let sum = 0;
  let digitPos = 0;
  let bad = false;
  while (i < n) {
    b = buf[i++];
    if (b === 10) break;
    if (b === 32) continue;
    charCount++;
    if (charCount > 34) {
      bad = true;
      while (i < n && buf[i] !== 10) i++;
      if (i < n) i++;
      break;
    }
    if (charCount <= 4) {
      // Positions 3-4 must be the numeric check digits; they are held
      // back and appended to the checksum after the body, below.
      if (((b - 48) >>> 0) >= 10) {
        bad = true;
        while (i < n && buf[i] !== 10) i++;
        if (i < n) i++;
        break;
      }
      if (charCount === 3) checkDigit1 = b - 48;
      else checkDigit2 = b - 48;
    } else if (((b - 48) >>> 0) < 10) {
      sum += (b - 48) * INV[digitPos];
      digitPos++;
    } else {
      const u = b & 223;
      if (((u - 65) >>> 0) >= 26) {
        bad = true;
        while (i < n && buf[i] !== 10) i++;
        if (i < n) i++;
        break;
      }
      sum += (u - 55) * INV1[digitPos];
      digitPos += 2;
    }
  }

  let valid = false;
  if (!bad && charCount >= 15) {
    // Append the held-back first four characters (country letters, then
    // check digits) at the digit positions following the body.
    sum += (c0 - 55) * INV1[digitPos] + (c1 - 55) * INV3[digitPos]
      + checkDigit1 * INV4[digitPos] + checkDigit2 * INV5[digitPos];
    valid = (POW5[digitPos] * (sum % 97)) % 97 === 1;
  }

  out[o++] = c0;
  out[o++] = c1;
  out[o++] = 32;
  if (valid) {
    out[o++] = 86; out[o++] = 65; out[o++] = 76; out[o++] = 73;
    out[o++] = 68; out[o++] = 10;
  } else {
    out[o++] = 73; out[o++] = 78; out[o++] = 86; out[o++] = 65;
    out[o++] = 76; out[o++] = 73; out[o++] = 68; out[o++] = 10;
  }
}

writeFileSync('/output/' + name.slice(0, -3) + '.out', out.subarray(0, o));
