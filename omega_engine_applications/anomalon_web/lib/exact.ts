// Exact numbers for the web layer (ticket UX-01). Every count, price or
// residual the engine sends is read here as text into bigint, or refused with
// a named code. Nothing in this file produces or consumes a float: a decimal
// point or an exponent is refused, never rounded, and a missing value is
// "not reported", never 0.
//
// The canonical forms match omega_types::context_outcome::Price::exact in the
// Rust core: a natural is "0" or digits with no leading zero; a rational is a
// natural, or "p/q" with p > 0, q > 1 and gcd(p, q) = 1. Rust owns the wire;
// this file only reads it. AuthorityEffect: None.

export const MAX_EXACT_TEXT = 4096;

export type ExactRefusal = {
  ok: false;
  code: "NOT_TEXT" | "EMPTY" | "TOO_LONG" | "DECIMAL_POINT" | "EXPONENT" | "NOT_CANONICAL" | "NOT_REDUCED" | "ZERO_DENOMINATOR";
  detail: string;
};
export type Exact<T> = { ok: true; value: T } | ExactRefusal;
export type Rational = { num: bigint; den: bigint };

function refuse(code: ExactRefusal["code"], detail: string): ExactRefusal {
  return { ok: false, code, detail };
}

function screen(text: unknown): ExactRefusal | null {
  if (typeof text !== "string") return refuse("NOT_TEXT", "an exact value must be text, not a JSON number");
  if (text === "") return refuse("EMPTY", "empty text");
  if (text.length > MAX_EXACT_TEXT) return refuse("TOO_LONG", `longer than ${MAX_EXACT_TEXT} characters`);
  if (text.includes(".")) return refuse("DECIMAL_POINT", `"${text.slice(0, 40)}" has a decimal point`);
  if (/[eE]/.test(text)) return refuse("EXPONENT", `"${text.slice(0, 40)}" has an exponent`);
  return null;
}

const NATURAL = /^(0|[1-9][0-9]*)$/;

// A canonical natural number: "0" or digits without a leading zero.
export function parseNatural(text: unknown): Exact<bigint> {
  const bad = screen(text);
  if (bad) return bad;
  const t = text as string;
  if (!NATURAL.test(t)) return refuse("NOT_CANONICAL", `"${t.slice(0, 40)}" is not canonical natural text`);
  return { ok: true, value: BigInt(t) };
}

// A canonical integer: a natural, or "-" and a nonzero natural ("-0" is refused).
export function parseInteger(text: unknown): Exact<bigint> {
  const bad = screen(text);
  if (bad) return bad;
  const t = text as string;
  if (t.startsWith("-")) {
    const n = parseNatural(t.slice(1));
    if (!n.ok || n.value === BigInt(0)) return refuse("NOT_CANONICAL", `"${t.slice(0, 40)}" is not canonical integer text`);
    return { ok: true, value: -n.value };
  }
  return parseNatural(t);
}

function gcd(a: bigint, b: bigint): bigint {
  while (b !== BigInt(0)) [a, b] = [b, a % b];
  return a;
}

// A canonical nonnegative rational: "p" or reduced "p/q" with q > 1.
export function parseRational(text: unknown): Exact<Rational> {
  const bad = screen(text);
  if (bad) return bad;
  const t = text as string;
  const slash = t.indexOf("/");
  if (slash < 0) {
    const n = parseNatural(t);
    return n.ok ? { ok: true, value: { num: n.value, den: BigInt(1) } } : n;
  }
  const n = parseNatural(t.slice(0, slash));
  const d = parseNatural(t.slice(slash + 1));
  if (!n.ok || !d.ok) return refuse("NOT_CANONICAL", `"${t.slice(0, 40)}" is not canonical p/q text`);
  if (d.value === BigInt(0)) return refuse("ZERO_DENOMINATOR", `"${t.slice(0, 40)}" has a zero denominator`);
  if (d.value === BigInt(1) || n.value === BigInt(0)) return refuse("NOT_CANONICAL", `"${t.slice(0, 40)}" must be written without the denominator`);
  if (gcd(n.value, d.value) !== BigInt(1)) return refuse("NOT_REDUCED", `"${t.slice(0, 40)}" is not reduced`);
  return { ok: true, value: { num: n.value, den: d.value } };
}

export function formatRational(r: Rational): string {
  return r.den === BigInt(1) ? r.num.toString() : `${r.num}/${r.den}`;
}

// A value that may arrive as integer text or, from older engine fields, as a
// JSON number. A number is accepted only when it is a safe integer, so it was
// never rounded; anything else is refused.
export function readCount(v: unknown): Exact<bigint> {
  if (typeof v === "number") {
    return Number.isSafeInteger(v) ? { ok: true, value: BigInt(v) } : refuse("NOT_TEXT", `${String(v).slice(0, 40)} is not an exact integer`);
  }
  if (typeof v === "bigint") return { ok: true, value: v };
  return parseInteger(v);
}

// Integer micro-USD as dollars to six places. Missing or refused input is
// "unknown", never $0.
export function microUsd(v: unknown): string {
  if (v === null || v === undefined) return "unknown";
  const n = readCount(v);
  if (!n.ok || n.value < BigInt(0)) return "unknown";
  const million = BigInt(1_000_000);
  const frac = (n.value % million).toString().padStart(6, "0");
  return `$${n.value / million}.${frac}`;
}

// Bytes as B or KiB with one decimal, rounded half up in integer arithmetic.
export function formatBytes(v: unknown): string {
  const n = readCount(v);
  if (!n.ok || n.value < BigInt(0)) return "—";
  if (n.value < BigInt(1024)) return `${n.value} B`;
  const tenths = (n.value * BigInt(10) + BigInt(512)) / BigInt(1024);
  return `${tenths / BigInt(10)}.${tenths % BigInt(10)} KiB`;
}

// An exact value for display: integer or p/q text, or a safe-integer number.
// Missing is "not reported"; a refused value names why.
export function exactText(v: unknown): string {
  if (v === null || v === undefined) return "not reported";
  if (typeof v === "number" || typeof v === "bigint") {
    const n = readCount(v);
    return n.ok ? n.value.toString() : `refused (${n.code})`;
  }
  const r = parseRational(v);
  if (r.ok) return formatRational(r.value);
  const i = parseInteger(v);
  return i.ok ? i.value.toString() : `refused (${r.code})`;
}
