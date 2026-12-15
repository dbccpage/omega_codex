// Readings for the Quantum tab. Numbers are drawn exactly as returned: no floor
// under a bar, no rounding that turns a nonzero value into zero without saying so.

export const TOLERANCE = 1e-8;

// Heights as percent of the largest returned value. For a spectrum sorted
// largest first that is spectrum[i] / spectrum[0]. Zero stays zero.
export function barHeights(values: number[] | null | undefined): number[] {
  const v = (values ?? []).map((x) => (typeof x === "number" && Number.isFinite(x) && x > 0 ? x : 0));
  const top = v.reduce((m, x) => (x > m ? x : m), 0);
  if (!(top > 0)) return v.map(() => 0);
  return v.map((x) => (x / top) * 100);
}

// A floating-point diagnostic: values under the tolerance are noise, said so.
export function formatDiagnostic(v: number | null | undefined): string {
  if (typeof v !== "number" || !Number.isFinite(v)) return "—";
  if (Math.abs(v) < TOLERANCE) return "0 within tolerance";
  return String(Number(v.toPrecision(6)));
}

// "13/24" to a decimal by integer long division, truncated, never rounded up.
export function ratToDecimal(rat: string, digits = 10): string | null {
  const m = /^\s*(-?)(\d+)\s*\/\s*(\d+)\s*$/.exec(rat);
  if (!m) return null;
  const den = BigInt(m[3]);
  if (den === BigInt(0)) return null;
  let num = BigInt(m[2]);
  const whole = num / den;
  num = num % den;
  let frac = "";
  for (let i = 0; i < digits; i++) {
    num *= BigInt(10);
    frac += (num / den).toString();
    num %= den;
  }
  const body = digits > 0 ? `${whole}.${frac}` : `${whole}`;
  return `${m[1]}${body}`;
}

export type QuantumValue = { name: string; value: string; exact: boolean; decimal: string | null };

function valueOf(name: string, raw: unknown): QuantumValue {
  if (raw !== null && typeof raw === "object" && !Array.isArray(raw)) {
    const o = raw as Record<string, unknown>;
    const inner = o.rational ?? o.exact ?? o.value;
    const decimal = typeof o.decimal === "string" ? o.decimal : null;
    const isExact = o.rational !== undefined || o.exact !== undefined;
    if (typeof inner === "string") {
      return { name, value: inner, exact: isExact, decimal: decimal ?? (isExact ? ratToDecimal(inner) : null) };
    }
    if (typeof inner === "number") return { name, value: formatDiagnostic(inner), exact: false, decimal: null };
    return { name, value: JSON.stringify(raw), exact: false, decimal: null };
  }
  if (typeof raw === "number") return { name, value: formatDiagnostic(raw), exact: false, decimal: null };
  if (typeof raw === "string") return { name, value: raw, exact: /^-?\d+\/\d+$/.test(raw), decimal: /^-?\d+\/\d+$/.test(raw) ? ratToDecimal(raw) : null };
  return { name, value: raw === null || raw === undefined ? "—" : String(raw), exact: false, decimal: null };
}

// values may be {name: value} or [{name, value, ...}].
export function readingValues(values: unknown): QuantumValue[] {
  if (Array.isArray(values)) {
    return values.map((v, i) => {
      if (v && typeof v === "object") {
        const o = v as Record<string, unknown>;
        return valueOf(typeof o.name === "string" ? o.name : `value ${i + 1}`, o);
      }
      return valueOf(`value ${i + 1}`, v);
    });
  }
  if (values && typeof values === "object") {
    return Object.entries(values as Record<string, unknown>).map(([k, v]) => valueOf(k, v));
  }
  return [];
}

export function toleranceText(t: unknown): string {
  if (t === null || t === undefined || t === "") return "not stated";
  if (typeof t === "number") return `${t}`;
  if (typeof t === "string") return t;
  return JSON.stringify(t);
}

export const NOT_OFFERED =
  "Not offered, because this representation has no meaning for them: partial trace and entanglement (the 128 coordinates are hash buckets, not a tensor product of parts), mutually unbiased bases, POVMs and Bloch-sphere readings (a measurement basis on hash buckets has no operational meaning).";

export const WHAT_THIS_IS_NOT =
  "These readings describe a representation of your text: hashed words, word positions and word pairs in up to 16 consecutive slices. They are not a measure of meaning, truth, quality, certainty or understanding. Hash collisions can make different texts give the same matrix. Floating-point values are diagnostics, not certified values; exact readings are rational numbers.";

// ---- reading the engine's quantum record (omega.pfp.workbench-quantum.v1) ----

export type Rec = Record<string, unknown>;

export function asRec(v: unknown): Rec | null {
  return v !== null && typeof v === "object" && !Array.isArray(v) ? (v as Rec) : null;
}

export function asNums(v: unknown): number[] | null {
  return Array.isArray(v) && v.every((x) => typeof x === "number" && Number.isFinite(x)) ? (v as number[]) : null;
}

export function str(v: unknown): string | null {
  return typeof v === "string" ? v : null;
}

// An exact reading is {exact: "p/q", decimal: "0.12…"}: the fraction is the value,
// the decimal is a truncated rendering the engine made by integer division.
export function exactParts(v: unknown): { exact: string; decimal: string } | null {
  const o = asRec(v);
  if (!o) return null;
  const exact = str(o.exact);
  if (exact === null) return null;
  return { exact, decimal: str(o.decimal) ?? ratToDecimal(exact) ?? "" };
}

// A float from the f64 diagnostics, shown as the engine's text when it gave one,
// otherwise through formatDiagnostic (values under 1e-8 read "0 within tolerance").
export function floatText(value: unknown, textForm?: unknown): string {
  if (typeof value === "number" && Math.abs(value) < TOLERANCE) return "0 within tolerance";
  if (typeof textForm === "string" && textForm !== "") return textForm;
  return formatDiagnostic(typeof value === "number" ? value : null);
}
