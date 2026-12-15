import { exactText, formatBytes as exactBytes } from "@/lib/exact";

// Display helpers. Every value that came from a seed, a model reply or the
// engine reaches the page through text(), which returns a plain string for
// React to render as a text node. Nothing here produces markup.

export function text(v: unknown): string {
  if (v === null || v === undefined) return "";
  if (typeof v === "string") return v;
  if (typeof v === "number" || typeof v === "boolean" || typeof v === "bigint") return String(v);
  try {
    return JSON.stringify(v, null, 2) ?? "";
  } catch {
    return "";
  }
}

export function pretty(v: unknown): string {
  try {
    return JSON.stringify(v, null, 2) ?? "";
  } catch {
    return "";
  }
}

function num(v: unknown): number | null {
  return typeof v === "number" && Number.isFinite(v) ? v : null;
}

// A byte span may arrive as {start,end}, {start_byte,end_byte}, [a,b] or "a..b".
export function spanBounds(span: unknown): [number, number] | null {
  let a: number | null = null;
  let b: number | null = null;
  if (Array.isArray(span) && span.length >= 2) {
    a = num(span[0]);
    b = num(span[1]);
  } else if (span && typeof span === "object") {
    const o = span as Record<string, unknown>;
    a = num(o.start ?? o.start_byte);
    b = num(o.end ?? o.end_byte);
  } else if (typeof span === "string") {
    const m = /^\s*(\d+)\s*(?:\.\.|-|–|,)\s*(\d+)\s*$/.exec(span);
    if (m) {
      a = Number(m[1]);
      b = Number(m[2]);
    }
  }
  return a !== null && b !== null && a >= 0 && b >= a ? [a, b] : null;
}

export function formatSpan(span: unknown): string {
  if (span === null || span === undefined || span === "") return "no span recorded";
  const bounds = spanBounds(span);
  return bounds ? `bytes ${bounds[0]}–${bounds[1]}` : text(span);
}

// The text a byte span covers in the seed (spans are UTF-8 byte offsets).
export function sliceBytes(seed: string, span: unknown): string | null {
  const bounds = spanBounds(span);
  if (!bounds) return null;
  const bytes = new TextEncoder().encode(seed);
  if (bounds[1] > bytes.length) return null;
  return new TextDecoder("utf-8", { fatal: false }).decode(bytes.subarray(bounds[0], bounds[1]));
}

// What a weighted word-pattern residual does and does not say (acceptance test 10).
// The value is exact text or a safe integer (UX-01). A missing value is "not
// reported", never read as 0; a decimal or exponent is refused, not rounded.
// The engine still writes 0 when it has no value (prepare.rs as_i64().unwrap_or(0)),
// so until that changes a 0 here cannot be told apart from a missing value.
export function residualLabel(value: number | string | null | undefined): string {
  return exactText(value);
}

export function residualReading(value: number | string | null | undefined): string {
  if (value === null || value === undefined) return "not reported: the engine sent no residual for this run. It is not 0.";
  const shown = exactText(value);
  if (shown.startsWith("refused")) return `${shown}: the residual was not exact text, so it is not shown as a number.`;
  if (shown === "0") {
    return "0: these word checks found no catalogue patterns in this text. That says nothing about whether the prompt is sound, safe, true or complete.";
  }
  return `${shown}: the weighted count of catalogue word patterns these checks found. It is not a quality score, and a lower count does not by itself mean a better prompt.`;
}

export function shortHash(h: string | undefined | null, n = 12): string {
  return typeof h === "string" && h.length > 0 ? h.slice(0, n) : "—";
}

export function plural(n: number, one: string, many = `${one}s`): string {
  return `${n} ${n === 1 ? one : many}`;
}

// Exact: integer arithmetic only, no float formatting (UX-01).
export function formatBytes(n: number | string | undefined): string {
  return exactBytes(n);
}

// A diff item from the engine may be a string or an object with before/after.
export function diffParts(item: unknown): { before: string; after: string; where: string } {
  if (typeof item === "string") return { before: "", after: item, where: "" };
  if (item && typeof item === "object") {
    const o = item as Record<string, unknown>;
    const where =
      o.at_original_byte !== undefined
        ? `after byte ${text(o.at_original_byte)} of your text${o.anchor !== undefined ? ` (clause ${text(o.anchor)})` : ""}`
        : o.at !== undefined
          ? text(o.at)
          : o.span !== undefined
            ? formatSpan(o.span)
            : "";
    const before = text(o.before ?? o.removed ?? "");
    const after = text(o.after ?? o.added ?? o.inserted ?? "");
    if (before === "" && after === "") return { before: "", after: text(item), where };
    return { before, after, where };
  }
  return { before: "", after: text(item), where: "" };
}

export function listOf(v: unknown): string[] {
  if (v === null || v === undefined || v === "") return [];
  if (Array.isArray(v)) return v.map((x) => text(x));
  return [text(v)];
}
