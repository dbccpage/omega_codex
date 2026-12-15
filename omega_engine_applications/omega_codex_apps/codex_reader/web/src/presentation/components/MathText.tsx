import katex from "katex";

interface MathSegment {
  readonly kind: "text" | "inline" | "display";
  readonly value: string;
}

function splitMathSegments(input: string): readonly MathSegment[] {
  const segments: MathSegment[] = [];
  const pattern = /(\$\$[\s\S]+?\$\$|\$[^$\n]+?\$)/g;
  let lastIndex = 0;
  let match: RegExpExecArray | null;

  while ((match = pattern.exec(input)) !== null) {
    if (match.index > lastIndex) {
      segments.push({ kind: "text", value: input.slice(lastIndex, match.index) });
    }
    const token = match[0];
    if (token.startsWith("$$") && token.endsWith("$$")) {
      segments.push({ kind: "display", value: token.slice(2, -2).trim() });
    } else {
      segments.push({ kind: "inline", value: token.slice(1, -1).trim() });
    }
    lastIndex = match.index + token.length;
  }

  if (lastIndex < input.length) {
    segments.push({ kind: "text", value: input.slice(lastIndex) });
  }
  return segments;
}

export function MathText({
  text,
  className = "",
  fallbackFormula,
}: {
  readonly text: string;
  readonly className?: string;
  readonly fallbackFormula?: string;
}) {
  const segments = splitMathSegments(text);
  const hasMath = segments.some((s) => s.kind !== "text");

  return (
    <span className={className}>
      {segments.map((seg, idx) => {
        if (seg.kind === "text") {
          return <span key={idx}>{seg.value}</span>;
        }
        const html = katex.renderToString(seg.value, {
          displayMode: seg.kind === "display",
          throwOnError: false,
          strict: false,
          trust: false,
        });
        return (
          <span
            key={idx}
            className={seg.kind === "display" ? "my-1.5 block overflow-x-auto" : "inline-block align-baseline"}
            dangerouslySetInnerHTML={{ __html: html }}
          />
        );
      })}
      {!hasMath && fallbackFormula && (
        <span
          className="ml-2 inline-block align-baseline"
          dangerouslySetInnerHTML={{
            __html: katex.renderToString(fallbackFormula, {
              displayMode: false,
              throwOnError: false,
              strict: false,
              trust: false,
            }),
          }}
        />
      )}
    </span>
  );
}
