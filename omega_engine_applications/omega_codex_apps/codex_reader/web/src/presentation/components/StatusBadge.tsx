import type { StatusCategory } from "../../domain/models";
import { classifyStatusTone } from "../../domain/policies";

export function StatusBadge({
  category,
  detail,
}: {
  readonly category: StatusCategory;
  readonly detail?: string;
}) {
  const tone = classifyStatusTone(category);
  const styleMap: Record<typeof tone.tone, { color: string; bg: string }> = {
    derived: { color: "var(--status-derived)", bg: "var(--status-derived-bg)" },
    owed: { color: "var(--status-owed)", bg: "var(--status-owed-bg)" },
    open: { color: "var(--status-open)", bg: "var(--status-open-bg)" },
    planned: { color: "var(--status-planned)", bg: "var(--status-planned-bg)" },
  };
  const colors = styleMap[tone.tone];
  return (
    <span
      className="inline-flex items-center rounded-md px-2 py-0.5 text-xs font-medium font-mono-code"
      style={{ color: colors.color, backgroundColor: colors.bg }}
      title={detail ?? tone.label}
    >
      {detail ?? tone.label}
    </span>
  );
}
