import { useEffect, useMemo, useState } from "react";
import ReactMarkdown from "react-markdown";
import remarkGfm from "remark-gfm";
import type { TfqmBundle } from "../../domain/models";
import { useReader } from "../context/ReaderContext";

const PAGE_SIZE = 40;

export function TfqmPage() {
  const { useCases, setActiveClaimId } = useReader();
  const [bundle, setBundle] = useState<TfqmBundle | null>(null);
  const [tab, setTab] = useState<"records" | "migration" | "readme">("records");
  const [stageFilter, setStageFilter] = useState("ALL");
  const [query, setQuery] = useState("");
  const [page, setPage] = useState(0);

  useEffect(() => {
    setActiveClaimId(undefined);
    let alive = true;
    useCases.getTfqmBundle().then((res) => {
      if (alive && res.ok) setBundle(res.value);
    });
    return () => {
      alive = false;
    };
  }, [useCases, setActiveClaimId]);

  const stages = useMemo(() => {
    if (!bundle) return [];
    return Array.from(new Set(bundle.records.map((r) => r.stage))).sort();
  }, [bundle]);

  const filtered = useMemo(() => {
    if (!bundle) return [];
    const q = query.trim().toLowerCase();
    return bundle.records.filter((r) => {
      if (stageFilter !== "ALL" && r.stage !== stageFilter) return false;
      if (q && !`${r.recordId} ${r.stage} ${r.status} ${r.summary}`.toLowerCase().includes(q)) {
        return false;
      }
      return true;
    });
  }, [bundle, stageFilter, query]);

  const paged = filtered.slice(page * PAGE_SIZE, (page + 1) * PAGE_SIZE);
  const totalPages = Math.max(1, Math.ceil(filtered.length / PAGE_SIZE));

  return (
    <div className="space-y-6">
      <div>
        <h1 className="font-display text-3xl font-semibold">TFQM Source Graph & Migration</h1>
        <p className="mt-1 text-sm" style={{ color: "var(--muted)" }}>
          Absorbs <code className="font-mono-code">atlas/000-ATLAS-DAG/reconstruction_tfqm.tsv</code> (3,138 nodes
          & routes), <code className="font-mono-code">atlas/000-ATLAS-DAG/tfqm_migration.md</code>, and{" "}
          <code className="font-mono-code">atlas/000-ATLAS-DAG/README.md</code>.
        </p>
      </div>

      <div className="flex gap-2 border-b" style={{ borderColor: "var(--border)" }}>
        {(
          [
            ["records", `TFQM Records (${bundle?.records.length.toLocaleString() ?? 0})`],
            ["migration", "TFQM Migration Guide"],
            ["readme", "Atlas README & Status Rules"],
          ] as const
        ).map(([k, label]) => (
          <button
            key={k}
            type="button"
            onClick={() => setTab(k)}
            className="border-b-2 px-4 py-2 text-xs font-medium"
            style={{
              borderColor: tab === k ? "var(--accent)" : "transparent",
              color: tab === k ? "var(--accent)" : "var(--muted)",
            }}
          >
            {label}
          </button>
        ))}
      </div>

      {tab === "records" ? (
        <div className="codex-card overflow-hidden">
          <div
            className="relative z-30 flex flex-wrap items-center gap-3 border-b p-4"
            style={{ borderColor: "var(--border)", backgroundColor: "var(--panel-subtle)" }}
          >
            <input
              type="search"
              value={query}
              onChange={(e) => {
                setQuery(e.target.value);
                setPage(0);
              }}
              placeholder="Filter TFQ-* ID, stage, status..."
              className="codex-input flex-1 min-w-[200px] text-xs"
            />
            <select
              value={stageFilter}
              onChange={(e) => {
                setStageFilter(e.target.value);
                setPage(0);
              }}
              className="codex-input text-xs"
              aria-label="Filter TFQM stage"
            >
              <option value="ALL">All Stages ({stages.length})</option>
              {stages.map((s) => (
                <option key={s} value={s}>
                  {s}
                </option>
              ))}
            </select>
          </div>

          <div className="overflow-x-auto">
            <table className="w-full border-collapse text-left text-xs">
              <thead
                className="sticky top-0 z-10 border-b uppercase"
                style={{
                  backgroundColor: "var(--panel-subtle)",
                  borderColor: "var(--border)",
                  color: "var(--muted)",
                }}
              >
                <tr>
                  <th className="px-4 py-3">ID</th>
                  <th className="px-4 py-3">Type</th>
                  <th className="px-4 py-3">Stage</th>
                  <th className="px-4 py-3">Status</th>
                  <th className="px-4 py-3">Summary</th>
                </tr>
              </thead>
              <tbody>
                {paged.map((r) => (
                  <tr key={r.ordinal} className="border-b" style={{ borderColor: "var(--border)" }}>
                    <td className="whitespace-nowrap px-4 py-2.5 font-mono-code font-semibold">
                      {r.recordId}
                    </td>
                    <td className="whitespace-nowrap px-4 py-2.5 font-mono-code">{r.recordType}</td>
                    <td className="whitespace-nowrap px-4 py-2.5 font-mono-code">{r.stage}</td>
                    <td className="whitespace-nowrap px-4 py-2.5 font-mono-code">{r.status}</td>
                    <td className="px-4 py-2.5" style={{ color: "var(--muted)" }}>
                      {r.summary || r.outputId}
                    </td>
                  </tr>
                ))}
              </tbody>
            </table>
          </div>

          <div
            className="flex items-center justify-between border-t px-4 py-3 text-xs"
            style={{ borderColor: "var(--border)", color: "var(--muted)" }}
          >
            <span>{filtered.length.toLocaleString()} matching TFQM records</span>
            <div className="flex items-center gap-2">
              <button
                type="button"
                disabled={page === 0}
                onClick={() => setPage((p) => p - 1)}
                className="codex-btn-ghost py-1 text-xs"
              >
                Prev
              </button>
              <span className="font-mono-code">
                {page + 1} / {totalPages}
              </span>
              <button
                type="button"
                disabled={page + 1 >= totalPages}
                onClick={() => setPage((p) => p + 1)}
                className="codex-btn-ghost py-1 text-xs"
              >
                Next
              </button>
            </div>
          </div>
        </div>
      ) : (
        <div className="codex-card p-6">
          <div className="space-y-2 text-sm leading-relaxed [&>h1]:font-display [&>h1]:text-2xl [&>h2]:mt-4 [&>h2]:text-lg [&>h2]:font-semibold [&>p]:mb-2 [&>ul]:list-disc [&>ul]:pl-5 [&>table]:w-full [&>table]:text-xs [&_th]:border [&_th]:p-2 [&_td]:border [&_td]:p-2">
            <ReactMarkdown remarkPlugins={[remarkGfm]}>
              {tab === "migration"
                ? bundle?.migrationMarkdown || "No migration document loaded."
                : bundle?.atlasReadmeMarkdown || "No Atlas README loaded."}
            </ReactMarkdown>
          </div>
        </div>
      )}
    </div>
  );
}
