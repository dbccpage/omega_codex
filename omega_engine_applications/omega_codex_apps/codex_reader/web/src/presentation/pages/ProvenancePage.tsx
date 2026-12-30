import { useEffect, useState } from "react";
import type { ProvenanceItem } from "../../domain/models";
import { useReader } from "../context/ReaderContext";

const PAGE_SIZE = 40;

export function ProvenancePage() {
  const { useCases, setActiveClaimId } = useReader();
  const [query, setQuery] = useState("");
  const [onlyEdited, setOnlyEdited] = useState(false);
  const [rows, setRows] = useState<readonly ProvenanceItem[]>([]);
  const [page, setPage] = useState(0);

  useEffect(() => {
    setActiveClaimId(undefined);
    let alive = true;
    useCases.listProvenance(query).then((res) => {
      if (alive && res.ok) {
        setRows(res.value);
        setPage(0);
      }
    });
    return () => {
      alive = false;
    };
  }, [useCases, query, setActiveClaimId]);

  const filtered = onlyEdited ? rows.filter((r) => r.editedAfterCopy) : rows;
  const totalPages = Math.max(1, Math.ceil(filtered.length / PAGE_SIZE));
  const paged = filtered.slice(page * PAGE_SIZE, (page + 1) * PAGE_SIZE);

  return (
    <div className="space-y-6">
      <div>
        <h1 className="font-display text-3xl font-semibold">Atlas Source Custody & Provenance</h1>
        <p className="mt-1 text-sm" style={{ color: "var(--muted)" }}>
          Indexed from <code className="font-mono-code">atlas/000-ATLAS-DAG/PROVENANCE.json</code> (import SHA-256
          hashes, destination renames, and <code className="font-mono-code">edited_after_copy</code>{" "}
          custody flags).
        </p>
      </div>

      <div className="codex-card flex flex-wrap items-center gap-3 p-4">
        <input
          type="search"
          value={query}
          onChange={(e) => setQuery(e.target.value)}
          placeholder="Search path or SHA-256..."
          className="codex-input flex-1 min-w-[220px] text-xs"
        />
        <label className="flex cursor-pointer items-center gap-2 text-xs">
          <input
            type="checkbox"
            checked={onlyEdited}
            onChange={(e) => {
              setOnlyEdited(e.target.checked);
              setPage(0);
            }}
          />
          Only <code className="font-mono-code">edited_after_copy</code>
        </label>
      </div>

      <div className="codex-card overflow-hidden">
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
                <th className="px-4 py-3">Current Path</th>
                <th className="px-4 py-3">Category</th>
                <th className="px-4 py-3">SHA-256</th>
                <th className="px-4 py-3">Custody</th>
              </tr>
            </thead>
            <tbody>
              {paged.map((r) => (
                <tr key={r.ordinal} className="border-b" style={{ borderColor: "var(--border)" }}>
                  <td className="px-4 py-2.5 font-mono-code">
                    <div>{r.currentPath || r.sourcePath}</div>
                    {r.sourcePath && r.sourcePath !== r.currentPath && (
                      <div className="text-[11px]" style={{ color: "var(--muted)" }}>
                        from {r.sourcePath}
                      </div>
                    )}
                  </td>
                  <td className="whitespace-nowrap px-4 py-2.5 font-mono-code">{r.category}</td>
                  <td className="whitespace-nowrap px-4 py-2.5 font-mono-code" style={{ color: "var(--muted)" }}>
                    {r.sha256 ? r.sha256.slice(0, 16) : "—"}
                  </td>
                  <td className="whitespace-nowrap px-4 py-2.5 font-mono-code">
                    {r.editedAfterCopy ? "edited_after_copy" : "verbatim"}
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
          <span>{filtered.length.toLocaleString()} custody records</span>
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
    </div>
  );
}
