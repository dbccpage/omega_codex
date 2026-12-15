import { useEffect, useState } from "react";
import { Link, useParams } from "react-router-dom";
import type { ObligationCheckResult } from "../../domain/models";
import { useReader } from "../context/ReaderContext";
import { StatusBadge } from "../components/StatusBadge";

export function ObligationsPage() {
  const { id = "" } = useParams();
  const { useCases, setActiveClaimId } = useReader();
  const [includeMotivation, setIncludeMotivation] = useState(false);
  const [result, setResult] = useState<ObligationCheckResult | null>(null);
  const [loading, setLoading] = useState(true);
  const [errorMsg, setErrorMsg] = useState<string | null>(null);

  useEffect(() => {
    setActiveClaimId(id);
    let alive = true;
    setLoading(true);
    setErrorMsg(null);
    useCases.runObligationCheck(id, includeMotivation).then((res) => {
      if (!alive) return;
      setLoading(false);
      if (!res.ok) {
        setErrorMsg(res.error.message);
        return;
      }
      setResult(res.value);
    });
    return () => {
      alive = false;
    };
  }, [id, includeMotivation, useCases, setActiveClaimId]);

  const openCount = result ? result.rows.filter((r) => r.isOpenObligation).length : 0;

  return (
    <div className="space-y-6">
      <div className="flex flex-wrap items-center justify-between gap-3">
        <div>
          <p className="font-mono-code text-xs" style={{ color: "var(--muted)" }}>
            Obligation check for{" "}
            <Link
              to={`/claims/${encodeURIComponent(id)}`}
              className="hover:underline"
              style={{ color: "var(--accent)" }}
            >
              {id}
            </Link>
          </p>
          <h1 className="font-display mt-1 text-3xl font-semibold">
            Recorded Obligations ·{" "}
            <span className="font-mono-code text-xl">
              {result?.checkKind ?? "checking..."}
            </span>
          </h1>
          <p className="mt-1 text-xs" style={{ color: "var(--muted)" }}>
            Counts below apply strictly to the rows returned by this check, not the whole DAG.
          </p>
        </div>

        {result?.checkKind === "incoming_depth_2" && (
          <label className="codex-card flex cursor-pointer items-center gap-2 px-3 py-2 text-xs">
            <input
              type="checkbox"
              checked={includeMotivation}
              onChange={(e) => setIncludeMotivation(e.target.checked)}
            />
            Include non-deductive <code className="font-mono-code">motivates_bridge</code> edges
          </label>
        )}
      </div>

      {errorMsg && (
        <div className="codex-card p-4 text-sm" style={{ color: "var(--status-open)" }}>
          {errorMsg}
        </div>
      )}

      {loading ? (
        <div className="h-48 animate-pulse rounded-xl" style={{ backgroundColor: "var(--panel-subtle)" }} />
      ) : (
        result && (
          <>
            <div className="grid grid-cols-1 gap-4 sm:grid-cols-3">
              <div className="codex-card p-4">
                <p className="text-xs uppercase" style={{ color: "var(--muted)" }}>
                  Check Kind
                </p>
                <p className="mt-1 font-mono-code text-base font-semibold">{result.checkKind}</p>
              </div>
              <div className="codex-card p-4">
                <p className="text-xs uppercase" style={{ color: "var(--muted)" }}>
                  Returned Rows
                </p>
                <p className="mt-1 font-mono-code text-base font-semibold">{result.rows.length}</p>
              </div>
              <div className="codex-card p-4">
                <p className="text-xs uppercase" style={{ color: "var(--muted)" }}>
                  Open / Priced in Returned Rows
                </p>
                <p
                  className="mt-1 font-mono-code text-base font-semibold"
                  style={{ color: openCount > 0 ? "var(--status-open)" : "var(--status-derived)" }}
                >
                  {openCount}
                </p>
              </div>
            </div>

            <div className="codex-card overflow-hidden">
              {result.rows.length === 0 ? (
                <div className="p-6 text-sm" style={{ color: "var(--muted)" }}>
                  No recorded open or incoming obligation rows returned under{" "}
                  <code className="font-mono-code">{result.checkKind}</code>.
                </div>
              ) : (
                <div className="overflow-x-auto">
                  <table className="w-full border-collapse text-left text-sm">
                    <thead
                      className="sticky top-0 z-10 border-b text-xs uppercase"
                      style={{
                        backgroundColor: "var(--panel-subtle)",
                        borderColor: "var(--border)",
                        color: "var(--muted)",
                      }}
                    >
                      <tr>
                        <th className="px-4 py-3">Target ID</th>
                        <th className="px-4 py-3">Open Set?</th>
                        <th className="px-4 py-3">Status</th>
                        <th className="px-4 py-3">Edge / Hop</th>
                        <th className="px-4 py-3">Title</th>
                      </tr>
                    </thead>
                    <tbody>
                      {result.rows.map((row) => (
                        <tr key={row.targetId} className="border-b" style={{ borderColor: "var(--border)" }}>
                          <td className="whitespace-nowrap px-4 py-3 font-mono-code text-xs font-semibold">
                            <Link
                              to={`/claims/${encodeURIComponent(row.targetId)}`}
                              className="hover:underline"
                              style={{ color: "var(--accent)" }}
                            >
                              {row.targetId}
                            </Link>
                          </td>
                          <td className="whitespace-nowrap px-4 py-3 font-mono-code text-xs">
                            {row.isOpenObligation ? "YES (OWED)" : "NO"}
                          </td>
                          <td className="whitespace-nowrap px-4 py-3">
                            <StatusBadge category={row.statusCategory} detail={row.statusDetail} />
                          </td>
                          <td className="whitespace-nowrap px-4 py-3 font-mono-code text-xs" style={{ color: "var(--muted)" }}>
                            {row.edgeKind} {row.hopDepth > 0 ? `(hop ${row.hopDepth})` : ""}
                          </td>
                          <td className="px-4 py-3 text-xs">{row.title}</td>
                        </tr>
                      ))}
                    </tbody>
                  </table>
                </div>
              )}
            </div>

            {result.pricedIntermediateSteps.length > 0 && (
              <div className="codex-card p-5">
                <h2 className="font-display text-lg font-semibold">
                  Priced Intermediate Steps ({result.pricedIntermediateSteps.length})
                </h2>
                <ul className="mt-3 space-y-2 text-xs">
                  {result.pricedIntermediateSteps.map((ps, idx) => (
                    <li
                      key={idx}
                      className="rounded-lg border p-3"
                      style={{ borderColor: "var(--border)", backgroundColor: "var(--panel-subtle)" }}
                    >
                      <div className="font-semibold">{ps.step}</div>
                      <p className="mt-1" style={{ color: "var(--muted)" }}>
                        {ps.price}
                      </p>
                    </li>
                  ))}
                </ul>
              </div>
            )}
          </>
        )
      )}
    </div>
  );
}
