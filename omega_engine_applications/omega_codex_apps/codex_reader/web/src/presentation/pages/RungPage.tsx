import { useEffect, useState } from "react";
import { Link, useParams } from "react-router-dom";
import type { ReadingStepItem, RungInfo, RungMicroStepItem } from "../../domain/models";
import { useReader } from "../context/ReaderContext";

export function RungPage() {
  const { rung } = useParams();
  const { useCases, setActiveClaimId } = useReader();
  const [rungs, setRungs] = useState<readonly RungInfo[]>([]);
  const [steps, setSteps] = useState<readonly ReadingStepItem[]>([]);
  const [microSteps, setMicroSteps] = useState<readonly RungMicroStepItem[]>([]);
  const [tab, setTab] = useState<"steps" | "micro">("steps");
  const [loading, setLoading] = useState(true);

  const activeRung = (rung ?? "R1").toUpperCase();

  useEffect(() => {
    setActiveClaimId(undefined);
    let alive = true;
    setLoading(true);
    Promise.all([
      useCases.listRungs(),
      useCases.listReadingSteps(activeRung),
      useCases.listRungMicroSteps(activeRung),
    ]).then(([rRes, sRes, mRes]) => {
      if (!alive) return;
      setLoading(false);
      if (rRes.ok) setRungs(rRes.value);
      if (sRes.ok) setSteps(sRes.value);
      if (mRes.ok) setMicroSteps(mRes.value);
    });
    return () => {
      alive = false;
    };
  }, [activeRung, useCases, setActiveClaimId]);

  const currentRung = rungs.find((r) => r.rungKey === activeRung);

  return (
    <div className="space-y-6">
      <div>
        <h1 className="font-display text-3xl font-semibold">Seven-Rung Reading Path</h1>
        <p className="mt-1 text-sm" style={{ color: "var(--muted)" }}>
          Replaces <code className="font-mono-code">atlas/000-ATLAS-DAG/reconstruction_map.html</code>,{" "}
          <code className="font-mono-code">reconstruction_steps.tsv</code>, and the four priced
          rung micro-step tables (R1–R4).
        </p>
      </div>

      {/* Rung selector strip */}
      <div className="flex flex-wrap gap-2">
        {rungs.map((r) => {
          const isCur = r.rungKey === activeRung;
          return (
            <Link
              key={r.rungKey}
              to={`/read/${r.rungKey}`}
              className="codex-card px-3.5 py-2 text-xs no-underline transition-colors"
              style={{
                borderColor: isCur ? "var(--accent)" : "var(--border)",
                backgroundColor: isCur ? "var(--accent-soft)" : "var(--panel)",
                color: isCur ? "var(--accent)" : "var(--ink)",
              }}
            >
              <span className="font-mono-code font-semibold">{r.rungKey}</span> · {r.name}
            </Link>
          );
        })}
      </div>

      {currentRung && (
        <div className="codex-card p-6">
          <div className="flex flex-wrap items-center justify-between gap-2">
            <h2 className="font-display text-2xl font-semibold">
              {currentRung.rungKey} · {currentRung.name}
            </h2>
            <span
              className="rounded-md px-2.5 py-1 font-mono-code text-xs font-semibold"
              style={{ backgroundColor: "var(--panel-subtle)", color: "var(--accent)" }}
            >
              {currentRung.status}
            </span>
          </div>
          <p className="mt-2 text-sm">{currentRung.about}</p>
          <p className="mt-2 text-xs" style={{ color: "var(--muted)" }}>
            <strong>Exit test:</strong> {currentRung.exitTest}
          </p>
        </div>
      )}

      {/* Steps vs Priced Micro-Steps tabs */}
      <div className="flex items-center gap-2 border-b" style={{ borderColor: "var(--border)" }}>
        <button
          type="button"
          onClick={() => setTab("steps")}
          className="border-b-2 px-4 py-2 text-xs font-medium"
          style={{
            borderColor: tab === "steps" ? "var(--accent)" : "transparent",
            color: tab === "steps" ? "var(--accent)" : "var(--muted)",
          }}
        >
          Ordered Reading Steps ({steps.length})
        </button>
        {microSteps.length > 0 && (
          <button
            type="button"
            onClick={() => setTab("micro")}
            className="border-b-2 px-4 py-2 text-xs font-medium"
            style={{
              borderColor: tab === "micro" ? "var(--accent)" : "transparent",
              color: tab === "micro" ? "var(--accent)" : "var(--muted)",
            }}
          >
            Priced Micro-Steps ({microSteps.length})
          </button>
        )}
      </div>

      {loading ? (
        <div className="h-48 animate-pulse rounded-xl" style={{ backgroundColor: "var(--panel-subtle)" }} />
      ) : tab === "steps" ? (
        <div className="space-y-3">
          {steps.map((s) => (
            <div key={s.dagId} className="codex-card p-4">
              <div className="flex flex-wrap items-center justify-between gap-2">
                <div className="flex flex-wrap items-center gap-2">
                  <span
                    className="rounded px-2 py-0.5 font-mono-code text-xs"
                    style={{ backgroundColor: "var(--panel-subtle)", color: "var(--muted)" }}
                  >
                    Step {s.stepInRung}
                  </span>
                  <Link
                    to={`/claims/${encodeURIComponent(s.dagId)}`}
                    className="font-mono-code text-sm font-semibold hover:underline"
                    style={{ color: "var(--accent)" }}
                  >
                    {s.dagId}
                  </Link>
                  <span className="text-sm font-medium">{s.caption}</span>
                </div>
                <div className="flex items-center gap-2 text-xs">
                  {s.openObligationsInClosure.length > 0 && (
                    <Link
                      to={`/claims/${encodeURIComponent(s.dagId)}/obligations`}
                      className="rounded px-2 py-0.5 font-mono-code no-underline"
                      style={{
                        backgroundColor: "var(--status-open-bg)",
                        color: "var(--status-open)",
                      }}
                    >
                      {s.openObligationsInClosure.length} open in closure
                    </Link>
                  )}
                  <Link
                    to={`/claims/${encodeURIComponent(s.dagId)}/obligations`}
                    className="codex-btn-ghost py-1 text-xs no-underline"
                  >
                    Obligations
                  </Link>
                </div>
              </div>
              {s.priceOrResultOnTerms && (
                <p className="mt-2 text-xs leading-relaxed" style={{ color: "var(--muted)" }}>
                  {s.priceOrResultOnTerms}
                </p>
              )}
            </div>
          ))}
        </div>
      ) : (
        <div className="codex-card overflow-x-auto">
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
                <th className="px-4 py-3">Section</th>
                <th className="px-4 py-3">DAG ID</th>
                <th className="px-4 py-3">Step</th>
                <th className="px-4 py-3">Price / Term Cost</th>
                <th className="px-4 py-3">Status</th>
              </tr>
            </thead>
            <tbody>
              {microSteps.map((m) => (
                <tr key={m.rowOrdinal} className="border-b" style={{ borderColor: "var(--border)" }}>
                  <td className="px-4 py-2.5 font-medium">{m.section}</td>
                  <td className="whitespace-nowrap px-4 py-2.5 font-mono-code">
                    <Link
                      to={`/claims/${encodeURIComponent(m.dagId)}`}
                      className="hover:underline"
                      style={{ color: "var(--accent)" }}
                    >
                      {m.dagId}
                    </Link>
                  </td>
                  <td className="px-4 py-2.5">{m.stepLabel}</td>
                  <td className="px-4 py-2.5" style={{ color: "var(--muted)" }}>
                    {m.price}
                  </td>
                  <td className="whitespace-nowrap px-4 py-2.5 font-mono-code">{m.dagStatus}</td>
                </tr>
              ))}
            </tbody>
          </table>
        </div>
      )}
    </div>
  );
}
