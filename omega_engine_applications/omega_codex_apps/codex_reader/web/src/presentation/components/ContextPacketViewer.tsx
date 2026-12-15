import { useState } from "react";
import { PackageCheck } from "lucide-react";
import type { ContextPacketV2 } from "../../domain/v2Models";
import { useReader } from "../context/ReaderContext";

export function ContextPacketViewer({
  defaultQuestion = "DER-52",
}: {
  readonly defaultQuestion?: string;
}) {
  const { useCases } = useReader();
  const [question, setQuestion] = useState(defaultQuestion);
  const [budget, setBudget] = useState(1200);
  const [packet, setPacket] = useState<ContextPacketV2 | null>(null);
  const [loading, setLoading] = useState(false);
  const [errorMsg, setErrorMsg] = useState<string | null>(null);

  async function handleBuild(e: React.FormEvent) {
    e.preventDefault();
    const q = question.trim();
    if (!q) return;
    setLoading(true);
    setErrorMsg(null);
    const res = await useCases.dagV2.buildPacket({
      question: q,
      token_budget: budget,
    });
    setLoading(false);
    if (!res.ok) {
      setErrorMsg(res.error.message);
      return;
    }
    setPacket(res.value);
  }

  return (
    <div
      className="space-y-2.5 rounded-lg border p-3 text-xs"
      style={{ borderColor: "var(--border)", backgroundColor: "var(--panel-subtle)" }}
    >
      <div className="flex items-center gap-1.5 font-semibold">
        <PackageCheck className="h-3.5 w-3.5" style={{ color: "var(--accent)" }} />
        <span>Bounded Context Packet Builder</span>
      </div>

      <form onSubmit={handleBuild} className="flex flex-wrap items-center gap-2">
        <input
          type="text"
          value={question}
          onChange={(e) => setQuestion(e.target.value)}
          placeholder="Node ID or question..."
          aria-label="Context packet question"
          className="codex-input min-w-0 flex-1 py-1 text-xs"
        />
        <input
          type="number"
          min={64}
          max={4000}
          value={budget}
          onChange={(e) => setBudget(Math.max(64, Math.min(4000, Number(e.target.value) || 64)))}
          aria-label="Token budget"
          className="codex-input w-20 py-1 text-xs font-mono-code"
        />
        <button type="submit" disabled={loading} className="codex-btn-ghost px-2.5 py-1 text-xs">
          {loading ? "Building..." : "Build Packet"}
        </button>
      </form>

      {errorMsg && (
        <p style={{ color: "var(--status-open)" }}>{errorMsg}</p>
      )}

      {packet && (
        <div className="space-y-2 rounded border p-2.5" style={{ borderColor: "var(--border)", backgroundColor: "var(--panel)" }}>
          <div className="flex flex-wrap items-center justify-between gap-2 font-mono-code text-[11px]">
            <span>
              {packet.estimated_tokens_used}/{packet.token_budget} tokens · {packet.budget_status}
            </span>
            <span>
              omitted_count: {packet.omitted_count} · rev {packet.snapshot_revision}
            </span>
          </div>
          <div className="text-[11px]" style={{ color: "var(--muted)" }}>
            Included nodes: {packet.included_nodes.map((n) => n.id).join(", ") || "none"}
          </div>
          <div className="text-[11px]" style={{ color: "var(--muted)" }}>
            Terms: {Object.keys(packet.included_term_definitions).join(", ") || "none"}
          </div>
        </div>
      )}
    </div>
  );
}
