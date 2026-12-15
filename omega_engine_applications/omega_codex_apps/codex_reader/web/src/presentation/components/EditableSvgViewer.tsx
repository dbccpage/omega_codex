import { useRef, useState } from "react";
import { Download, RotateCcw, ZoomIn, ZoomOut } from "lucide-react";
import type { DagNodeV2, EdgeTransitionV2 } from "../../domain/v2Models";

export function EditableSvgViewer({
  node,
  edges,
  onSelectEdge,
}: {
  readonly node: DagNodeV2;
  readonly edges: readonly EdgeTransitionV2[];
  readonly onSelectEdge?: (edgeId: string) => void;
}) {
  const svgRef = useRef<SVGSVGElement | null>(null);
  const [strokeWidth, setStrokeWidth] = useState(2);
  const [edgeOpacity, setEdgeOpacity] = useState(0.88);
  const [annotation, setAnnotation] = useState("");
  const [zoom, setZoom] = useState(1);

  const incoming = edges.filter((e) => e.to_id === node.id).slice(0, 4);
  const outgoing = edges.filter((e) => e.from_id === node.id).slice(0, 4);

  function handleExportSvg() {
    const svg = svgRef.current;
    if (!svg) return;
    const serialized = new XMLSerializer().serializeToString(svg);
    const blob = new Blob([serialized], { type: "image/svg+xml;charset=utf-8" });
    const url = URL.createObjectURL(blob);
    const anchor = document.createElement("a");
    anchor.href = url;
    anchor.download = `${node.id}_diagram.svg`;
    anchor.click();
    URL.revokeObjectURL(url);
  }

  return (
    <div
      className="rounded-lg border p-3"
      style={{ borderColor: "var(--border)", backgroundColor: "var(--panel-subtle)" }}
    >
      <div className="mb-2 flex flex-wrap items-center justify-between gap-2">
        <span className="font-mono-code text-[11px] font-semibold uppercase tracking-wider" style={{ color: "var(--muted)" }}>
          Inline Editable SVG Diagram
        </span>
        <div className="flex flex-wrap items-center gap-1.5">
          <label className="flex items-center gap-1 text-[11px]" style={{ color: "var(--muted)" }}>
            Stroke
            <input
              type="range"
              min={1}
              max={5}
              step={0.5}
              value={strokeWidth}
              onChange={(e) => setStrokeWidth(Number(e.target.value))}
              aria-label="SVG stroke width"
              className="w-14 accent-[var(--accent)]"
            />
          </label>
          <label className="flex items-center gap-1 text-[11px]" style={{ color: "var(--muted)" }}>
            Opacity
            <input
              type="range"
              min={0.3}
              max={1}
              step={0.05}
              value={edgeOpacity}
              onChange={(e) => setEdgeOpacity(Number(e.target.value))}
              aria-label="SVG edge opacity"
              className="w-14 accent-[var(--accent)]"
            />
          </label>
          <button
            type="button"
            onClick={() => setZoom((z) => Math.max(0.75, Number((z - 0.15).toFixed(2))))}
            className="codex-btn-ghost p-1"
            aria-label="Zoom out diagram"
          >
            <ZoomOut className="h-3.5 w-3.5" />
          </button>
          <button
            type="button"
            onClick={() => setZoom((z) => Math.min(1.8, Number((z + 0.15).toFixed(2))))}
            className="codex-btn-ghost p-1"
            aria-label="Zoom in diagram"
          >
            <ZoomIn className="h-3.5 w-3.5" />
          </button>
          <button
            type="button"
            onClick={() => {
              setStrokeWidth(2);
              setEdgeOpacity(0.88);
              setAnnotation("");
              setZoom(1);
            }}
            className="codex-btn-ghost p-1"
            aria-label="Reset diagram edits"
          >
            <RotateCcw className="h-3.5 w-3.5" />
          </button>
          <button
            type="button"
            onClick={handleExportSvg}
            className="codex-btn-ghost flex items-center gap-1 px-2 py-1 text-[11px]"
          >
            <Download className="h-3 w-3" />
            Export SVG
          </button>
        </div>
      </div>

      <div className="mb-2">
        <input
          type="text"
          value={annotation}
          onChange={(e) => setAnnotation(e.target.value)}
          placeholder="Add curator diagram note (embedded in exported SVG)..."
          aria-label="SVG curator annotation"
          className="codex-input w-full py-1 text-xs"
        />
      </div>

      <div className="overflow-x-auto rounded border" style={{ borderColor: "var(--border)", backgroundColor: "var(--panel)" }}>
        <svg
          ref={svgRef}
          viewBox="0 0 460 190"
          role="img"
          aria-label={`Neighborhood diagram for ${node.id}`}
          style={{ width: `${zoom * 100}%`, height: "180px", display: "block" }}
        >
          <defs>
            <marker
              id={`arrow-${node.id}`}
              viewBox="0 0 10 10"
              refX="8"
              refY="5"
              markerWidth="6"
              markerHeight="6"
              orient="auto-start-reverse"
            >
              <path d="M 0 1 L 10 5 L 0 9 z" fill="var(--accent)" />
            </marker>
          </defs>

          {/* Center active node */}
          <rect
            x="170"
            y="68"
            width="120"
            height="48"
            rx="8"
            fill="var(--accent-soft)"
            stroke="var(--accent)"
            strokeWidth={strokeWidth}
          />
          <text
            x="230"
            y="89"
            textAnchor="middle"
            fill="var(--ink)"
            fontSize="11"
            fontFamily="var(--font-mono)"
            fontWeight="600"
          >
            {node.id}
          </text>
          <text
            x="230"
            y="105"
            textAnchor="middle"
            fill="var(--muted)"
            fontSize="9"
            fontFamily="var(--font-ui)"
          >
            {node.bucket} · {node.gate_status}
          </text>

          {/* Incoming edges */}
          {incoming.map((edge, idx) => {
            const y = 26 + idx * 42;
            const isBridge = edge.kind === "motivates_bridge" || !edge.is_deductive;
            return (
              <g
                key={edge.edge_id}
                onClick={() => onSelectEdge?.(edge.edge_id)}
                style={{ cursor: onSelectEdge ? "pointer" : "default" }}
              >
                <rect
                  x="14"
                  y={y}
                  width="96"
                  height="28"
                  rx="6"
                  fill="var(--panel-subtle)"
                  stroke="var(--border)"
                />
                <text
                  x="62"
                  y={y + 18}
                  textAnchor="middle"
                  fill="var(--ink)"
                  fontSize="10"
                  fontFamily="var(--font-mono)"
                >
                  {edge.from_id}
                </text>
                <path
                  d={`M 110 ${y + 14} C 138 ${y + 14}, 144 92, 168 92`}
                  fill="none"
                  stroke={isBridge ? "var(--status-owed)" : "var(--accent)"}
                  strokeWidth={strokeWidth}
                  strokeOpacity={edgeOpacity}
                  strokeDasharray={isBridge ? "6 4" : undefined}
                  className={isBridge ? "algebrica-bridge-edge" : "algebrica-deductive-edge"}
                  markerEnd={`url(#arrow-${node.id})`}
                />
              </g>
            );
          })}

          {/* Outgoing edges */}
          {outgoing.map((edge, idx) => {
            const y = 26 + idx * 42;
            const isBridge = edge.kind === "motivates_bridge" || !edge.is_deductive;
            return (
              <g
                key={edge.edge_id}
                onClick={() => onSelectEdge?.(edge.edge_id)}
                style={{ cursor: onSelectEdge ? "pointer" : "default" }}
              >
                <path
                  d={`M 290 92 C 316 92, 322 ${y + 14}, 348 ${y + 14}`}
                  fill="none"
                  stroke={isBridge ? "var(--status-owed)" : "var(--accent)"}
                  strokeWidth={strokeWidth}
                  strokeOpacity={edgeOpacity}
                  strokeDasharray={isBridge ? "6 4" : undefined}
                  className={isBridge ? "algebrica-bridge-edge" : "algebrica-deductive-edge"}
                  markerEnd={`url(#arrow-${node.id})`}
                />
                <rect
                  x="350"
                  y={y}
                  width="96"
                  height="28"
                  rx="6"
                  fill="var(--panel-subtle)"
                  stroke="var(--border)"
                />
                <text
                  x="398"
                  y={y + 18}
                  textAnchor="middle"
                  fill="var(--ink)"
                  fontSize="10"
                  fontFamily="var(--font-mono)"
                >
                  {edge.to_id}
                </text>
              </g>
            );
          })}

          {annotation.trim() && (
            <text
              x="230"
              y="176"
              textAnchor="middle"
              fill="var(--muted)"
              fontSize="10"
              fontFamily="var(--font-ui)"
            >
              {annotation.trim().slice(0, 72)}
            </text>
          )}
        </svg>
      </div>
    </div>
  );
}
