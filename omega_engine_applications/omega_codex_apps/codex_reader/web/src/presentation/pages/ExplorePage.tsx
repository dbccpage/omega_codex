import { useCallback, useEffect, useMemo, useRef, useState } from "react";
import { useSearchParams } from "react-router-dom";
import { Compass, Layers, Search, SlidersHorizontal } from "lucide-react";
import type {
  DagBucketV2,
  DagNodeV2,
  EdgeTransitionV2,
  GraphOverviewV2,
  HybridSearchHitV2,
  NodeDetailV2,
  PrerequisiteChainV2,
} from "../../domain/v2Models";
import {
  extractRungTier,
  isLargeGraphClusterMode,
  mergeSubjectSystems,
  resolveFilteredNodesV2,
  selectClusterRepresentativeNodes,
  SPINE_RUNGS,
} from "../../domain/v2Policies";
import { useReader } from "../context/ReaderContext";
import { ContextPacketViewer } from "../components/ContextPacketViewer";
import { DagLayered2D } from "../components/DagLayered2D";
import { DagSphere3D } from "../components/DagSphere3D";
import { EdgeTermsDrawer } from "../components/EdgeTermsDrawer";
import { EditableSvgViewer } from "../components/EditableSvgViewer";
import { LocatorHealthPanel } from "../components/LocatorHealthPanel";
import { MathText } from "../components/MathText";
import { PrerequisiteChainPanel } from "../components/PrerequisiteChainPanel";

function detectReducedMotion(): boolean {
  if (typeof window === "undefined" || typeof window.matchMedia !== "function") {
    return false;
  }
  return window.matchMedia("(prefers-reduced-motion: reduce)").matches;
}

function detectWebglUnavailable(): boolean {
  if (typeof document === "undefined") return false;
  try {
    const probe = document.createElement("canvas");
    return !(probe.getContext("webgl2") || probe.getContext("webgl"));
  } catch {
    return true;
  }
}

export function ExplorePage() {
  const { useCases, setChatOpen, setActiveClaimId } = useReader();
  const [searchParams, setSearchParams] = useSearchParams();

  const [overview, setOverview] = useState<GraphOverviewV2 | null>(null);
  const [baseTotalNodes, setBaseTotalNodes] = useState(0);
  const [loadingOverview, setLoadingOverview] = useState(true);
  const [overviewError, setOverviewError] = useState<string | null>(null);

  const graphIsTruncatedRef = useRef(false);
  const lastOverviewFilterKeyRef = useRef<string | null>(null);

  const [webglUnavailable, setWebglUnavailable] = useState<boolean>(detectWebglUnavailable);
  const [viewMode, setViewMode] = useState<"3D" | "2D">(() =>
    detectWebglUnavailable() ? "2D" : "3D"
  );
  const [reducedMotion, setReducedMotion] = useState<boolean>(detectReducedMotion);
  const [autoRotatePref, setAutoRotatePref] = useState<boolean>(() => !detectReducedMotion());

  // Filters
  const [bucketFilter, setBucketFilter] = useState<DagBucketV2 | "ALL">("ALL");
  const [subjectFilter, setSubjectFilter] = useState<string>("ALL");
  const [gateFilter, setGateFilter] = useState<string>("ALL");
  const [layerFilter, setLayerFilter] = useState<string>("ALL");
  const [holdsOnFilter, setHoldsOnFilter] = useState<string>("");
  const [searchQuery, setSearchQuery] = useState<string>("");
  const [hybridHits, setHybridHits] = useState<readonly HybridSearchHitV2[] | null>(null);
  const [searchingHybrid, setSearchingHybrid] = useState(false);

  // Selected node + detail (AbortController + sequence guard)
  const [selectedNodeId, setSelectedNodeId] = useState<string | null>(null);
  const [nodeDetail, setNodeDetail] = useState<NodeDetailV2 | null>(null);
  const [chainDetail, setChainDetail] = useState<PrerequisiteChainV2 | null>(null);
  const [includeNonDeductive, setIncludeNonDeductive] = useState(false);
  const [loadingDetail, setLoadingDetail] = useState(false);
  const [detailError, setDetailError] = useState<string | null>(null);

  const nodeAbortRef = useRef<AbortController | null>(null);
  const nodeReqSeqRef = useRef(0);

  // Edge drawer synced with ?edge=
  const activeEdgeId = searchParams.get("edge");
  const effectiveAutoRotate = !reducedMotion && autoRotatePref;

  useEffect(() => {
    if (typeof window === "undefined" || typeof window.matchMedia !== "function") return;
    const mq = window.matchMedia("(prefers-reduced-motion: reduce)");
    const onChange = () => {
      setReducedMotion(mq.matches);
      if (mq.matches) setAutoRotatePref(false);
    };
    onChange();
    mq.addEventListener("change", onChange);
    return () => mq.removeEventListener("change", onChange);
  }, []);

  useEffect(() => {
    window.__DAG_EXPLORER_STATE__ = {
      reducedMotion,
      autoRotate: effectiveAutoRotate,
      mode: viewMode,
    };
  }, [reducedMotion, effectiveAutoRotate, viewMode]);

  useEffect(() => {
    const filterKey = `${subjectFilter}::${bucketFilter}`;
    const isInitialLoad = lastOverviewFilterKeyRef.current === null;
    const shouldFetch =
      isInitialLoad ||
      (filterKey !== lastOverviewFilterKeyRef.current &&
        (graphIsTruncatedRef.current || lastOverviewFilterKeyRef.current !== "ALL::ALL"));
    if (!shouldFetch) return;

    const controller = new AbortController();
    setLoadingOverview(true);
    setOverviewError(null);
    useCases.dagV2
      .getOverview(
        {
          limit: 1000,
          ...(subjectFilter !== "ALL" ? { subject: subjectFilter } : {}),
          ...(bucketFilter !== "ALL" ? { bucket: bucketFilter } : {}),
        },
        controller.signal
      )
      .then((res) => {
        if (controller.signal.aborted) return;
        setLoadingOverview(false);
        if (!res.ok) {
          if (res.error.code !== "ABORTED") {
            setOverviewError(res.error.message);
          }
          return;
        }
        lastOverviewFilterKeyRef.current = filterKey;
        if (res.value.total_nodes > res.value.nodes.length) {
          graphIsTruncatedRef.current = true;
        }
        if (subjectFilter === "ALL" && bucketFilter === "ALL") {
          setBaseTotalNodes(res.value.total_nodes);
        }
        setOverview(res.value);
        const preferred =
          res.value.nodes.find((n) => n.id === "DER-52")?.id ?? res.value.nodes[0]?.id ?? null;
        if (preferred) {
          setSelectedNodeId((prev) => prev ?? preferred);
        }
      });
    return () => controller.abort();
  }, [useCases.dagV2, subjectFilter, bucketFilter]);

  const loadNodeDetail = useCallback(
    (nodeId: string, withBridges: boolean) => {
      nodeAbortRef.current?.abort();
      const controller = new AbortController();
      nodeAbortRef.current = controller;
      const reqSeq = ++nodeReqSeqRef.current;

      setLoadingDetail(true);
      setDetailError(null);
      setActiveClaimId(nodeId);

      Promise.all([
        useCases.dagV2.getNode(nodeId, controller.signal),
        useCases.dagV2.getPrerequisiteChain(nodeId, withBridges, controller.signal),
      ]).then(([nodeRes, chainRes]) => {
        if (controller.signal.aborted || reqSeq !== nodeReqSeqRef.current) return;
        setLoadingDetail(false);
        if (!nodeRes.ok) {
          if (nodeRes.error.code !== "ABORTED") {
            setDetailError(nodeRes.error.message);
            setNodeDetail(null);
          }
          return;
        }
        setNodeDetail(nodeRes.value);
        if (chainRes.ok) {
          setChainDetail(chainRes.value);
        } else if (chainRes.error.code !== "ABORTED") {
          setChainDetail(null);
        }
      });
    },
    [useCases.dagV2, setActiveClaimId]
  );

  useEffect(() => {
    if (!selectedNodeId) return;
    loadNodeDetail(selectedNodeId, includeNonDeductive);
    return () => {
      nodeAbortRef.current?.abort();
    };
  }, [selectedNodeId, includeNonDeductive, loadNodeDetail]);

  function handleSelectNode(nodeId: string) {
    if (nodeId === selectedNodeId) {
      loadNodeDetail(nodeId, includeNonDeductive);
      return;
    }
    setSelectedNodeId(nodeId);
  }

  function handleSelectEdge(edgeId: string) {
    const next = new URLSearchParams(searchParams);
    next.set("edge", edgeId);
    setSearchParams(next, { replace: false });
  }

  function handleCloseEdgeDrawer() {
    const next = new URLSearchParams(searchParams);
    next.delete("edge");
    setSearchParams(next, { replace: true });
  }

  async function handleHybridSearch(e: React.FormEvent) {
    e.preventDefault();
    const q = searchQuery.trim();
    if (!q) {
      setHybridHits(null);
      return;
    }
    setSearchingHybrid(true);
    const res = await useCases.dagV2.searchHybrid({
      query: q,
      subject_filter: subjectFilter !== "ALL" ? subjectFilter : null,
      bucket_filter: bucketFilter !== "ALL" ? bucketFilter : null,
      limit: 50,
    });
    setSearchingHybrid(false);
    if (res.ok) {
      setHybridHits(res.value.hits);
      if (res.value.hits[0]) {
        handleSelectNode(res.value.hits[0].id);
      }
    } else {
      setHybridHits(null);
    }
  }

  const allNodes: readonly DagNodeV2[] = overview?.nodes ?? [];
  const allEdges: readonly EdgeTransitionV2[] = overview?.edges ?? [];
  const totalGraphNodes = Math.max(baseTotalNodes, overview?.total_nodes ?? 0, allNodes.length);
  const largeGraphMode = isLargeGraphClusterMode(totalGraphNodes);

  const subjectSystems = useMemo(
    () => mergeSubjectSystems(overview?.subject_systems ?? []),
    [overview?.subject_systems]
  );

  const filteredNodes = useMemo(
    () =>
      resolveFilteredNodesV2({
        allNodes,
        criteria: {
          bucket: bucketFilter,
          subject: subjectFilter,
          gateStatus: gateFilter,
          layer: layerFilter,
          holdsOnTerm: holdsOnFilter,
          query: searchQuery,
        },
        hybridHits,
      }),
    [allNodes, bucketFilter, subjectFilter, gateFilter, layerFilter, holdsOnFilter, searchQuery, hybridHits]
  );

  const filteredEdges = useMemo(() => {
    const ids = new Set(filteredNodes.map((n) => n.id));
    return allEdges.filter((e) => ids.has(e.from_id) && ids.has(e.to_id));
  }, [allEdges, filteredNodes]);

  // Capped representative nodes for quick-access chips so DOM stays fast and <= 200 labels on >500-node graphs
  const quickStripNodes = useMemo(
    () => selectClusterRepresentativeNodes(filteredNodes, filteredEdges, selectedNodeId ?? undefined, 80),
    [filteredNodes, filteredEdges, selectedNodeId]
  );

  // Representative edges ensuring both deductive and motivates_bridge edges appear in SVG DOM
  const quickStripEdges = useMemo(() => {
    const bridge = filteredEdges.filter((e) => e.kind === "motivates_bridge" || !e.is_deductive).slice(0, 6);
    const deductive = filteredEdges.filter((e) => e.kind !== "motivates_bridge" && e.is_deductive).slice(0, 8);
    const seen = new Set<string>();
    const combined: EdgeTransitionV2[] = [];
    for (const e of [...deductive, ...bridge]) {
      if (!seen.has(e.edge_id)) {
        seen.add(e.edge_id);
        combined.push(e);
      }
    }
    return combined;
  }, [filteredEdges]);

  const activeNode: DagNodeV2 | null =
    nodeDetail?.node ??
    allNodes.find((n) => n.id === selectedNodeId) ??
    filteredNodes.find((n) => n.id === selectedNodeId) ??
    filteredNodes[0] ??
    null;
  const activeEdges: readonly EdgeTransitionV2[] = useMemo(() => {
    if (!nodeDetail) {
      return activeNode
        ? allEdges.filter((e) => e.from_id === activeNode.id || e.to_id === activeNode.id)
        : [];
    }
    return [...nodeDetail.incoming_edges, ...nodeDetail.outgoing_edges];
  }, [nodeDetail, activeNode, allEdges]);

  return (
    <div
      className="space-y-5"
      data-reduced-motion={reducedMotion ? "true" : "false"}
      data-auto-rotate={effectiveAutoRotate ? "true" : "false"}
      data-cluster-focus={largeGraphMode ? "true" : "false"}
    >
      {/* Editorial Header */}
      <div className="flex flex-wrap items-end justify-between gap-4">
        <div>
          <div className="flex flex-wrap items-center gap-2">
            <h1 className="font-display text-3xl font-semibold">Interactive DAG Explorer</h1>
            {webglUnavailable && (
              <span
                className="rounded-md px-2.5 py-0.5 font-mono-code text-xs font-semibold"
                style={{ backgroundColor: "var(--status-owed-bg)", color: "var(--status-owed)" }}
              >
                2D (WebGL unavailable fallback)
              </span>
            )}
            {reducedMotion && (
              <span
                className="rounded-md px-2.5 py-0.5 font-mono-code text-xs"
                style={{ backgroundColor: "var(--panel-subtle)", color: "var(--muted)" }}
              >
                Reduced Motion (static frame)
              </span>
            )}
          </div>
          <p className="mt-1 text-sm" style={{ color: "var(--muted)" }}>
            Multi-scale DAG explorer across{" "}
            <MathText text="$D_1 \xleftrightarrow{\text{Terms}} D_2$" /> ·{" "}
            {totalGraphNodes.toLocaleString()} nodes · {(overview?.total_edges ?? allEdges.length).toLocaleString()} edges
          </p>
        </div>

        {/* Mode Switch (3D / 2D) */}
        <div className="flex flex-wrap items-center gap-2">
          <div
            className="flex items-center rounded-lg border p-0.5"
            style={{ borderColor: "var(--border)", backgroundColor: "var(--panel-subtle)" }}
            role="group"
            aria-label="Explorer view mode"
          >
            <button
              type="button"
              onClick={() => {
                if (!webglUnavailable) setViewMode("3D");
              }}
              disabled={webglUnavailable}
              className="flex items-center gap-1.5 rounded-md px-3 py-1.5 text-xs font-semibold transition-colors"
              style={{
                backgroundColor: viewMode === "3D" ? "var(--panel)" : "transparent",
                color: viewMode === "3D" ? "var(--accent)" : "var(--muted)",
              }}
              aria-pressed={viewMode === "3D"}
            >
              <Compass className="h-3.5 w-3.5" />
              3D
            </button>
            <button
              type="button"
              onClick={() => setViewMode("2D")}
              className="flex items-center gap-1.5 rounded-md px-3 py-1.5 text-xs font-semibold transition-colors"
              style={{
                backgroundColor: viewMode === "2D" ? "var(--panel)" : "transparent",
                color: viewMode === "2D" ? "var(--accent)" : "var(--muted)",
              }}
              aria-pressed={viewMode === "2D"}
            >
              <Layers className="h-3.5 w-3.5" />
              2D
            </button>
          </div>

          {viewMode === "3D" && !webglUnavailable && (
            <button
              type="button"
              disabled={reducedMotion}
              onClick={() => setAutoRotatePref((r) => !r)}
              className="codex-btn-ghost text-xs"
            >
              {effectiveAutoRotate ? "Pause Orbit" : "Orbit Paused"}
            </button>
          )}
        </div>
      </div>

      {/* Faceted Filters & Hybrid Search (z-30) */}
      <div className="codex-card relative z-30 p-4">
        <form onSubmit={handleHybridSearch} className="grid grid-cols-1 gap-3 md:grid-cols-6">
          <div className="md:col-span-2">
            <label htmlFor="explore-search" className="mb-1 block text-[11px] font-semibold uppercase" style={{ color: "var(--muted)" }}>
              Hybrid Search
            </label>
            <div className="flex gap-1.5">
              <input
                id="explore-search"
                type="search"
                value={searchQuery}
                onChange={(e) => {
                  setSearchQuery(e.target.value);
                  setHybridHits(null);
                }}
                placeholder="Search ID, theorem, or term..."
                className="codex-input min-w-0 flex-1"
              />
              <button type="submit" disabled={searchingHybrid} className="codex-btn-ghost flex items-center gap-1 px-2.5 text-xs">
                <Search className="h-3.5 w-3.5" />
                {searchingHybrid ? "..." : "Find"}
              </button>
            </div>
          </div>

          <div>
            <label htmlFor="filter-bucket" className="mb-1 block text-[11px] font-semibold uppercase" style={{ color: "var(--muted)" }}>
              Bucket
            </label>
            <select
              id="filter-bucket"
              data-testid="filter-bucket"
              aria-label="Bucket filter"
              value={bucketFilter}
              onChange={(e) => setBucketFilter(e.target.value as DagBucketV2 | "ALL")}
              className="codex-input w-full"
            >
              <option value="ALL">All Buckets</option>
              <option value="DERIVED">DERIVED</option>
              <option value="OWED">OWED</option>
              <option value="IMAGINED">IMAGINED</option>
            </select>
          </div>

          <div>
            <label htmlFor="filter-subject" className="mb-1 block text-[11px] font-semibold uppercase" style={{ color: "var(--muted)" }}>
              Subject System
            </label>
            <select
              id="filter-subject"
              data-testid="filter-subject"
              aria-label="Subject taxonomy filter"
              value={subjectFilter}
              onChange={(e) => setSubjectFilter(e.target.value)}
              className="codex-input w-full"
            >
              <option value="ALL">All Subjects (7+ systems)</option>
              {subjectSystems.map((sys) => (
                <option key={sys.system} value={sys.system}>
                  {sys.system} — {sys.domain}
                </option>
              ))}
            </select>
          </div>

          <div>
            <label htmlFor="filter-gate" className="mb-1 block text-[11px] font-semibold uppercase" style={{ color: "var(--muted)" }}>
              Gate Status
            </label>
            <select
              id="filter-gate"
              aria-label="Gate status filter"
              value={gateFilter}
              onChange={(e) => setGateFilter(e.target.value)}
              className="codex-input w-full"
            >
              <option value="ALL">All Gate States</option>
              <option value="APPROVED">APPROVED</option>
              <option value="OWED">OWED</option>
              <option value="LEGACY_UNATTESTED">LEGACY_UNATTESTED</option>
              <option value="BLOCKED">BLOCKED</option>
              <option value="QUARANTINED_UNVERIFIED">QUARANTINED_UNVERIFIED</option>
              <option value="NEEDS_RE_REVIEW">NEEDS_RE_REVIEW</option>
            </select>
          </div>

          <div>
            <label htmlFor="filter-layer" className="mb-1 block text-[11px] font-semibold uppercase" style={{ color: "var(--muted)" }}>
              Spine Rung & Terms
            </label>
            <div className="flex gap-1.5">
              <select
                id="filter-layer"
                aria-label="Spine rung filter"
                value={layerFilter}
                onChange={(e) => setLayerFilter(e.target.value)}
                className="codex-input w-20"
              >
                <option value="ALL">R1–R7</option>
                {SPINE_RUNGS.map((r) => (
                  <option key={r} value={r.toLowerCase()}>
                    {r}
                  </option>
                ))}
              </select>
              <input
                type="text"
                value={holdsOnFilter}
                onChange={(e) => setHoldsOnFilter(e.target.value)}
                placeholder="holds_on..."
                aria-label="holds_on term filter"
                className="codex-input min-w-0 flex-1"
              />
            </div>
          </div>
        </form>

        <div className="mt-2.5 flex flex-wrap items-center justify-between gap-2 text-xs" style={{ color: "var(--muted)" }}>
          <span className="flex items-center gap-1.5 font-mono-code">
            <SlidersHorizontal className="h-3.5 w-3.5" />
            Showing {filteredNodes.length} loaded nodes · {filteredEdges.length} edges
          </span>
          {largeGraphMode && (
            <span
              data-testid="dag-cluster-focus"
              className="rounded px-2 py-0.5 font-mono-code text-[11px]"
              style={{ backgroundColor: "var(--accent-soft)", color: "var(--accent)" }}
            >
              Large Graph Cluster Focus active ({totalGraphNodes} total nodes; DOM labels capped ≤ 200)
            </span>
          )}
        </div>
      </div>

      {overviewError && (
        <div
          className="rounded-lg border p-4 text-xs"
          style={{
            borderColor: "var(--status-open)",
            backgroundColor: "var(--status-open-bg)",
            color: "var(--status-open)",
          }}
        >
          Unable to load `/api/v2/graph/overview`: {overviewError}
        </div>
      )}

      {/* Main Workspace: Explorer Viewport (left 7/12) + Node Detail Panel (right 5/12) */}
      <div className="grid grid-cols-1 gap-5 xl:grid-cols-12">
        <div className="space-y-4 xl:col-span-7">
          {loadingOverview ? (
            <div className="codex-card flex h-[420px] items-center justify-center text-sm" style={{ color: "var(--muted)" }}>
              Loading DAG v2 topology...
            </div>
          ) : viewMode === "3D" && !webglUnavailable ? (
            <DagSphere3D
              nodes={filteredNodes}
              edges={filteredEdges}
              activeNodeId={activeNode?.id ?? null}
              highlightedEdgeId={activeEdgeId}
              reducedMotion={reducedMotion}
              autoRotate={effectiveAutoRotate}
              onSelectNode={handleSelectNode}
              onWebglUnavailable={() => {
                setWebglUnavailable(true);
                setViewMode("2D");
              }}
            />
          ) : (
            <DagLayered2D
              nodes={filteredNodes}
              edges={filteredEdges}
              totalNodeCount={totalGraphNodes}
              activeNodeId={activeNode?.id ?? null}
              selectedEdgeId={activeEdgeId}
              reducedMotion={reducedMotion}
              onSelectNode={handleSelectNode}
              onSelectEdge={handleSelectEdge}
            />
          )}

          {/* Synchronized Accessible Node & Edge Subgraph Strip (always interactive in 3D & 2D) */}
          <div className="codex-card space-y-3 p-4">
            <div className="flex flex-wrap items-center justify-between gap-2">
              <h2 className="text-xs font-semibold uppercase tracking-wider" style={{ color: "var(--muted)" }}>
                Active Neighborhood & Edge Evidence Selector
              </h2>
              <span data-testid="rung-summary" className="font-mono-code text-[11px]" style={{ color: "var(--muted)" }}>
                {quickStripNodes.length} indexed nodes · {quickStripEdges.length} visible transitions
              </span>
            </div>

            <div className="flex flex-wrap gap-1.5">
              {quickStripNodes.map((node) => {
                const isActive = node.id === activeNode?.id;
                return (
                  <button
                    key={node.id}
                    type="button"
                    data-node-id={node.id}
                    data-testid={viewMode === "3D" ? "dag-node-label" : undefined}
                    onClick={() => handleSelectNode(node.id)}
                    className="rounded-md border px-2 py-1 font-mono-code text-xs transition-colors"
                    style={{
                      borderColor: isActive ? "var(--accent)" : "var(--border)",
                      backgroundColor: isActive ? "var(--accent-soft)" : "var(--panel-subtle)",
                      color: isActive ? "var(--accent)" : "var(--ink)",
                    }}
                  >
                    {node.id} · {extractRungTier(node.layer)}
                  </button>
                );
              })}
            </div>

            {quickStripEdges.length > 0 && (
              <div className="space-y-2 border-t pt-2.5" style={{ borderColor: "var(--border)" }}>
                <div className="text-[11px] font-semibold uppercase tracking-wider" style={{ color: "var(--muted)" }}>
                  Edge Transitions (Click to open Edge-Terms-Evidence Drawer)
                </div>
                <div className="flex flex-wrap gap-1.5">
                  {quickStripEdges.map((edge) => (
                    <button
                      key={edge.edge_id}
                      type="button"
                      data-edge-id={edge.edge_id}
                      onClick={() => handleSelectEdge(edge.edge_id)}
                      className="rounded border px-2 py-0.5 font-mono-code text-[11px] hover:underline"
                      style={{
                        borderColor: "var(--border)",
                        backgroundColor: "var(--panel-subtle)",
                        color:
                          edge.kind === "motivates_bridge" ? "var(--status-owed)" : "var(--accent)",
                      }}
                    >
                      {edge.edge_id}
                    </button>
                  ))}
                </div>
                <svg
                  viewBox="0 0 640 52"
                  role="img"
                  aria-label="Edge kind legend and clickable transitions"
                  className="h-12 w-full rounded border"
                  style={{ borderColor: "var(--border)", backgroundColor: "var(--panel-subtle)" }}
                >
                  {quickStripEdges.map((edge, idx) => {
                    const isBridge = edge.kind === "motivates_bridge" || !edge.is_deductive;
                    const x1 = 14 + idx * 44;
                    const x2 = x1 + 34;
                    const d = `M ${x1} 26 Q ${(x1 + x2) / 2} 10 ${x2} 26`;
                    return (
                      <g
                        key={edge.edge_id}
                        onClick={() => handleSelectEdge(edge.edge_id)}
                        className="cursor-pointer"
                      >
                        <path
                          d={d}
                          fill="none"
                          stroke="transparent"
                          strokeWidth={18}
                        />
                        <path
                          d={d}
                          fill="none"
                          data-edge-kind={edge.kind}
                          stroke={isBridge ? "var(--status-owed)" : "var(--accent)"}
                          strokeWidth={2.5}
                          strokeDasharray={isBridge ? "6 4" : undefined}
                          className={isBridge ? "algebrica-bridge-edge" : "algebrica-deductive-edge"}
                        />
                        <title>{`${edge.edge_id} (${edge.kind})`}</title>
                      </g>
                    );
                  })}
                </svg>
              </div>
            )}
          </div>
        </div>

        {/* Detail Panel (<aside data-testid="node-detail-panel">) */}
        <aside
          data-testid="node-detail-panel"
          aria-label="Selected DAG node details"
          className="codex-card space-y-4 p-5 xl:col-span-5"
        >
          {loadingDetail && !activeNode && (
            <p className="text-xs" style={{ color: "var(--muted)" }}>
              Loading node details...
            </p>
          )}

          {detailError && (
            <div
              className="rounded-lg border p-3 text-xs"
              style={{
                borderColor: "var(--status-open)",
                backgroundColor: "var(--status-open-bg)",
                color: "var(--status-open)",
              }}
            >
              {detailError}
            </div>
          )}

          {activeNode ? (
            <>
              <div>
                <div className="flex flex-wrap items-center gap-2">
                  <span className="font-mono-code text-sm font-bold" style={{ color: "var(--accent)" }}>
                    {activeNode.id}
                  </span>
                  <span className="font-mono-code text-xs" style={{ color: "var(--muted)" }}>
                    {activeNode.code}
                  </span>
                  <span
                    className="rounded px-2 py-0.5 font-mono-code text-xs"
                    style={{ backgroundColor: "var(--panel-subtle)", color: "var(--ink)" }}
                  >
                    {activeNode.bucket}
                  </span>
                  <span
                    className="rounded px-2 py-0.5 font-mono-code text-xs font-semibold"
                    style={{
                      backgroundColor:
                        activeNode.gate_status === "APPROVED"
                          ? "var(--status-derived-bg)"
                          : "var(--status-owed-bg)",
                      color:
                        activeNode.gate_status === "APPROVED"
                          ? "var(--status-derived)"
                          : "var(--status-owed)",
                    }}
                  >
                    {activeNode.gate_status}
                  </span>
                </div>
                <h2 className="font-display mt-1.5 text-2xl font-semibold">{activeNode.title}</h2>
              </div>

              <div
                className="rounded-lg border p-3 text-sm leading-relaxed"
                style={{ borderColor: "var(--border)", backgroundColor: "var(--panel-subtle)" }}
              >
                <MathText text={activeNode.statement} fallbackFormula={`\\text{${activeNode.id}}`} />
              </div>

              {/* Terms & Subjects */}
              <div className="grid grid-cols-1 gap-3 sm:grid-cols-2 text-xs">
                <div>
                  <span className="text-[11px] font-semibold uppercase tracking-wider" style={{ color: "var(--muted)" }}>
                    holds_on (Terms)
                  </span>
                  <div className="mt-1 flex flex-wrap gap-1">
                    {activeNode.holds_on.length === 0 ? (
                      <span style={{ color: "var(--muted)" }}>None</span>
                    ) : (
                      activeNode.holds_on.map((t) => (
                        <span
                          key={t}
                          className="rounded border px-1.5 py-0.5 font-mono-code text-[11px]"
                          style={{ borderColor: "var(--border)", backgroundColor: "var(--panel-subtle)" }}
                        >
                          {t}
                        </span>
                      ))
                    )}
                  </div>
                </div>
                <div>
                  <span className="text-[11px] font-semibold uppercase tracking-wider" style={{ color: "var(--muted)" }}>
                    Subjects
                  </span>
                  <div className="mt-1 flex flex-wrap gap-1">
                    {activeNode.subjects.map((s, idx) => (
                      <span
                        key={`${s.system}-${s.code}-${idx}`}
                        className="rounded px-1.5 py-0.5 font-mono-code text-[11px]"
                        style={{ backgroundColor: "var(--accent-soft)", color: "var(--accent)" }}
                      >
                        {s.system}:{s.code}
                      </span>
                    ))}
                  </div>
                </div>
              </div>

              <PrerequisiteChainPanel
                activeNodeId={activeNode.id}
                chain={chainDetail}
                includeNonDeductive={includeNonDeductive}
                onToggleNonDeductive={setIncludeNonDeductive}
                onSelectNode={handleSelectNode}
                onAskAi={() => {
                  setActiveClaimId(activeNode.id);
                  setChatOpen(true);
                }}
              />

              <EditableSvgViewer
                node={activeNode}
                edges={activeEdges}
                onSelectEdge={handleSelectEdge}
              />

              {/* Connected Edges opening EdgeTermsDrawer */}
              <div className="space-y-1.5">
                <h3 className="text-xs font-semibold uppercase tracking-wider" style={{ color: "var(--muted)" }}>
                  Doubly-Linked Edge Transitions ({activeEdges.length})
                </h3>
                {activeEdges.length === 0 ? (
                  <p className="text-xs" style={{ color: "var(--muted)" }}>
                    No edges linked to {activeNode.id}.
                  </p>
                ) : (
                  <div className="flex flex-wrap gap-1.5">
                    {activeEdges.map((edge) => (
                      <button
                        key={edge.edge_id}
                        type="button"
                        data-edge-id={edge.edge_id}
                        onClick={() => handleSelectEdge(edge.edge_id)}
                        className="rounded border px-2 py-1 font-mono-code text-[11px] hover:underline"
                        style={{
                          borderColor: "var(--border)",
                          backgroundColor: "var(--panel-subtle)",
                          color: "var(--accent)",
                        }}
                      >
                        {edge.from_id} → {edge.to_id} ({edge.kind})
                      </button>
                    ))}
                  </div>
                )}
              </div>

              <LocatorHealthPanel locators={activeNode.artifacts} />

              <ContextPacketViewer defaultQuestion={activeNode.id} />
            </>
          ) : (
            <div className="space-y-2 text-xs" style={{ color: "var(--muted)" }}>
              <MathText text="Select a DAG node to inspect $D_1 \leftrightarrow \text{Terms} \leftrightarrow D_2$." />
            </div>
          )}
        </aside>
      </div>

      <EdgeTermsDrawer
        edgeId={activeEdgeId}
        onClose={handleCloseEdgeDrawer}
        onNavigateNode={(id) => {
          handleCloseEdgeDrawer();
          handleSelectNode(id);
        }}
      />
    </div>
  );
}
