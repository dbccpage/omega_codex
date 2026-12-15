import { describe, expect, it } from "vitest";
import type { ArtifactLocator, DagNodeV2, EdgeTransitionV2 } from "../v2Models";
import {
  buildAiLauncherPrompt,
  CANONICAL_SUBJECT_SYSTEMS,
  classifyLocatorHealth,
  extractGateReceiptFromErrorDetails,
  extractRungTier,
  filterNodesV2,
  isLargeGraphClusterMode,
  isPublicReadOnlyRoute,
  isReadOnlyQueryParam,
  materializeNodeFromHybridHit,
  mergeSubjectSystems,
  resolveFilteredNodesV2,
  selectClusterRepresentativeNodes,
  sha256HexPure,
} from "../v2Policies";

function makeNode(overrides: Partial<DagNodeV2> = {}): DagNodeV2 {
  return {
    schema_version: "2.0.0",
    id: "DER-52",
    code: "D4.52",
    title: "Retention State Bit Separation",
    statement: "Under S0_lean_core_host, retention bits separate records.",
    statement_sha256: "abc",
    bucket: "DERIVED",
    status_detail: "LEAN4_AND_RUST_VERIFIED",
    layer: "4_LOCAL_GLOBAL_AND_L1_GEOMETRY",
    holds_on: ["S0_lean_core_host", "S4_retention_state_bit"],
    defines_terms: [],
    subjects: [{ system: "MSC2020", code: "68Q45", label: "Formal languages" }],
    outgoing_edge_ids: [],
    incoming_edge_ids: [],
    artifacts: [],
    revision: 1,
    gate_status: "APPROVED",
    ...overrides,
  };
}

describe("DAG v2 domain policies", () => {
  it("activates cluster focus mode strictly above 500 nodes", () => {
    expect(isLargeGraphClusterMode(500)).toBe(false);
    expect(isLargeGraphClusterMode(501)).toBe(true);
    expect(isLargeGraphClusterMode(4796)).toBe(true);
  });

  it("extracts Spine Rungs R1..R7 from layer strings", () => {
    expect(extractRungTier("1_CORE")).toBe("R1");
    expect(extractRungTier("4_LOCAL_GLOBAL_AND_L1_GEOMETRY")).toBe("R4");
    expect(extractRungTier("7_COSMOS")).toBe("R7");
    expect(extractRungTier("UNPLACED")).toBe("R1");
  });

  it("classifies all 9 federated ArtifactLocator kinds and explicit health statuses", () => {
    const locators: ArtifactLocator[] = [
      { kind: "local_disk", role: "doc", path: "dag/v2/note.md" },
      { kind: "git_blob", role: "src", repo: "omega_codex", commit_sha: "abcdef12", path: "a.rs" },
      { kind: "lean_decl", role: "lean", module: "Omega", file: "Omega.lean", theorems: ["t1"] },
      { kind: "rust_check", role: "rust", crate: "checks_g03", target: "dag_v2_gate" },
      { kind: "vector_store", role: "vec", provider: "openai", store_id: "vs_1", file_id: "f_1" },
      { kind: "postgres_pgvector", role: "pg", dsn_alias: "primary", schema: "omega_memory", table: "claims", primary_key: "DER-52" },
      { kind: "graph_db", role: "gdb", engine: "neo4j", node_uri: "dag://DER-52" },
      { kind: "object_storage", role: "blob", provider: "vercel", bucket: "codex", storage_key: "k1", content_sha256: "deadbeef" },
      { kind: "external_uri", role: "paper", scheme: "arxiv", uri: "https://arxiv.org/abs/2501.00001", identifier: "2501.00001" },
    ];

    expect(locators.slice(0, 8).map(classifyLocatorHealth)).toEqual(
      Array(8).fill("PRESENT")
    );
    expect(classifyLocatorHealth(locators[8])).toBe("UNVERIFIED_EXTERNAL");
    expect(
      classifyLocatorHealth({
        kind: "local_disk",
        role: "doc",
        path: "missing.md",
        health_status: "HASH_MISMATCH",
      })
    ).toBe("HASH_MISMATCH");
  });

  it("detects ?mode=readonly case-insensitively across keys and values", () => {
    expect(isReadOnlyQueryParam("?mode=readonly")).toBe(true);
    expect(isReadOnlyQueryParam("?MODE=readonly")).toBe(true);
    expect(isReadOnlyQueryParam("?MoDe=ReadOnly")).toBe(true);
    expect(isReadOnlyQueryParam("?foo=1&mode=ReadOnly")).toBe(true);
    expect(isReadOnlyQueryParam("?mode=readonly&mode=edit")).toBe(true);
    expect(isReadOnlyQueryParam("?mode=edit&MODE=ReadOnly")).toBe(true);
    expect(isReadOnlyQueryParam("?mode=edit")).toBe(false);
    expect(isReadOnlyQueryParam("?MODE=edit")).toBe(false);
    expect(isReadOnlyQueryParam("")).toBe(false);
  });

  it("builds Terms-compliant AI launcher prompt without hype words", () => {
    const prompt = buildAiLauncherPrompt(makeNode());
    expect(prompt).toContain("DER-52");
    expect(prompt).toContain("holds_on terms");
    expect(prompt).not.toMatch(/proves|guarantees|flawless|simply|clearly/i);
  });

  it("filters nodes by bucket, subject, gate_status, layer, and holds_on term", () => {
    const nodes = [
      makeNode({ id: "DER-52", bucket: "DERIVED", gate_status: "APPROVED", layer: "4_GEOM" }),
      makeNode({
        id: "IMG-01",
        bucket: "IMAGINED",
        gate_status: "OWED",
        layer: "7_BRIDGE",
        holds_on: ["S7_bridge"],
        subjects: [{ system: "PhySH", code: "quantum-info" }],
      }),
    ];
    expect(filterNodesV2(nodes, { bucket: "ALL", subject: "ALL", gateStatus: "ALL", layer: "ALL" }).length).toBe(2);
    expect(filterNodesV2(nodes, { bucket: "DERIVED" }).map((n) => n.id)).toEqual(["DER-52"]);
    expect(filterNodesV2(nodes, { subject: "PhySH" }).map((n) => n.id)).toEqual(["IMG-01"]);
    expect(filterNodesV2(nodes, { gateStatus: "OWED" }).map((n) => n.id)).toEqual(["IMG-01"]);
    expect(filterNodesV2(nodes, { layer: "r4" }).map((n) => n.id)).toEqual(["DER-52"]);
    expect(filterNodesV2(nodes, { holdsOnTerm: "S7_bridge" }).map((n) => n.id)).toEqual(["IMG-01"]);
  });

  it("exposes all 7+ canonical subject systems and caps >500-node cluster labels", () => {
    const merged = mergeSubjectSystems([]);
    expect(merged.length).toBeGreaterThanOrEqual(7);
    expect(CANONICAL_SUBJECT_SYSTEMS.map((s) => s.system)).toContain("ATLA");
    expect(CANONICAL_SUBJECT_SYSTEMS.map((s) => s.system)).toContain("MeSH");

    const manyNodes = Array.from({ length: 600 }, (_, i) =>
      makeNode({ id: `N-${i}`, layer: `${(i % 7) + 1}_CLUSTER` })
    );
    const edges: EdgeTransitionV2[] = [];
    const reps = selectClusterRepresentativeNodes(manyNodes, edges, "N-5", 120);
    expect(reps.length).toBeLessThanOrEqual(120);
    expect(reps.some((n) => n.id === "N-5")).toBe(true);
  });

  it("restricts ?mode=readonly bypass to explicit read-only routes and never /studio/*", () => {
    expect(isPublicReadOnlyRoute("/gaps", "?mode=readonly")).toBe(true);
    expect(isPublicReadOnlyRoute("/gaps", "?MODE=readonly")).toBe(true);
    expect(isPublicReadOnlyRoute("/gaps", "?MoDe=ReadOnly")).toBe(true);
    expect(isPublicReadOnlyRoute("/explore", "?mode=readonly")).toBe(true);
    expect(isPublicReadOnlyRoute("/explore", "?MODE=readonly")).toBe(true);
    expect(isPublicReadOnlyRoute("/claims/DER-52", "?mode=readonly")).toBe(true);
    expect(isPublicReadOnlyRoute("/read/R4", "?mode=readonly")).toBe(true);
    expect(isPublicReadOnlyRoute("/", "?mode=readonly")).toBe(true);
    expect(isPublicReadOnlyRoute("/generative_ui", "")).toBe(true);

    expect(isPublicReadOnlyRoute("/gaps", "")).toBe(false);
    expect(isPublicReadOnlyRoute("/studio/paper", "?mode=readonly")).toBe(false);
    expect(isPublicReadOnlyRoute("/studio/paper", "?MODE=readonly")).toBe(false);
    expect(isPublicReadOnlyRoute("/studio/ingest", "?mode=readonly")).toBe(false);
    expect(isPublicReadOnlyRoute("/studio/ingest", "?MODE=readonly")).toBe(false);
    expect(isPublicReadOnlyRoute("/studio/custom", "?mode=readonly")).toBe(false);
  });

  it("preserves semantic hybrid hits without literal substring match and materializes missing >1000-node hits", () => {
    const baseNodes = [makeNode({ id: "DER-52", title: "Retention State Bit" })];
    const semanticHit = {
      id: "SCALE-1003",
      claim_id: "SCALE-1003",
      snapshot_version: "v2",
      code: "S3.1003",
      title: "Scale Node 3 (IEEE)",
      bucket: "DERIVED",
      status_detail: "VERIFIED",
      gate_status: "APPROVED",
      holds_on: ["S0_lean_core_host"],
      subjects: ["IEEE:001"],
      subject_refs: [{ system: "IEEE", code: "001", label: "Engineering" }],
      score: 0.91,
    };

    const resolved = resolveFilteredNodesV2({
      allNodes: baseNodes,
      criteria: { query: "quantum lattice", subject: "ALL", bucket: "ALL" },
      hybridHits: [semanticHit],
    });
    expect(resolved.map((n) => n.id)).toEqual(["SCALE-1003"]);
    expect(resolved[0]?.title).toBe("Scale Node 3 (IEEE)");

    const subjectFilteredOut = resolveFilteredNodesV2({
      allNodes: baseNodes,
      criteria: { query: "quantum lattice", subject: "ATLA", bucket: "ALL" },
      hybridHits: [semanticHit],
    });
    expect(subjectFilteredOut).toEqual([]);

    const offlineFallback = resolveFilteredNodesV2({
      allNodes: baseNodes,
      criteria: { query: "Retention", subject: "ALL", bucket: "ALL" },
      hybridHits: null,
    });
    expect(offlineFallback.map((n) => n.id)).toEqual(["DER-52"]);

    const materialized = materializeNodeFromHybridHit(semanticHit);
    expect(materialized.subjects[0]?.system).toBe("IEEE");
  });

  it("extracts GateReceipt diagnostics from 422 GATE_BLOCKED error details", () => {
    const receipt = extractGateReceiptFromErrorDetails({
      gate_receipt: {
        status: "BLOCKED",
        receipt_sha256: "deadbeef1234",
        checks: [{ name: "EDGE_DOCS_COMPLETE", status: "FAIL", detail: "Pending doc" }],
      },
    });
    expect(receipt?.status).toBe("BLOCKED");
    expect(receipt?.receipt_sha256).toBe("deadbeef1234");
    expect(receipt?.checks[0]).toEqual({
      name: "EDGE_DOCS_COMPLETE",
      status: "FAIL",
      detail: "Pending doc",
    });
    expect(extractGateReceiptFromErrorDetails(undefined)).toBeNull();
    expect(extractGateReceiptFromErrorDetails({ gate_receipt: { status: "UNKNOWN" } })).toBeNull();
  });

  it("computes NIST-compliant SHA-256 digests in pure TypeScript fallback", () => {
    expect(sha256HexPure("")).toBe(
      "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
    );
    expect(sha256HexPure("abc")).toBe(
      "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    );
  });
});
