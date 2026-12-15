import type {
  ArtifactLocator,
  DagBucketV2,
  DagNodeV2,
  EdgeTransitionV2,
  GateCheck,
  GateReceipt,
  HybridSearchHitV2,
  LocatorHealthStatus,
  NodeGateStatusV2,
  SubjectRef,
  SubjectSystemInfo,
} from "./v2Models";

export const CLUSTER_FOCUS_NODE_THRESHOLD = 500;
export const CLUSTER_FOCUS_LABEL_CAP = 120;

export const CANONICAL_SUBJECT_SYSTEMS: readonly SubjectSystemInfo[] = [
  { system: "MSC2020", domain: "Mathematics", label: "Mathematics Subject Classification 2020" },
  { system: "PhySH", domain: "Physics", label: "Physics Subject Headings" },
  { system: "PhilPapers", domain: "Philosophy", label: "PhilPapers Taxonomy" },
  { system: "IEEE", domain: "Engineering", label: "IEEE Thesaurus" },
  { system: "MeSH", domain: "Medicine", label: "Medical Subject Headings" },
  { system: "ATLA", domain: "Theology", label: "ATLA Religion / Theology" },
  { system: "ACM_CCS", domain: "Computer Science", label: "ACM Computing Classification System" },
];

export const SPINE_RUNGS = ["R1", "R2", "R3", "R4", "R5", "R6", "R7"] as const;

export function isLargeGraphClusterMode(nodeCount: number): boolean {
  return nodeCount > CLUSTER_FOCUS_NODE_THRESHOLD;
}

export function extractRungTier(layer: string): string {
  const match = /^([1-7])_/.exec(layer.trim());
  if (match) return `R${match[1]}`;
  const rungMatch = /\bR([1-7])\b/i.exec(layer);
  if (rungMatch) return `R${rungMatch[1]}`;
  return "R1";
}

export function classifyLocatorHealth(loc: ArtifactLocator): LocatorHealthStatus {
  if (loc.health_status) return loc.health_status;
  switch (loc.kind) {
    case "external_uri":
      return loc.cached_cas_sha256 ? "PRESENT" : "UNVERIFIED_EXTERNAL";
    case "local_disk":
      return loc.path ? "PRESENT" : "MISSING";
    case "git_blob":
      return loc.path && loc.commit_sha ? "PRESENT" : "MISSING";
    case "lean_decl":
      return loc.file && loc.theorems.length > 0 ? "PRESENT" : "MISSING";
    case "rust_check":
      return loc.crate && loc.target ? "PRESENT" : "MISSING";
    case "vector_store":
      return loc.store_id && loc.file_id ? "PRESENT" : "MISSING";
    case "postgres_pgvector":
      return loc.table && loc.primary_key ? "PRESENT" : "MISSING";
    case "graph_db":
      return loc.node_uri ? "PRESENT" : "MISSING";
    case "object_storage":
      return loc.storage_key && loc.content_sha256 ? "PRESENT" : "MISSING";
  }
}

export function isReadOnlyQueryParam(search: string): boolean {
  const params = new URLSearchParams(search);
  for (const [key, value] of params.entries()) {
    if (key.toLowerCase() === "mode" && value.toLowerCase() === "readonly") {
      return true;
    }
  }
  return false;
}

const PUBLIC_READONLY_EXACT_ROUTES = new Set<string>([
  "/",
  "/gaps",
  "/explore",
  "/claims",
  "/search",
  "/files",
  "/source",
  "/read",
  "/wall",
  "/atlas",
  "/tfqm",
  "/changelog",
  "/provenance",
]);

function normalizePathname(pathname: string): string {
  const trimmed = pathname.trim();
  if (!trimmed || trimmed === "/") return "/";
  return trimmed.endsWith("/") ? trimmed.slice(0, -1) : trimmed;
}

export function isPublicReadOnlyRoute(pathname: string, search: string): boolean {
  const normalized = normalizePathname(pathname);
  if (normalized === "/generative_ui") {
    return true;
  }
  if (!isReadOnlyQueryParam(search)) {
    return false;
  }
  if (PUBLIC_READONLY_EXACT_ROUTES.has(normalized)) {
    return true;
  }
  return normalized.startsWith("/claims/") || normalized.startsWith("/read/");
}

export function buildAiLauncherPrompt(node: {
  readonly id: string;
  readonly title: string;
  readonly bucket: string;
  readonly gate_status: string;
  readonly holds_on: readonly string[];
}): string {
  const termsText =
    node.holds_on.length > 0 ? node.holds_on.join(", ") : "none recorded";
  return `Inspect ${node.id} (${node.title}): bucket ${node.bucket}, gate status ${node.gate_status}, holds_on terms [${termsText}]. Summarize its prerequisite chain and recorded evidence.`;
}

export interface NodeFilterCriteriaV2 {
  readonly bucket?: DagBucketV2 | "ALL";
  readonly subject?: string;
  readonly gateStatus?: string;
  readonly layer?: string;
  readonly holdsOnTerm?: string;
  readonly query?: string;
}

export function filterNodesV2(
  nodes: readonly DagNodeV2[],
  criteria: NodeFilterCriteriaV2
): readonly DagNodeV2[] {
  const q = (criteria.query ?? "").trim().toLowerCase();
  const term = (criteria.holdsOnTerm ?? "").trim().toLowerCase();
  const subj = (criteria.subject ?? "").trim().toLowerCase();
  const layer = (criteria.layer ?? "").trim().toLowerCase();
  const gate = (criteria.gateStatus ?? "").trim().toUpperCase();

  return nodes.filter((node) => {
    if (criteria.bucket && criteria.bucket !== "ALL" && node.bucket !== criteria.bucket) {
      return false;
    }
    if (gate && gate !== "ALL" && node.gate_status.toUpperCase() !== gate) {
      return false;
    }
    if (
      layer &&
      layer !== "all" &&
      extractRungTier(node.layer).toLowerCase() !== layer &&
      node.layer.toLowerCase() !== layer
    ) {
      return false;
    }
    if (subj && subj !== "all") {
      const matchesSubject = node.subjects.some(
        (s) =>
          s.system.toLowerCase() === subj ||
          s.code.toLowerCase() === subj ||
          `${s.system}:${s.code}`.toLowerCase() === subj ||
          (s.label ?? "").toLowerCase().includes(subj)
      );
      if (!matchesSubject) return false;
    }
    if (term && !node.holds_on.some((t) => t.toLowerCase().includes(term))) {
      return false;
    }
    if (q) {
      const hay = `${node.id} ${node.code} ${node.title} ${node.statement} ${node.holds_on.join(" ")}`.toLowerCase();
      if (!hay.includes(q)) return false;
    }
    return true;
  });
}

export function mergeSubjectSystems(
  fromOverview: readonly SubjectSystemInfo[]
): readonly SubjectSystemInfo[] {
  const byKey = new Map<string, SubjectSystemInfo>();
  for (const s of CANONICAL_SUBJECT_SYSTEMS) {
    byKey.set(s.system, s);
  }
  for (const s of fromOverview) {
    byKey.set(s.system, s);
  }
  return Array.from(byKey.values());
}

export function selectClusterRepresentativeNodes(
  nodes: readonly DagNodeV2[],
  edges: readonly EdgeTransitionV2[],
  activeNodeId?: string,
  cap = CLUSTER_FOCUS_LABEL_CAP
): readonly DagNodeV2[] {
  if (nodes.length <= cap) return nodes;
  const degree = new Map<string, number>();
  for (const e of edges) {
    degree.set(e.from_id, (degree.get(e.from_id) ?? 0) + 1);
    degree.set(e.to_id, (degree.get(e.to_id) ?? 0) + 1);
  }
  const byRung = new Map<string, DagNodeV2[]>();
  for (const n of nodes) {
    const r = extractRungTier(n.layer);
    const list = byRung.get(r) ?? [];
    list.push(n);
    byRung.set(r, list);
  }
  const selected = new Map<string, DagNodeV2>();
  if (activeNodeId) {
    const active = nodes.find((n) => n.id === activeNodeId);
    if (active) selected.set(active.id, active);
    for (const e of edges) {
      if (selected.size >= cap) break;
      if (e.from_id === activeNodeId) {
        const nb = nodes.find((n) => n.id === e.to_id);
        if (nb) selected.set(nb.id, nb);
      } else if (e.to_id === activeNodeId) {
        const nb = nodes.find((n) => n.id === e.from_id);
        if (nb) selected.set(nb.id, nb);
      }
    }
  }
  const perRung = Math.max(2, Math.floor(cap / Math.max(1, byRung.size)));
  for (const [, list] of byRung) {
    const sorted = [...list].sort(
      (a, b) => (degree.get(b.id) ?? 0) - (degree.get(a.id) ?? 0) || a.id.localeCompare(b.id)
    );
    for (const n of sorted.slice(0, perRung)) {
      if (selected.size >= cap) break;
      selected.set(n.id, n);
    }
  }
  if (selected.size < cap) {
    for (const n of nodes) {
      if (selected.size >= cap) break;
      selected.set(n.id, n);
    }
  }
  return Array.from(selected.values());
}

function parseSubjectString(raw: string): SubjectRef {
  const idx = raw.indexOf(":");
  if (idx > 0) {
    return {
      system: raw.slice(0, idx).trim(),
      code: raw.slice(idx + 1).trim(),
    };
  }
  return { system: raw.trim(), code: raw.trim() };
}

function normalizeBucket(raw: string): DagBucketV2 {
  const upper = raw.toUpperCase();
  if (upper === "DERIVED" || upper === "OWED" || upper === "IMAGINED") {
    return upper;
  }
  return "OWED";
}

function normalizeGateStatus(raw: string): NodeGateStatusV2 {
  const upper = raw.toUpperCase();
  if (
    upper === "APPROVED" ||
    upper === "LEGACY_UNATTESTED" ||
    upper === "OWED" ||
    upper === "BLOCKED" ||
    upper === "QUARANTINED_UNVERIFIED" ||
    upper === "NEEDS_RE_REVIEW"
  ) {
    return upper;
  }
  return "OWED";
}

export function materializeNodeFromHybridHit(hit: HybridSearchHitV2): DagNodeV2 {
  const nodeId = hit.id || hit.claim_id;
  const subjects: readonly SubjectRef[] =
    hit.subject_refs && hit.subject_refs.length > 0
      ? hit.subject_refs
      : (hit.subjects ?? []).map(parseSubjectString);

  return {
    schema_version: "2.0.0",
    id: nodeId,
    code: hit.code || nodeId,
    title: hit.title || nodeId,
    statement: "",
    statement_sha256: "",
    bucket: normalizeBucket(hit.bucket || "OWED"),
    status_detail: hit.status_detail || "",
    layer: "1_CORE",
    holds_on: hit.holds_on ?? [],
    defines_terms: [],
    subjects,
    outgoing_edge_ids: [],
    incoming_edge_ids: [],
    artifacts: [],
    revision: 1,
    gate_status: normalizeGateStatus(hit.gate_status || "OWED"),
  };
}

export function resolveFilteredNodesV2(params: {
  readonly allNodes: readonly DagNodeV2[];
  readonly criteria: NodeFilterCriteriaV2;
  readonly hybridHits: readonly HybridSearchHitV2[] | null;
}): readonly DagNodeV2[] {
  const { allNodes, criteria, hybridHits } = params;
  if (!hybridHits || hybridHits.length === 0) {
    return filterNodesV2(allNodes, criteria);
  }

  const byId = new Map<string, DagNodeV2>();
  for (const node of allNodes) {
    byId.set(node.id, node);
  }

  const candidateNodes: DagNodeV2[] = [];
  const seen = new Set<string>();
  for (const hit of hybridHits) {
    const hitId = hit.id || hit.claim_id;
    if (!hitId || seen.has(hitId)) continue;
    seen.add(hitId);
    candidateNodes.push(byId.get(hitId) ?? materializeNodeFromHybridHit(hit));
  }

  // Apply structural filters without literal substring `query` matching so semantic hits stay visible.
  return filterNodesV2(candidateNodes, {
    bucket: criteria.bucket,
    subject: criteria.subject,
    gateStatus: criteria.gateStatus,
    layer: criteria.layer,
    holdsOnTerm: criteria.holdsOnTerm,
  });
}

export function extractGateReceiptFromErrorDetails(
  details?: Readonly<Record<string, unknown>>
): GateReceipt | null {
  if (!details || typeof details !== "object") return null;
  const raw = details.gate_receipt;
  if (!raw || typeof raw !== "object") return null;
  const rec = raw as Record<string, unknown>;
  const status = typeof rec.status === "string" ? rec.status : "";
  if (status !== "PASS" && status !== "BLOCKED" && status !== "QUARANTINED") {
    return null;
  }
  const rawChecks = Array.isArray(rec.checks) ? rec.checks : [];
  const checks: GateCheck[] = rawChecks
    .filter((c): c is Record<string, unknown> => Boolean(c) && typeof c === "object")
    .map((c) => {
      const st = typeof c.status === "string" ? c.status : "FAIL";
      const normalizedStatus: GateCheck["status"] =
        st === "PASS" || st === "FAIL" || st === "WARN" || st === "SKIP" ? st : "FAIL";
      return {
        name: typeof c.name === "string" ? c.name : "UNKNOWN_CHECK",
        status: normalizedStatus,
        ...(typeof c.detail === "string" && c.detail ? { detail: c.detail } : {}),
      };
    });

  return {
    schema_version:
      typeof rec.schema_version === "string"
        ? rec.schema_version
        : "omega_codex.dag_v2_gate_receipt/1",
    target_id: typeof rec.target_id === "string" ? rec.target_id : "",
    target_kind:
      rec.target_kind === "node" ||
      rec.target_kind === "edge" ||
      rec.target_kind === "subgraph" ||
      rec.target_kind === "proposal"
        ? rec.target_kind
        : "proposal",
    status,
    checks,
    receipt_sha256: typeof rec.receipt_sha256 === "string" ? rec.receipt_sha256 : "",
    evaluated_at_utc: typeof rec.evaluated_at_utc === "string" ? rec.evaluated_at_utc : "",
  };
}

const SHA256_K = new Uint32Array([
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
]);

export function sha256HexPure(text: string): string {
  const bytes = new TextEncoder().encode(text);
  const bitLen = bytes.length * 8;
  const paddedLen = Math.ceil((bytes.length + 9) / 64) * 64;
  const padded = new Uint8Array(paddedLen);
  padded.set(bytes);
  padded[bytes.length] = 0x80;
  const view = new DataView(padded.buffer);
  view.setUint32(paddedLen - 8, Math.floor(bitLen / 0x100000000), false);
  view.setUint32(paddedLen - 4, bitLen >>> 0, false);

  const h = new Uint32Array([
    0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
    0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
  ]);
  const w = new Uint32Array(64);
  const rotr = (v: number, n: number) => (v >>> n) | (v << (32 - n));

  for (let offset = 0; offset < paddedLen; offset += 64) {
    for (let i = 0; i < 16; i++) {
      w[i] = view.getUint32(offset + i * 4, false);
    }
    for (let i = 16; i < 64; i++) {
      const s0 = rotr(w[i - 15], 7) ^ rotr(w[i - 15], 18) ^ (w[i - 15] >>> 3);
      const s1 = rotr(w[i - 2], 17) ^ rotr(w[i - 2], 19) ^ (w[i - 2] >>> 10);
      w[i] = (w[i - 16] + s0 + w[i - 7] + s1) >>> 0;
    }

    let [a, b, c, d, e, f, g, hh] = h;
    for (let i = 0; i < 64; i++) {
      const S1 = rotr(e, 6) ^ rotr(e, 11) ^ rotr(e, 25);
      const ch = (e & f) ^ (~e & g);
      const temp1 = (hh + S1 + ch + SHA256_K[i] + w[i]) >>> 0;
      const S0 = rotr(a, 2) ^ rotr(a, 13) ^ rotr(a, 22);
      const maj = (a & b) ^ (a & c) ^ (b & c);
      const temp2 = (S0 + maj) >>> 0;

      hh = g;
      g = f;
      f = e;
      e = (d + temp1) >>> 0;
      d = c;
      c = b;
      b = a;
      a = (temp1 + temp2) >>> 0;
    }

    h[0] = (h[0] + a) >>> 0;
    h[1] = (h[1] + b) >>> 0;
    h[2] = (h[2] + c) >>> 0;
    h[3] = (h[3] + d) >>> 0;
    h[4] = (h[4] + e) >>> 0;
    h[5] = (h[5] + f) >>> 0;
    h[6] = (h[6] + g) >>> 0;
    h[7] = (h[7] + hh) >>> 0;
  }

  return Array.from(h)
    .map((word) => word.toString(16).padStart(8, "0"))
    .join("");
}
