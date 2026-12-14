// Shapes of omega.pfp.workbench-run.v1 as the web layer reads them (build_spec §3).
// Everything the engine may add is tolerated; everything rendered goes through
// text() in format.ts, so a field of an unexpected type shows as plain text and
// never as markup.

export type Refusal = { code: string; message: string };

// The engine's stage record: a stable id, a plain label, a status
// (done | skipped | not_run | refused) and a one-line detail.
export type Stage = { id: string; label?: string; status: string; detail?: string };

export type Fact = { name: string; value: unknown; span?: unknown; text?: string };

export type Unresolved = { id: string; question?: string; reason?: string; consequence?: string; source?: string; topic?: string };

export type OpRecord = {
  id: string;
  status?: string;
  effect_text?: string;
  purpose?: string;
  prerequisites?: unknown;
  input_type?: unknown;
  output_type?: unknown;
  failure_modes?: unknown;
  checker_id?: string;
  evidence_status?: string;
  source?: string;
  authority_effect?: string;
};

export type Witness = {
  anti_pattern: string;
  name?: string;
  // Exact text or a safe integer (UX-01); never read as a float.
  weight?: number | string;
  matched?: string[];
  clauses?: string[];
  explanation?: string;
  healthy?: string;
};

export type Operation = {
  anti_pattern: string;
  healthy: string;
  name?: string;
  proposal?: string;
  signature?: string;
  at?: string;
  graft?: string;
};

export type Operads = {
  tree?: { arity?: number; kernel_check?: string };
  witnesses?: Witness[];
  operations?: Operation[];
  // Exact text or a safe integer (UX-01). Absent means not reported, never 0.
  l1_residual?: { value: number | string; reading?: string };
  duality?: string;
  scope?: string;
};

// One insertion the engine made into the edited copy (the original is never touched).
export type EditDiff = {
  kind?: string;
  op?: string;
  anchor?: string;
  inserted?: string;
  at_original_byte?: number;
  edited_span?: unknown;
};

export type EditedSeed = { text?: string; sha256: string; bytes?: number; applied_ops?: string[]; rule?: string; diffs?: EditDiff[] };

// What re-running the word checks on the edited copy showed (run.residual.delta).
export type ResidualDelta = {
  before?: number;
  after?: number;
  change?: number;
  cleared?: string[];
  introduced?: string[];
  still_present?: string[];
  reading?: string;
};

export type Residual = { statement?: string; delta?: ResidualDelta | null };

export type Prompts = { system?: string; user?: string; portable?: string };

// Who pays for a live call, as the engine reports it on prepare. `lane` is
// byok | sponsor_free | work_anthropic; `available` and `reason_code` say whether
// this account may use it now and why not. The engine never lists the work
// allowlist: an account outside it sees only the reason code.
export type FundingLane = { lane: string; provider?: string; model?: string | null; available?: boolean; reason_code?: string; reason?: string };
export type FundingLanes = { default?: string; lanes?: FundingLane[]; note?: string };

// What the receipt records after a call: the lane that paid and the provider and
// model that served it. `offline` with no provider until a call was dispatched.
export type FundingRecord = {
  lane?: string;
  provider?: string | null;
  requested_model?: string | null;
  served_by?: string | null;
  reserved_microusd?: number | string | null;
  settled_microusd?: number | string | null;
};

export type Receipt = {
  funding?: FundingRecord;
  schema?: string;
  mode?: string;
  run_id?: string;
  parent_run?: string | null;
  authority_effect?: string;
  proposal?: { origin?: string; requested_model?: string | null; served_by?: string | null };
  checks?: unknown;
  unresolved?: unknown;
  authorization?: { decision?: string; action?: string; reason?: string };
  usage?: { provider_calls?: number; reserved_calls?: number; outcome_unknown_calls?: number };
  terminal?: string | null;
  detail_code?: string | null;
  engine_version?: string;
  catalog_versions?: unknown;
  // Compact trajectory: gate statuses beside the exact purities.
  trajectory?: unknown;
};

// One quantum-information reading. `data` differs per reading id (R1, R2, R4,
// R5a, R5b) and is read defensively by QuantumView.
export type QuantumReading = {
  id?: string;
  title?: string;
  label?: string;
  status?: string;
  reason?: string | null;
  carrier?: string;
  numeric_kind?: string;
  tolerance_note?: string;
  what_this_is_not?: string;
  data?: unknown;
};

export type Quantum = {
  schema?: string;
  scope?: string;
  carrier?: string;
  seed_density?: QuantumReading;
  edit_displacement?: QuantumReading;
  section_separation?: QuantumReading;
  exact_purity?: QuantumReading;
  exact_overlap?: QuantumReading;
  not_computed?: string[];
  not_offered?: string;
};

export type Run = {
  schema_version?: string;
  status?: string;
  refusal?: Refusal;
  run_id: string;
  parent_run?: string | null;
  lineage?: { node_id?: string; parent_id?: string | null; relation?: string };
  seed?: { sha256: string; bytes: number };
  revision?: { status: string; text: string; sha256: string; changes: string[]; limitation: string; evidence: { text: string; start_byte: number; end_byte: number; rationale: string }[] } | null;
  edited_seed?: EditedSeed | null;
  family?: { id: string; reason?: string; facts?: Fact[] };
  operads?: Operads;
  residual?: Residual | null;
  applied_healthy_ops?: string[];
  ops?: OpRecord[];
  unresolved?: Unresolved[];
  prompts?: Prompts;
  binding?: { task_id?: string; attempt_id?: string; input_digest?: string; checker_id?: string };
  contract?: unknown;
  quantum?: Quantum | null;
  // Purity trajectory with its gate vector (omega.pfp.workbench-trajectory.v1), read defensively.
  trajectory?: unknown;
  stages?: Stage[];
  mode_granted?: string;
  mode_reason?: string;
  mode_reason_code?: string;
  funding_lanes?: FundingLanes;
  funding?: FundingRecord;
  terminal?: string | null;
  detail_code?: string | null;
  receipt?: Receipt | null;
  authority_effect?: string;
};

export type Verdict = "Accepted" | "Rejected" | "NotMeasured";

export type CheckRow = {
  check_id: string;
  evaluator_kind?: string;
  verdict: string;
  predicate?: string;
  expected?: unknown;
  observed?: unknown;
  detail?: string;
};

export type CheckResponse = {
  schema_version?: string;
  status?: string;
  refusal?: Refusal;
  run_id?: string;
  origin?: string;
  fixture?: string;
  checks?: CheckRow[];
  all_host_checks_passed?: boolean;
  counts?: { total?: number; accepted?: number; rejected?: number; not_measured?: number };
  typed_answer?: unknown;
  // Fields of the reply the host set aside unread: {path: value}.
  ignored_fields?: Record<string, unknown> | null;
  raw_reply?: string;
  terminal?: string | null;
  detail_code?: string | null;
  summary_text?: string;
  receipt?: Receipt | null;
  stages?: Stage[];
};

export type CallResponse = {
  // CALLED | OUTCOME_UNKNOWN | NOT_CALLED
  status?: string;
  refusal?: Refusal;
  run_id?: string;
  replayed?: boolean;
  outcome?: { status?: string; requested_model?: string | null; served_by?: string | null; http_status?: number | null; raw_reply?: string | null; usage?: unknown };
  stages?: Stage[];
  terminal?: string | null;
  detail_code?: string | null;
  receipt?: Receipt | null;
};

export type PackageResponse = {
  status?: string;
  refusal?: Refusal;
  manifest?: { schema_version?: string; files?: ManifestFile[]; [k: string]: unknown };
  zip_base64?: string;
  stages?: Stage[];
};

export type ManifestFile = { name: string; bytes?: number; sha256?: string };

// One kept run in the browser tab. Nothing here is a server record.
export type HistoryEntry = {
  run_id: string;
  parent_run: string | null;
  seed_text: string;
  run: Run;
  check: CheckResponse | null;
  cancelled: boolean;
  unknown_outcome: boolean;
  saved_at: string;
};

// The file `record_demo` writes (omega_prompt_workbench/src/bin/record_demo.rs),
// read as it is: `prepare` is the run record, `checks` and `receipts` are keyed
// by recorded fixture name.
export type RecordedBundle = {
  schema_version?: string;
  origin?: string;
  banner?: string;
  recorded: { engine_commit: string; recorded_at: string; note?: string };
  // The exact seed the recorded run was made from (the engine reports only its hash).
  seed_text: string;
  default_fixture?: string;
  prepare: Run;
  checks: Record<string, CheckResponse>;
  receipts: Record<string, Receipt>;
  package: { built_from?: string; manifest: { schema_version?: string; files?: ManifestFile[]; [k: string]: unknown }; zip_file?: string; zip_sha256?: string };
};
