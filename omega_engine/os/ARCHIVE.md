# OEOS Reconstruction 001 — Archive of Displaced Knowledge

Everything classified MOVE, FORGET, DEFER, or UNRESOLVED in
`RECONSTRUCTION.md` that carries a contract, algorithm, or historical
decision worth recovering. Line references are to
`omega_engine/os/mergedpython.py` at main
`d3e0726a8d1c272a0f560a0513f7f22af3bb5121` unless marked (md) for
`mergedmarkdown.md`. The merged files themselves are untouched and remain
the primary source; this archive is an index into them, not a copy and
not a demonstrated replacement for them. Do not delete the merged
sources on the strength of this archive or of `OS.lean`; retirement
requires the displaced contracts below to be migrated and verified in
their destination subsystems first. Nothing here is implemented in
`OS.lean` unless stated.

## Ownership rule (the decision everything else follows)

OEOS owns machine effects and their containment — filesystem, CAS,
network, database, provider adapters; process/worker/quota/cancellation/
sandbox/resource profiles; composition roots, entrypoints, deployment;
host capabilities for enumerated machine operations. It does not own
mathematical objects, witnesses, solver semantics, evidence promotion,
evaluator decisions, terminal verdicts, kernel `ActionLicense` values, or
Engine state-transition authority. Host capabilities and `ActionLicense`
are different closed types with no conversion (md, "Ownership rule").
`OEOS` is canonical; `OE-OS` is legacy spelling only (md).
Authoritative baseline named there:
`final_omega_engine_system_architecture_20260812.md` (not in this
directory; UNRESOLVED location from here).

## MOVE — Prompt Civilization / Epistemic Immune System

Destination: Prompt Civilization (Rust `src/omega_engine/prompt_civ/`
exists at main; listing CHECKED, contents not read).

- Durable event log with identity-conflict detection and file locking:
  `PromptCivEventV1`, `DurableEventLogV1`, `EventIdentityConflictError`,
  `EventLogFileLock` (L4773-5105). Multi-process stress control at
  L17326-17623, including forge attempts.
- Mutation/population policy: `PromptMutationEngineV1`,
  `PopulationPolicyV1`, `MetaOperatorProposalV1`, `MetaProposalRegistryV1`
  with typed `MetaProposalRefusal` (L7845-8028) — meta-proposals cannot
  self-admit, same discipline as kernel verification.
- Lineage/taint: `LineageGraphV1` (L8029-8199),
  `ImmunityPropagationEngineV1`, `DAGHopDistanceCalculatorV1`,
  `ArmedRepertoireManagerV1` (antibody cache, invalidation on custody
  transitions, L9256ff), `GlobalCustodyRegistryV1`, `LineageTaintEngineV1`
  (L9193-9325).
- Antibody indexing with refusal codes `RETIRED_OR_PLACEHOLDER_ANTIBODY`
  and `PHARMACY_SELF_ADMITTED` (L2445-2541, inside experience-memory
  projection); antibody arming during adversarial sessions (L881-891).
- Adversarial multi-turn session probe combining grammar mutations with
  live Prompt Civ adapters, incl. carrier-word validation and
  `admission_beside_host` (L491-1232). Largest single MOVE segment.
- Precedent matching / reference-trail evaporation (L10261-10366);
  E2E fixtures (L4263-4341); integration runner + receipt (L9326-9715);
  crash-recovery projection re-exports (L10848-10880, a pure re-export
  shim over `omega_engine_prompt_civilization.infrastructure.persistence`
  — migrate the owner, not the shim).

## MOVE — Solver arena, routing, experience, agentic records

Destination: Moscow / Woland's Retinue (semantic admission and routing
are not machine substrate).

- Solver arena policy models: `CompetitorSpecV1`, `CorpusManifestV1`,
  `TrialReceiptV1`, `ScorecardV1` (Pareto rank, L2043),
  `RoutingPolicyProposalV1`, `AdmittedPolicyV1` — admission requires a
  human approver URN; a proposal cannot self-admit (tests L15646-16150) —
  `BackfillReceiptV1`, `PromptCivBackfillEngineV1` (L1634-2628).
- Redacted experience memory: `ExperienceRecordV1`, `MemoryQueryV1`,
  `MemoryHitV1` (exact-rational score), `MemoryIndexReceiptV1`
  (L5460-6035). Credential-leak rejection on projection is a control
  worth keeping wherever this lands.
- Route plans and skill-use lifecycle chains: `RoutePlanV1`,
  `SkillUseEventV1`, `verify_skill_lifecycle_chain` (monotonic phase
  chain, skipped-phase refusal) (L11774-12220).
- Harness run receipt requiring terminal state (L11203-11420); domain
  placements / hard-domain eligibility predicates (L4221-4262);
  SQLite agentic store for route plans/skill events/experience/arena
  trials with append-only triggers (L12836-13205; tests L22593-23000).
  If this returns, it returns on PostgreSQL, not SQLite.
- PacketSeat adapter: governed LLM interaction via Symbol Game packets,
  retry authorization, provider-call spy (L10687-10847). Woland seat
  machinery, not OS.
- WDP/theory wire builders: exact rational/Gaussian matrix wire,
  Hodge and weighted-Kraus packet payloads, source custody binding
  (L12524-12835, L24673-24770). Destination DDC/WDP. Exact-rational
  string wire, floats refused before encoding — preserve that rule.
- Native exact-math calls for Majorana paper carriers: `call_native`,
  `decode_rational`, typed `NativeMathRefusal` (L10191-10260).
  Destination fm/Moscow carriers.
- Classifier/detector host contract tests (L23001-23220): verdicts carry
  a local replay ceiling; self-certifying candidates refused; findings
  carry a locus and no repair. Semantic evaluation — Moscow.

## DEFER — real OEOS capabilities, later iteration

Contracts preserved here so the next iteration starts from them, not
from memory.

- **Task service orchestration** (L14979-15645, COMPRESSed in part):
  submission idempotency, queue capacity without eviction, optimistic
  version + event-prefix fork prevention, restart recovery (crash-left
  `SUBMITTED` closed without duplicate queueing; interrupted execution
  → `STATUS_UNKNOWN`), operator input bound to its event and surviving
  reopen, outbox intent immutable with one-way delivery, lease held
  through execution *and* verification, lost lease → unknown (tests
  L23463-24157). Kernel keeps the pure transitions; durability,
  idempotency, and recovery are the deferred shell.
- **Hash-chained harness events** (in L13910-14912): canonical JSON
  (sorted keys, `(",", ":")` separators, `allow_nan=False`), digest =
  SHA-256 over `schema || 0x00 || canonical_json`, genesis digest
  `sha256:000…0`, chain verification detecting payload/link/order/state
  mutation. Stated limit, keep it: chaining proves internal consistency
  of events held by a caller; it cannot prove a valid tail was not
  removed without an independently pinned chain tip. Needs the external
  crypto adapter; the kernel does not fake it.
- **Checkout lease** (L2820-3234; tests L21405-22091): single-writer
  lease for an exact Git checkout — verifies top-level, exact GitHub
  origin, task HEAD, ignored state path, empty porcelain before *and*
  after acquiring the exclusive byte-range lock; read-only tasks get
  explicit `READ_ONLY_NONCLAIM` and take no writer range; adapter has
  only allowlisted Git measurements, no cleanup/stash/reset/checkout/
  branch/commit/worktree operation. Reparse/junction ancestor refusal.
- **Loopback daemon + HTTP API** (L1233-1543, L3574-3854, L3400-3573;
  tests L18841-19331, L22092-22431): routes exactly
  `POST /v1/tasks`, `GET /v1/tasks/{id}`, `GET /v1/tasks/{id}/events`
  (SSE), `POST /v1/tasks/{id}/input|cancel|outcome`,
  `GET /v1/capabilities`, `GET /v1/doctor` (md). OS-selected IPv4
  loopback port, fresh 384-bit bearer token per start, exact bearer
  header required before body is read, state file records only token
  digest/port/PID/epoch/schema under current-user-only Windows DACL,
  interactive docs disabled, strict bounded validation that does not
  echo submitted values, duplicate-JSON and oversize refusal.
- **CLI** (L3235-3399): same service as API; input requires and binds a
  complete encrypted reference.
- **Persistence**: SQLite-WAL task/event/outbox atomic transaction
  (L13396-13909), episode budget with crash-conservative precharged
  reservation (L13206-13277 — attempts are consumed even when the host
  is absent; concurrent reservations cannot overspend), report-episode
  custody with precharged attempts + atomic CAS (L13278-13395).
  Production target is PostgreSQL (assignment §11); do not recreate the
  SQLite migration framework (L3855-4220, L12221-12414 — FORGET, but
  note its checksum-mismatch refusal and rollback/reapply controls,
  tests L22593-23000, as requirements for whatever replaces it).
- **Native host seam** (L6036-7729 and adapters L207-303, L8200-8344,
  L10592-10686): persistent daemon worker with bounded turns, respawn
  on crash, per-request timeout, stdout-overflow poisoning, canonical
  request bytes with float refusal, universal cryptographic bindings
  (request id / binary hash / input digest), outcome-root recomputation,
  typed native refusals preserved un-relabelled, envelope size ceilings
  scoped per action, missing binary = typed refusal not exception.
  Adversarial stream controls L16151-17325; contract tests
  L20025-21218. Destination: external adapter to
  `src/omega_engine/symbol_game_runtime/`; the Python seam is not to be
  transliterated.
- **Genesis/native report episodes** (L8200-8344, tests L17673-18288):
  source-bound reports, precharged episode cap, admission refusals not
  converted to boolean false, absent host not filled by Python and the
  attempt still consumed.
- **Intelligence-bytes custody** (L8345-9325 in part, L9716-9843):
  recoverable copy/verify/activate under lease, versioned IC storage
  routes where activation is a custody binding not authority, casefold
  path handling, historical snapshot resolution. One-off migration
  machinery; keep the custody rules, not necessarily the code.
- **Capability catalog** (md): agent/skill YAML frontmatter is the only
  declaration source; deterministic compiler over Git-tracked
  entrypoints; executor bindings recorded `UNBOUND` — registration does
  not imply configuration, reachability, health, or authorization
  (the kernel's facet rule is this sentence, typed). Full-document
  digest vs frontmatter-only licence digest distinction.
- **Host contracts** (md): 19 OEOS v1 host contracts extending
  `urn:omega:constitution:base_host_contract:v1.0.0`, status `proposed`,
  `runtime_enforcement: false`; registry binds exact source/base/
  dependency/validator bytes; compiling it grants no authority. Three
  contracts bridge governed execution, redacted DAG experience memory,
  and AG Arena routing proposals without transferring ownership.

## EXTERNAL — adapter requirements (fail closed until built)

- **Cryptographic hashing / binding**: SHA-256 as used above; framed
  digests and outcome roots in the native seam (L6036-7729). Kernel
  `requestExternal .cryptoHash` refuses. No substitute hash is
  acceptable under a SHA-256 claim.
- **Encrypted artifact custody** (L4342-4676; tests L21219-21404):
  `EncryptedArtifactRefV1` carries only plaintext SHA-256, envelope
  digest, schema, protector id, exact byte length — no plaintext,
  ciphertext, key, or path in task records. CAS writes canonical
  envelopes atomically under ignored `_intelligence/_oeos/artifacts`;
  replay checks envelope digest, bound metadata, protector
  authentication, recovered length, recovered plaintext digest.
- **Key protection** (L9874-10099): live composition accepts only exact
  Windows DPAPI CurrentUser protector; fixture protector identifies as
  fixture-only and is rejected at the live seam (L3400-3573). Local
  encrypted custody only — not remote KMS or multi-user isolation (md).
- **Windows boundary** (L24771-25666): owner-only DACL application and
  replay, SID handling, job-object limits (memory commit, CPU), token
  attributes, isolation probe. Process isolation generally:
  `RootlessContainerRunner` / `WindowsResearchRunner` (L11451-11773),
  kernel-private network, write-handle and child controls, wall-deadline
  termination, output-flood bounding (tests L24158-24672).
- **Event-chain native verifier** (L10592-10686 in part; differential
  tests L18592-18840): Rust `oeos_verify_event_chain` agrees with the
  Python lifecycle case-for-case, refusal-code table pinned. If the
  chain returns, keep the differential control.
- **Database / network / provider**: PostgreSQL eventually; loopback
  network only as specified above; provider construction guarded so no
  production module constructs a builtin gateway directly (L1544-1633,
  tests L19934-20024 — the Python guard is FORGET, the rule is not).

## FORGET — retired, with the reason on record

- Higher-operad kernel retirement (L408-490, L4677-4772, L9844-9873,
  L11421-11450, L12415-12523, L14913-14978, L25667-25697): every entry
  point refuses `RUNTIME_RETIRED`, naming successors
  `src/omega_engine/operad` and `src/omega_engine/solver` (L436-437);
  retired in `f4c6fcf3` per L442-449. Implementation remains in git
  history before that commit. The stubs' only remaining value was
  proving nothing silently still ran — discharged.
- Lazy package roots and re-export shims (L1-407 passim): replaced by
  Lean modules; no forwarding layer is to be recreated.
- SQLite migration definitions/runner (above): superseded by the
  PostgreSQL direction; checksum/rollback controls archived as
  requirements.
- Python-only architecture fitness guard (L1544-1633): rule archived
  under EXTERNAL/provider; mechanism does not transfer.
- Near-duplicate retirement test modules (L19585-19779): four copies of
  the same refusal assertions for different former paths.

## UNRESOLVED

- Segment 40 (L10100-10190): `auto-review-agents` skill JSON adapter
  loading `.agents/skills/auto-review-agents/scripts/agents_audit.py`
  via `importlib`. Whether this executor adapter belongs to OEOS, the
  skill estate, or nowhere is not established by the source. Jeremy to
  assign; do not migrate on assumption.
- `final_omega_engine_system_architecture_20260812.md` (md): named
  authoritative baseline, not present in `omega_engine/os/`; not
  fetched in this iteration (outside the authorized directory read
  scope beyond existence checks). UNRESOLVED from here.
- Whether the two plain CAS implementations (L2629-2819) have live
  consumers outside this concatenation: not established; the encrypted
  CAS contract above is the one worth keeping either way.
