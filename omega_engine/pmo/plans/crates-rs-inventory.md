# crates_rs Inventory — Exhaustion Pass Record

**AuthorityEffect:** `None`.
**Date:** 2027-01-01 (America/New_York).
**Pinned to:** `main` at `f0a13dba7c6a94dcfcbdb224d2caf281f1c167e1`, the base of branch `arlo/oe-crates-rs-exhaust`.
**Scope:** every crate remaining under `omega_engine/crates_rs/` at the pin, inventoried from its `Cargo.toml` and `src/lib.rs` (or `src/main.rs`) as actually read, plus a repo-wide reverse-dependency sweep of all `Cargo.toml` files in the materialized trees (`omega_engine/`, `src/`). A `git grep` over HEAD confirmed no `Cargo.toml` outside those two trees references `crates_rs` at all, so the sweep is repo-complete for manifest references. No builds were run (migration waiver).
**Method note:** "Direct deps" lists path dependencies only (registry dependencies omitted). "Reverse deps" lists manifests holding a path dependency on the crate, in any dependency section. Dependency order for the moves was computed from normal + build dependencies; the one dev-dependency cycle (`omega_contracts` ↔ `omega_policy`) is legal Cargo and does not order the moves.
**Duplication check:** no remaining crate's directory or package name collides with an existing `src/omega_engine_v0_runtime/crates/` owner, and each crate's `lib.rs` shows it is the sole implementation of its function. No crate is dispositioned as a duplicate in this pass. `omega_wdp_action_host` is a `#[path]` packaging of `omega_wdp`'s own source (see its entry), not a second implementation.
**Canonical destination for every moved crate:** `src/omega_engine_v0_runtime/crates/<dir>`, registered in `src/Cargo.toml` members, removed from `crates_rs` members.
**Shared sources at the `crates_rs` root (not crates):** `jcs_subset.rs` is `include!`d by `omega_kernel`, `omega_policy`, `omega_symbol_game`, `omega_woland` (`src/jcs.rs`); `contract_shapes_build.rs` is `include!`d by the `build.rs` of `omega_symbol_game` and `omega_symbol_game_runtime`. Both files stay at the `crates_rs` root in this pass and the including sites are repointed to them; their disposition rides with the residual `crates_rs` tree (see the `tests` entry).

## Overview

| Crate (dir) | Package | Files | Shared tests (files) | Disposition |
|---|---|---|---|---|
| alpha_engine | alpha_engine | 15 | tests/alpha_engine (2) | move |
| constants | constants | 3 | tests/constants (1) | move |
| omega_certifiers | omega_certifiers | 13 | tests/omega_certifiers (5) | move |
| omega_context_verify | omega_context_verify | 4 | tests/omega_context_verify (2) | move |
| omega_contracts | omega_contracts | 106 | tests/omega_contracts (32) | move |
| omega_epistemic_immune_system | omega_epistemic_immune_system | 24 | tests/omega_epistemic_immune_system (24) | move |
| omega_id_run | omega_id_run | 6 | — | move |
| omega_intelligence | omega_intelligence | 7 | — | move |
| omega_kernel | omega_kernel | 15 | tests/omega_kernel (3) | move (first, with omega_policy) |
| omega_language_census | omega_language_census | 6 | — | move |
| omega_lifts | omega_lifts | 17 | tests/omega_lifts (1) | move |
| omega_local_green_global_red_lggr | omega_epk | 29 | tests/omega_local_green_global_red_lggr (10) | move |
| omega_mcp_client | omega_mcp_client | 5 | tests/omega_mcp_client (3) + shared fix01 suite | move |
| omega_measurement | omega_measurement | 9 | tests/omega_measurement (2) | move |
| omega_pipelines | omega_pipelines | 11 | tests/omega_pipelines (6) | move |
| omega_policy | omega_policy | 15 | tests/omega_policy (10) | move (first, with omega_kernel) |
| omega_replay | omega_replay | 20 | tests/omega_replay (8) | move |
| omega_sandbox | omega_sandbox | 5 | tests/omega_sandbox (3) | move |
| omega_state | omega_state | 24 | tests/omega_state (108) | move |
| omega_symbol_game | omega_symbol_game | 131 | tests/omega_symbol_game (54) + shared e2e/adversarial | move |
| omega_symbol_game_runtime | omega_symbol_game_runtime | 80 | tests/omega_symbol_game_runtime (27) | move |
| omega_task_harness | omega_task_harness | 7 | tests/omega_task_harness (1) | move |
| omega_terminalizers | omega_terminalizers | 3 | tests/omega_terminalizers (1) | move |
| omega_wdp | omega_wdp | 238 | tests/omega_wdp (309) | move |
| omega_wdp_action_host | omega_wdp_action_host | 2 | — | move |
| omega_woland | omega_woland | 128 | tests/omega_woland (140) | move |
| omega_woland_bench | omega_woland_bench | 29 | tests/omega_woland_bench (12) | move |
| pfp_immune | pfp_immune | 5 | in-crate tests/ only | move |
| tests | omega_engine_tests | 1443 | is the shared tree | **stays** (residual, see entry) |

## Per-crate detail

### alpha_engine
- **Functionality:** Rust implementation of the Paper 6 Alpha Engine harness — proposal / evaluation / authorization phases on the `omega_wdp::primitives` kernel; CLI `alpha`; optional `web` and `real_api` features.
- **Direct path deps:** `omega_wdp`; optional `omega_woland`, `omega_symbol_game_runtime`.
- **Reverse deps:** none.
- **Unique/duplication:** unique; no src owner.
- **Tests/fixtures:** `tests/alpha_engine/` (crosscheck, driver_a — both declared `[[test]]`s) relocates into the crate.
- **Evidence/provenance:** manifest records it is cross-checked against the Python receipt of the harness paper; the crosscheck test travels with it. No other receipts.

### constants
- **Functionality:** generated boundary/numeric constants (`numeric_constants`, boundary error/result types).
- **Direct path deps:** none.
- **Reverse deps:** src `omega_engines`, `omega_higher_category_theory`, `omega_quantum_physics`.
- **Unique/duplication:** unique.
- **Tests/fixtures:** `tests/constants/scale_integration.rs` relocates into the crate.
- **Evidence/provenance:** none beyond the test.

### omega_certifiers
- **Functionality:** certificate machinery — authority minting, certificate boundary, checked packets, closure certificates, counterfeit detection, claim and meron certificates.
- **Direct path deps:** `omega_kernel`, `omega_policy`, `omega_contracts`, src `omega_functional`, src `omega_types`.
- **Reverse deps:** `omega_id_run`, `omega_pipelines`, `omega_symbol_game`, `omega_wdp`, src `omega_quantum_physics`.
- **Unique/duplication:** unique.
- **Tests/fixtures:** `tests/omega_certifiers/` (5 files; 4 declared `[[test]]`s incl. phi1 conformance and Lean parity) relocates into the crate.
- **Evidence/provenance:** the phi1 conformance / Lean-parity fixtures are claim-evidence tests; they travel unchanged with the crate.

### omega_context_verify
- **Functionality:** separate offline verifier for context execution records (RPL-01): replays a record bundle against an externally retained head pin, one status per axis, zero provider calls. Binary of the same name.
- **Direct path deps:** `omega_contracts`, `omega_epistemic_immune_system`, `omega_kernel`, `omega_replay`, `omega_wdp`, src `omega_types`.
- **Reverse deps:** `omega_symbol_game` (dev-dependency).
- **Unique/duplication:** unique; deliberately not linked into `omega_symbol_game` (run as the binary a record names).
- **Tests/fixtures:** `tests/omega_context_verify/` (offline, offline_bundle) relocates into the crate.
- **Evidence/provenance:** the offline-bundle fixtures are verification evidence for sealed records; they travel unchanged.

### omega_contracts
- **Functionality:** law/contract traits and generated bindings for the workspace; build-time contract gate (`build.rs` validates the v1 corpus firewall/identity before compiling); four binaries (binding audit, attest_build, evidence_gate, validate_architecture). Its manifest fences the layer order: contracts must not depend on `omega_replay`.
- **Direct path deps:** src `omega_types`, src `omega_category_theory` (also build-dep); dev-deps `omega_policy`, `omega_kernel`, src `omega_functional`, src `omega_solvers`, src `omega_linear_algebra`.
- **Reverse deps:** `omega_certifiers`, `omega_context_verify`, `omega_id_run`, `omega_policy` (dev), `omega_state`, `omega_symbol_game`, src `omega_homology`.
- **Unique/duplication:** unique.
- **Tests/fixtures:** `tests/omega_contracts/` (32 files; 25 declared `[[test]]`s — corpus ids, council canon, evidence gate, v1 firewalls, governance corpus) relocates into the crate.
- **Evidence/provenance:** the v1 corpus and governance fixtures under its tests are the contract gate's evidence base; they travel unchanged. The build gate itself is authority-relevant: the move changes no build logic, only path geometry.

### omega_epistemic_immune_system
- **Functionality:** the Epistemic Immune System engine — anti-skill motifs, central tolerance (thymus) gate, two-signal danger gating, formulary fences; `sign_capability_registry` binary.
- **Direct path deps:** `omega_kernel`, src `omega_types`.
- **Reverse deps:** `omega_context_verify`, `omega_mcp_client`, `omega_symbol_game`, `omega_woland`, `omega_woland_bench`, `pfp_immune`, src `omega_prompt_civilization`.
- **Unique/duplication:** unique; this is the canonical EIS implementation.
- **Tests/fixtures:** `tests/omega_epistemic_immune_system/` (24 files; 17 declared) relocates into the crate.
- **Evidence/provenance:** parity and custody fixtures travel unchanged.

### omega_id_run
- **Functionality:** ID-Calculus end-to-end run — seed → invariant-defect discovery → generator tape → exact obstruction-wall certificate → citation-ready deposit. Binary of the same name.
- **Direct path deps:** `omega_policy`, `omega_contracts`, `omega_lifts`, `omega_certifiers`, src `omega_homology`, src `omega_linear_algebra`, src `omega_solvers`, src `omega_functional`, src `omega_engines`, src `omega_types`.
- **Reverse deps:** none.
- **Unique/duplication:** unique.
- **Tests/fixtures:** none in the shared tree.
- **Evidence/provenance:** its deposit/certificate outputs are runtime artifacts, not repo fixtures; nothing to relocate.

### omega_intelligence
- **Functionality:** native custody, transfer, certification and retention policy for intelligence artifacts.
- **Direct path deps:** none (registry only).
- **Reverse deps:** `omega_symbol_game`.
- **Unique/duplication:** unique.
- **Tests/fixtures:** none in the shared tree.
- **Evidence/provenance:** none in-tree.

### omega_kernel
- **Functionality:** Tier 0 substrate — the exact rational scalar, the canonical digest, observer identity (`digest`, `elementary`, `exact`, `interval`, `obligation`, …). "Depends on nothing in the workspace; everything depends on it."
- **Direct path deps:** none (registry only; dev-dep ed25519-dalek).
- **Reverse deps:** 20 manifests — `omega_certifiers`, `omega_context_verify`, `omega_contracts` (dev), `omega_epistemic_immune_system`, `omega_local_green_global_red_lggr`, `omega_mcp_client`, `omega_measurement`, `omega_policy`, `omega_symbol_game`, `omega_symbol_game_runtime`, `omega_task_harness`, `omega_wdp`, and src `omega_finite_probability`, `omega_functional`, `omega_higher_category_theory`, `omega_holonomy`, `omega_number_theory`, `omega_quantum_physics`, `omega_solvers`, `omega_types`.
- **Unique/duplication:** unique; the Tier 0 owner.
- **Tests/fixtures:** `tests/omega_kernel/` (digest domain contract, exact enclosures, receipt envelope) relocates into the crate.
- **Evidence/provenance:** `src/jcs.rs` `include!`s the shared `crates_rs/jcs_subset.rs`; the include is repointed to the file's retained location. Receipt-envelope test travels unchanged.

### omega_language_census
- **Functionality:** Rust:Python code-line census and the shrink-only Python budget gate (4:1 target; exclusions declared in `language_census_manifest.json`, decided by Jeremy 2026-10-27). Binary of the same name.
- **Direct path deps:** none (registry only).
- **Reverse deps:** none.
- **Unique/duplication:** unique.
- **Tests/fixtures:** none in the shared tree.
- **Evidence/provenance:** the census manifest is a governance record; the crate locates it relative to the repo tree at runtime, so its readings after the move are path-sensitive — recorded here, not repaired in this pass (waiver).

### omega_lifts
- **Functionality:** lift licenses and lift–forget fixed-point types from the finite obstruction calculus (§7, §14).
- **Direct path deps:** `omega_policy`, `omega_wdp`, src `omega_functional`, src `omega_category_theory`, src `omega_types`, src `omega_solvers`.
- **Reverse deps:** `omega_id_run`, `omega_state`, `omega_symbol_game`.
- **Unique/duplication:** unique.
- **Tests/fixtures:** `tests/omega_lifts/lift_integration.rs` relocates into the crate.
- **Evidence/provenance:** none beyond the integration test.

### omega_local_green_global_red_lggr (package `omega_epk`)
- **Functionality:** Evaluated Path Kernels (LGGR I–VI): exact path composition, completion reflection, soundness check, Gram probing, detector adequacy; host overlays (residual ledger, adequacy protocol).
- **Direct path deps:** `omega_kernel`, `omega_policy`, `omega_replay`, src `omega_holonomy`, src `omega_homology`, src `omega_types`, src `omega_functional`, src `omega_linear_algebra`.
- **Reverse deps:** `omega_pipelines`, `omega_symbol_game`, `omega_wdp`, `omega_woland`, src `omega_solvers`.
- **Unique/duplication:** unique. Note the package name is `omega_epk`; dependents use both the directory path and, in one case, an explicit package rename.
- **Tests/fixtures:** `tests/omega_local_green_global_red_lggr/` (10 files; 10 declared) relocates into the crate.
- **Evidence/provenance:** parity/seam fixtures travel unchanged.

### omega_mcp_client
- **Functionality:** MCP client side — `tools/list` checked against the pinned signed capability registry (ENV-02, N16); `mcp_listing_check` binary.
- **Direct path deps:** `omega_epistemic_immune_system`, `omega_kernel`.
- **Reverse deps:** `omega_symbol_game` (dev).
- **Unique/duplication:** unique.
- **Tests/fixtures:** `tests/omega_mcp_client/` (3 declared) relocates into the crate; its fourth declared test is the shared `tests/fix01_paired_fixtures/suite.rs`, which stays in the shared tree and is repointed to.
- **Evidence/provenance:** the pinned registry digest discipline is authority-relevant; no logic changes in this pass.

### omega_measurement
- **Functionality:** Measurement Kernel — exact, symbolic, interval or certified numerical value evidence; measurement access control.
- **Direct path deps:** `omega_kernel`, src `omega_types`.
- **Reverse deps:** `omega_wdp`.
- **Unique/duplication:** unique.
- **Tests/fixtures:** `tests/omega_measurement/` (finite_response, raw_evidence_boundary) relocates into the crate.
- **Evidence/provenance:** the raw-evidence-boundary test is an evidence-custody fence; travels unchanged.

### omega_pipelines
- **Functionality:** composer for the Π_S^# authority pipeline — Kleisli composition over the refusal monad, five-stage terminalizer, GTLANF idempotent normalizer (ADR-107-001), certifier-loop diagnostic improver.
- **Direct path deps:** `omega_policy`, `omega_wdp`, `omega_certifiers`, `omega_epk`, src `omega_types`, src `omega_homotopy_type_theory`, src `omega_functional`.
- **Reverse deps:** `omega_symbol_game`.
- **Unique/duplication:** unique; self-described canonical home of the pipeline.
- **Tests/fixtures:** `tests/omega_pipelines/` (6 files; 5 declared) relocates into the crate.
- **Evidence/provenance:** GTLANF parity fixtures travel unchanged.

### omega_policy
- **Functionality:** Layer 6 of the execution waist — admissibility evaluation (terms evaluation) and ActionLicense minting; `omega_policy_manifest_gate` binary.
- **Direct path deps:** `omega_kernel`, src `omega_functional`; dev-deps `omega_contracts` (the legal dev-cycle noted in the method), src crates none.
- **Reverse deps:** 12 manifests — `omega_certifiers`, `omega_contracts` (dev), `omega_id_run`, `omega_lifts`, `omega_local_green_global_red_lggr`, `omega_pipelines`, `omega_symbol_game`, `omega_wdp`, src `omega_engines`, src `omega_quantum_physics`, src `omega_solvers`, src `omega_types`.
- **Unique/duplication:** unique; the single license-minting owner.
- **Tests/fixtures:** `tests/omega_policy/` (10 files; 6 declared, incl. custody-manifest falsification and licensing-boundary holes) relocates into the crate.
- **Evidence/provenance:** `src/jcs.rs` `include!`s the shared `crates_rs/jcs_subset.rs` (repointed, file retained). Licensing is authority-relevant: the move changes no policy logic, only path geometry.

### omega_replay
- **Functionality:** traces, witnesses and the replay ledger — append/record logs, dual trace memory, retention, secret scrubber, OTLP projection.
- **Direct path deps:** src `omega_functional`, src `omega_linear_algebra`, src `omega_types` only.
- **Reverse deps:** `omega_context_verify`, `omega_local_green_global_red_lggr`, `omega_symbol_game`, `omega_wdp`, `omega_woland_bench`, src `omega_solvers`.
- **Unique/duplication:** unique.
- **Tests/fixtures:** `tests/omega_replay/` (8 declared) relocates into the crate.
- **Evidence/provenance:** retention/security and trace-writer fixtures are custody evidence; they travel unchanged.

### omega_sandbox
- **Functionality:** process isolation and sandboxed execution seam for the Symbol Game (Job Objects / resource limits); `omega-sandbox-run` binary.
- **Direct path deps:** none (registry only).
- **Reverse deps:** `omega_symbol_game`.
- **Unique/duplication:** unique.
- **Tests/fixtures:** `tests/omega_sandbox/` (3 files; hostile_scripts and windows_capture declared) relocates into the crate.
- **Evidence/provenance:** hostile-script fixtures travel unchanged.

### omega_state
- **Functionality:** CODA state machinery — coda1–coda8 classifiers, degree shift, lift license, transition coverage, defect terminalization, migration bundle, import-oracle firewall, application convergence, operator registry runtime.
- **Direct path deps:** `omega_contracts`, `omega_wdp`, `omega_lifts`, src `omega_linear_algebra`, src `omega_homology`, src `omega_types`.
- **Reverse deps:** none.
- **Unique/duplication:** unique.
- **Tests/fixtures:** `tests/omega_state/` (108 files; 22 declared — the largest per-crate test holding after `omega_wdp` and `omega_woland`) relocates into the crate.
- **Evidence/provenance:** upstream-fixture custody and witness-receipt-DAG tests are provenance-bearing; they travel unchanged.

### omega_symbol_game
- **Functionality:** native Symbol Game host — atomic, evidence-only host for candidates; OESOS, evidence, packets, campaign execution; binary of the same name; `build.rs` includes the shared contract-shapes builder.
- **Direct path deps:** 16 crates_rs crates (`omega_policy`, `omega_contracts`, `omega_kernel`, `omega_wdp`, `omega_pipelines`, `omega_epk`, `omega_intelligence`, `omega_symbol_game_runtime`, `omega_task_harness`, `omega_certifiers`, `omega_replay`, `omega_sandbox`, `omega_woland`, `omega_epistemic_immune_system`, `omega_lifts`; dev: `omega_context_verify`, `omega_mcp_client`) and 13 src crates (incl. `omega_operads`).
- **Reverse deps:** none.
- **Unique/duplication:** unique; the canonical Symbol Game host.
- **Tests/fixtures:** `tests/omega_symbol_game/` (54 files; 48 declared) relocates into the crate. Two declared targets live in shared dirs — `tests/e2e_anomalon_pfp/` and `tests/adversarial/` — which stay in the shared tree and are repointed to.
- **Evidence/provenance:** `build.rs` `include!`s `crates_rs/contract_shapes_build.rs` and `src/jcs.rs` `include!`s `crates_rs/jcs_subset.rs`; both shared files are retained and the includes repointed. Context-execution-record fixtures are evidence; they travel unchanged.

### omega_symbol_game_runtime
- **Functionality:** the Symbol Game round loop — candidate packets, host round records, frontier state, exact domain adapters; `symgam` binary.
- **Direct path deps:** `omega_kernel`, `omega_wdp`, and src `omega_linear_algebra`, `omega_operad_theory`, `omega_prompt_civilization`, `omega_functional`, `omega_quantum_physics`, `omega_homology`, `omega_holonomy`, `omega_engines`.
- **Reverse deps:** `alpha_engine` (optional), `omega_symbol_game`, `omega_woland`, `omega_woland_bench`, src `omega_prompt_workbench`. This is the crate `pfp_operads` reaches back to `crates_rs` for (per the obligations file).
- **Unique/duplication:** unique; the canonical round-loop owner.
- **Tests/fixtures:** `tests/omega_symbol_game_runtime/` (27 files; 24 declared) relocates into the crate.
- **Evidence/provenance:** `build.rs` `include!`s `crates_rs/contract_shapes_build.rs` (retained, repointed). Golden/parity fixtures travel unchanged.

### omega_task_harness
- **Functionality:** OEOS task harness — task state machine, harness receipts, route binding, arena records (moved out of `omega_kernel` historically, per its own doc).
- **Direct path deps:** `omega_kernel`.
- **Reverse deps:** `omega_symbol_game`.
- **Unique/duplication:** unique.
- **Tests/fixtures:** `tests/omega_task_harness/falsification_tests.rs` relocates into the crate.
- **Evidence/provenance:** harness receipts are its runtime output format; the falsification test travels unchanged.

### omega_terminalizers
- **Functionality:** terminalizer engines and classification terminalizers (pointed obstruction classifiers).
- **Direct path deps:** src `omega_types` only.
- **Reverse deps:** none.
- **Unique/duplication:** unique.
- **Tests/fixtures:** `tests/omega_terminalizers/descent_integration.rs` relocates into the crate.
- **Evidence/provenance:** none beyond the test.

### omega_wdp
- **Functionality:** Witnessed Difference Programme foundational mathematics — Finite Obstruction Calculus, exact rational dual-certified cochains, Moore behavioral quotients, presheaves; Genesis primitives (`omega_wdp::primitives`) with `omega`, `po000`, `genesis_replay` binaries.
- **Direct path deps:** `omega_policy`, `omega_certifiers`, `omega_epk`, `omega_measurement`, `omega_replay`, `omega_kernel`, and 11 src crates (`omega_types`, HoTT, functional, homology, linear_algebra, holonomy, combinatorics, quantum_physics, finite_probability, number_theory, solvers, category_theory).
- **Reverse deps:** 11 manifests — `alpha_engine`, `omega_context_verify`, `omega_lifts`, `omega_pipelines`, `omega_state`, `omega_symbol_game`, `omega_symbol_game_runtime`, `omega_woland`, `omega_woland_bench`, the `tests` package, src `omega_engines`.
- **Unique/duplication:** unique; the foundational-mathematics owner.
- **Tests/fixtures:** `tests/omega_wdp/` (309 files; ~120 declared targets incl. genesis, DDC, CODA-Q and PO-000 suites) relocates into the crate.
- **Evidence/provenance:** the genesis/PO-000 receipt tests are provenance-bearing (the `po000` binary prints the PO-000 replication receipt); all fixtures travel unchanged.

### omega_wdp_action_host
- **Functionality:** standalone stdin/stdout action host that compiles `omega_wdp`'s `src/action_observation.rs` directly via `#[path]`, "without the engine-wide dependency graph" (its manifest's own words). Own version (0.1.0) and license (Apache-2.0) — it does not inherit the workspace package.
- **Direct path deps:** none (registry only). Source-level dependency: `#[path = "../../omega_wdp/src/action_observation.rs"]` — geometry is preserved by moving both crates to the same destination parent.
- **Reverse deps:** none.
- **Unique/duplication:** not a duplicate implementation — a packaging of the canonical owner's source; the implementation still lives only in `omega_wdp`.
- **Tests/fixtures:** none.
- **Evidence/provenance:** none in-tree.

### omega_woland
- **Functionality:** Woland routing, exact terms evaluation and seat gateway behind Arena ports; the OpenRouter client other crates reuse; stage and provider test suites were folded into this crate historically.
- **Direct path deps:** `omega_wdp`, `omega_symbol_game_runtime`, `omega_epistemic_immune_system`, `omega_epk`, src `omega_types`, src `omega_operads`, src `omega_linear_algebra`, src `omega_solvers`, src `omega_sheaf_theory`, src `omega_homology`, src `omega_number_theory`.
- **Reverse deps:** `alpha_engine` (optional), `omega_symbol_game`, `omega_woland_bench`.
- **Unique/duplication:** unique; the canonical Woland crate.
- **Tests/fixtures:** `tests/omega_woland/` (140 files; ~70 declared, incl. `stage/` and `providers/` subtrees) relocates into the crate.
- **Evidence/provenance:** `src/jcs.rs` `include!`s the shared `crates_rs/jcs_subset.rs` (repointed, file retained). Parity/journal/novella fixtures are provenance-bearing; they travel unchanged.

### omega_woland_bench
- **Functionality:** Omega Exam lane 1 — Z2 sign/gauge problems in disguise, graded exactly by the host, run through Woland. AuthorityEffect: None.
- **Direct path deps:** `omega_symbol_game_runtime`, `omega_woland`, `omega_replay`, `omega_wdp`, `omega_epistemic_immune_system`, src `omega_homology`, src `omega_number_theory`, src `omega_types`, src `omega_prompt_civilization`.
- **Reverse deps:** none.
- **Unique/duplication:** unique.
- **Tests/fixtures:** `tests/omega_woland_bench/` (12 files; 11 declared) relocates into the crate.
- **Evidence/provenance:** exam grading fixtures travel unchanged.

### pfp_immune
- **Functionality:** host immune CLI for PFP — screen, decide, taint, select, exclusion; the exact immune decide owner shared by typed callers, JSON and the CLI.
- **Direct path deps:** `omega_epistemic_immune_system`, src `omega_prompt_civilization`.
- **Reverse deps:** none.
- **Unique/duplication:** unique.
- **Tests/fixtures:** in-crate `tests/` only; nothing in the shared tree.
- **Evidence/provenance:** none in-tree.

### tests (package `omega_engine_tests`) — RESIDUAL, does not move
- **Functionality:** the shared integration-test package for the whole legacy workspace (1,443 files, 945 `.rs`): per-crate test directories, shared suites, and fixture/receipt stores.
- **Direct path deps:** `omega_wdp`, src `omega_homology`, src `omega_operad_theory`. Its own declared targets are `e2e/e2e_tests.rs` and `integration/integration_tests.rs`.
- **Why it stays:** after this pass it still holds (a) shared suites referenced by moved crates' manifests — `adversarial/`, `e2e_anomalon_pfp/`, `fix01_paired_fixtures/`; (b) fixture/evidence stores with no single crate owner — `common/`, `probes/`, `receipts/`; (c) test directories whose owners are not crates at all (`omega_economics/`, `omega_mub/`); (d) its own e2e/integration targets. Per-crate directories for crates moved in this pass relocate into their crates; directories for src-resident crates (moved in earlier phases) relocate to their owners in the same pass. Retiring this package requires a separate disposition for (a)–(d); nothing is discarded here.
- **Evidence/provenance:** `receipts/` is an evidence store by name and content; it stays exactly where it is in this pass.

## Shared root sources — residual
`omega_engine/crates_rs/Cargo.toml` (workspace manifest for the residual `tests` package), `Cargo.lock`, `contract_shapes_build.rs`, and `jcs_subset.rs` remain with the residual tree. The two `.rs` files are live shared sources for moved crates (includes repointed); the lockfile is stale relative to the moves and is left as-is under the waiver.

## Classification: `omega_moscow_operads` (atlas/ANA-005-OPERADS/code/) — R03

Read in full for this pass: `Cargo.toml`, `src/lib.rs` (58 lines), `src/parity.rs` (62), `src/woland_swarm_operad.rs` (737), `tests/parity_vectors.rs`, `tests/woland_swarm_operad.rs`. The crate does not build as wired: 7 of its 8 path dependencies point into a repo-root `code/rust/` tree that does not exist (`omega_operad_canon`, `engine_operad_theory`, `omega_operads`, `pfp_operads`, `omega_obstruction_transfer`, `engine_symbol_host_runtime`, `engine_types` — pre-reorganization names); only `ana054_operads` (`../rust`, its sibling) resolves. **Classification only — nothing in the Atlas tree was changed or retired in this pass.**

| Component | Classification | Evidence |
|---|---|---|
| `src/lib.rs` re-export façade | **Duplicated implementation (façade)** | Pure re-exports of canon / theory / omega_operads / pfp_operads / symbol-host / types items. Every named item has a current canonical owner in the runtime estate under current names (e.g. `DdcOp` at `omega_types::ddc_op`, `SUBCOLOUR_SCHEMAS` at `omega_operad_canon`, `SkillOperandV1` at `omega_symbol_game_runtime::operand`, `ImmuneScreenPort` at `pfp_operads::families::immune_port`). No unique code. |
| `src/woland_swarm_operad.rs` — component machinery (SwarmSpecialization narrowing, 8-letter DDC trace letters, immune-screen adapter, bounded operand injection, budget ledger) | **Duplicated implementation** | Verified against the current tree: `SwarmSpecialization` with narrowing validation (`validate_within`) is owned by `omega_woland::specialization` (runtime estate) and consumed by `omega_symbol_game::woland_support` and `omega_woland`'s `oewas_oeeis_bridge`; the 8 canonical DDC letters are `omega_types::ddc_op::DdcOp::CANONICAL_LETTERS`; operand injection is owned by `omega_symbol_game_runtime::operand`; the immune port by `pfp_operads`; budget ledger machinery by `_v0::domain::budget`. The Dec 2026 determination (components owned piece-by-piece outside the crate) is **sustained** against the current tree, with the owners now named at their post-migration addresses. |
| `src/woland_swarm_operad.rs` — the integrated composition (`WolandSwarmOperad` 5-seat blind-handoff state machine with Discriminate isolation, 7-stage `SwarmStage` perimeter, `WolandOperadReceipt` with canonical JCS SHA-256 digest) | **Unique executable functionality** | No same-shape owner exists in the current tree: `_v0`'s domain owns the pieces (retinue/roster, opposition blind views, stage_graph, trace, verification) but no integrated 5-seat operad validator or receipt type under any name (grep for `WolandSwarmOperad`, `SeatId`, `WolandOperadReceipt` across `src/` and `omega_engine/` hits only the runtime `omega_woland` specialization module's separate contract). Preserved as-is; consolidation into a canonical implementation is a separate, future decision — not executed here. |
| `src/parity.rs` + `tests/` | **Historical research evidence** | `parity.rs` binds canon colour names, OP-18 settled subcolours and facet names against `parity_vectors.json`; its own comment records the fixture path as "historical path; absent in current tree". The two test files are the executable evidence for the swarm operad's claimed behavior. Retained untouched as evidence. |
| Sibling `ana054_operads` (`code/rust/`, the crate's one resolving dependency) | **Duplicated implementation** | Its `src/` (compose, ddc, render, subcolour/subcolours, types, `operad_canon.json`, canon tests) is a second copy of the operad-canon implementation whose canonical owner is the runtime `omega_operad_canon` (with `omega_types::ddc_op`). Recorded here because the moscow crate re-exports its `subcolours`; not itself classified under R03's crate scope and not touched. |

**Net R03 answer:** `omega_moscow_operads` is a non-building integration façade whose component machinery duplicates canonical owners at current addresses, wrapped around one unique composition (the integrated swarm-operad validator/receipt) and one body of historical parity evidence. Preserve everything; any retirement of the duplicated parts or adoption of the unique composition requires its own commission.
