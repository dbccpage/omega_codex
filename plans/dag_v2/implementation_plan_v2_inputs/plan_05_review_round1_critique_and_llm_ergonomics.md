# Plan 05 — Review Round 1 Critique, Rigor Prescriptions & LLM Token-Efficiency Architecture

**AuthorityEffect:** `None` (Program review critique and Round 2 architecture specification; zero repository files modified.)  
**Repository Baseline Verified:** `c83fe2e6c4dbadbc95f64f297d5935e5c7c58e3e` (`git status --short`: clean)  
**Parent Plan:** [implementation_plan.md](file:///C:/Users/a343o/.gemini/antigravity/brain/f26809f8-ab89-47c4-b8d6-cc9d82b15ee1/implementation_plan.md)

---

## 1. Executive Summary & Cross-Document Map

External Review Round 1 accurately diagnosed key structural gaps in `omega_codex` at commit `c83fe2e6`—all quantitative counts, file inventories, obligation/edge anomalies, `DER-49` scope drift, `DER-52` four-medium separation, and `dag_heatmap_review.html` payload metrics match disk. However, Round 1's additions to `implementation_plan.md`, `plan_01`, and `plan_02` were not propagated into `plan_03` or `plan_04`, left six formal/schema rigor gaps unaddressed (notably binary edges vs. AND-OR proof routes, `0` `discharges` edges across `1,279` prose-discharged obligations, per-medium scope attribution, multi-claim external attribution, and a wildcard `catalog_terms` bypass in `paper_from_dag_compiler.py:817`), and omitted a token-budgeted read/edit architecture for LLM agents (`TBNF` naming collision with `normal_forms/nf.representation.tbnf.yaml`, `106–118 KB` hub nodes, `0 / 14,327` line spans, and `45.24 MB` `atlas/` monoliths).

This document records the verified findings across **Track A (DAG Librarian)**, **Track B (General Math Expert)**, and **Track C (LLM Token-Efficiency Expert)** that govern the harmonized **Review Round 2** updates across the planning suite:

| Document | Role in Round 2 Suite | Key Round 2 Updates Driven by Plan 05 |
|---|---|---|
| **[implementation_plan.md](file:///C:/Users/a343o/.gemini/antigravity/brain/f26809f8-ab89-47c4-b8d6-cc9d82b15ee1/implementation_plan.md)** | Executive Master Plan (Sagas 1–7, PR DAG, DoD, Effort, Intake) | Rename `TBNF` → `PBNF`; replace overclaiming Cogentic loop verb with `Propose–Verify–Ledger`; update `VULN-01`, `1,112`-line `server.py`, closure-hasher trigger wording, `USD 18/hr`–`USD 60/hr` currency formatting, and 942-core boundary-edge precision. |
| **[plan_01_sagas_and_schema_blueprint.md](file:///C:/Users/a343o/.gemini/antigravity/brain/f26809f8-ab89-47c4-b8d6-cc9d82b15ee1/plan_01_sagas_and_schema_blueprint.md)** | Detailed Sagas 1–7 & Strict 1NF–6NF Zero-`NULL` ER Blueprint | Add AND-OR proof-route, obligation-closure, countermodel, per-medium binding, multi-claim external attribution, and `artifact_symbol_span` 6NF relvars; fix `edge_kind_domain` (5 kinds), `paper_type_domain`, `RECEIPT` composite PK, `node_retraction_6nf`, `stage_readiness_rollup`, `PBNF`, and `ProposalPatchV2`. |
| **[plan_02_tdd_and_verification_attack.md](file:///C:/Users/a343o/.gemini/antigravity/brain/f26809f8-ab89-47c4-b8d6-cc9d82b15ee1/plan_02_tdd_and_verification_attack.md)** | Pre-Agreed Public Seams A–H & Red → Green Attack Matrix | Replace BFS retraction property with monotone Horn AND-OR fixed-point retraction; add Red negative controls for `Terms` wildcard bypass, `DER-49` scope mismatch, `OWE-3665` prose discharge, multi-claim shared-digest external intake, `PBNF` budget inclusion, and `ProposalPatchV2` `409` ETag refusal. |
| **[plan_03_parallel_swarm_models_and_skills.md](file:///C:/Users/a343o/.gemini/antigravity/brain/f26809f8-ab89-47c4-b8d6-cc9d82b15ee1/plan_03_parallel_swarm_models_and_skills.md)** | Multi-Cloud Swarm, Model × Effort & Skill Matrix | Harmonize with thin atlas reader + 25-file checks + proof-route/external-credit lanes; enforce `PBNF` Tier-1/Tier-2 worker access rules (`<= 120`-line `atlas slice`, no mega-JSON dumps), `ProposalPatchV2` hub decoupling, and ARTEMIS token telemetry. |
| **[plan_04_codex_adversarial_review_workflow.md](file:///C:/Users/a343o/.gemini/antigravity/brain/f26809f8-ab89-47c4-b8d6-cc9d82b15ee1/plan_04_codex_adversarial_review_workflow.md)** | Codex Hostile & Helpful PR Review & Rebuttal Loop | Harmonize invariants (`discharges`, proof routes, external credit/rights, thin atlas checks); add `<= 24,000`-token `PBNF` budget, bulk generated-diff Merkle summaries (`terms_docs/`, `taxonomy/`), and bounded command logs to `tools/codex_review_packet.py`. |
| **[plan_05_review_round1_critique_and_llm_ergonomics.md](file:///C:/Users/a343o/.gemini/antigravity/brain/f26809f8-ab89-47c4-b8d6-cc9d82b15ee1/plan_05_review_round1_critique_and_llm_ergonomics.md)** *(this doc)* | Review Round 1 Audit & LLM Token-Efficiency Architecture | Authoritative record of Tracks A, B, and C findings, reconciled counts, schema/gate prescriptions, and `PBNF` Tier-0/1/2 + `ProposalPatchV2` specifications. |
| **[dag_heatmap_review.html](file:///C:/Users/a343o/.gemini/antigravity/brain/f26809f8-ab89-47c4-b8d6-cc9d82b15ee1/dag_heatmap_review.html)** | Standalone Point-in-Time Review Exhibit (`c83fe2e6`) | Verified `2,783,509` B self-contained exhibit (`4,796` nodes, `11,216` edges, `253` math passages, `0` missing of `9,647` paths); documented local worktree `atlasMap` URI and hardcoded edge-status caveats. |

---

## 2. Track A — DAG Librarian Verification (What Codex Got Right vs. Missed / Inconsistent)

### 2.1 Verified Repository Reconciliation at `c83fe2e6`

Every numeric and structural figure introduced by Review Round 1 was checked read-only against `omega_codex` at `HEAD = c83fe2e6c4dbadbc95f64f297d5935e5c7c58e3e`:

| Subject / Metric | Round 1 Claim | Verified Disk Reality (`c83fe2e6`) | Exact Source Witness | Status |
|---|---:|---:|---|---|
| **Immediate `atlas/` files** | `25` regular files + `archive/` | **`25`** regular files + **`1`** subdir (`archive/`, `8,357` files: `8,322` unreferenced, `35` referenced) | `Path('atlas').iterdir()`, `dag/taxonomy/summary.json` | **Exact Match** |
| **Total DAG v1 / v2 Nodes** | `4,796` | **`4,796`** (`OWED: 2,691`, `DERIVED: 2,095`, `IMAGINED: 10`; `gate_status`: `LEGACY_UNATTESTED: 2,364`, `OWED: 1,422`, `APPROVED: 1,010`) | `dag/derivation_dag.json`, `dag/v2/manifest.json`, `dag/v2/nodes/` | **Exact Match** |
| **Total DAG v1 / v2 Edges** | `11,216` (`LEGACY_UNATTESTED`) | **`11,216`** (`LEGACY_UNATTESTED: 11,216`, `0` unmatched; `supplies_terms: 4,972`, `motivates_bridge: 2,829`, `extends_to: 1,971`, `derives: 1,444`, `discharges: 0`; `terms_docs: 0`) | `dag/v2/edges/`, `dag/v2/manifest.json` | **Exact Match** |
| **942-Node Perfected Core Boundary** | `942` perfected; `1,303` internal; `1,212` entering (`8,387` deductive) | **`942`** `PERFECTED` (`20` `CONDITIONALLY_PERFECTED`, `3,834` `NON_PERFECTED`); `8,387` deductive edges: **`1,303`** internal, **`1,212`** entering (`supplies_terms: 1,133`, `derives: 62`, `extends_to: 17`), **`692`** leaving | `dag/tripartite_correspondence_audit.json`, `dag/derivation_dag.json` | **Exact Match** |
| **Obligations & Queue** | `1,348` open (`1,208` no outgoing), `21` priced, `1,279` discharged (`0` `discharges` edges); queue `1,065` ready / `283` blocked | **`1,348`** `OPEN_PROOF_OBLIGATION` (`1,208` with `0` outgoing), **`21`** `PRICED_PROOF_OBLIGATION`, **`1,279`** `DISCHARGED_PROOF_OBLIGATION` (`0` `kind: "discharges"` edges); `next_owed.md:12` = `1,065` ready / `283` blocked | `dag/v2/nodes/`, `dag/v2/edges/`, `dag/next_owed.md:12` | **Exact Match** |
| **`OWE-3665`, `OWE-10`, `OWE-05/06`** | `OWE-3665` prose `"Resolved by DER-33665"` via `extends_to`; `OWE-10` 2 `motivates_bridge` / 0 deductive; `OWE-05/06` 0 outgoing | **`OWE-3665`**: `DISCHARGED_PROOF_OBLIGATION`, `LEGACY_UNATTESTED`, incoming `EDGE::DER-33665::extends_to::OWE-3665`, `0` outgoing; `OWE-10`: `2` `motivates_bridge` (`OWE-4778`, `OWE-6309`), `0` deductive; `OWE-05`, `OWE-06`: `0` outgoing | `dag/v2/nodes/a4/owe-3665.json`, `dag/v2/edges/02/edge__der-33665__extends_to__owe-3665.json` | **Exact Match** |
| **Spine Unplaced Nodes** | `1,395` unplaced | **`1,395`** (`4,796 - 3,401` assigned in `codex_spine.json`) | `dag/codex_spine.json` | **Exact Match** |
| **Medium Pointers** | `1,984` Lean / `1,176` Rust | **`1,984`** nodes with Lean pointers (`lean_file`/`lean_module`/`receipt_json`/`lean_theorems`); **`1,176`** with `rust_checks` (`461` also have `rust_modules`) | `dag/derivation_dag.json` | **Exact Match** |
| **`DER-52` & `DER-49`** | `DER-52` across 4 media; `DER-49` Lean/Rust scope mismatch + missing Python path | **`DER-52`**: Prose (`der_52_*.md`), Math (`graph.math`), Lean (`LocalCompatibility.lean`, `15` theorems), Rust (`local_observation.rs` + `4` `rust_checks`); **`DER-49`**: DAG claims general `3x3` matrix-word invariance (`LEAN4_AND_RUST_VERIFIED`), whereas `TrotterCharPoly.lean:5-15` checks `33` `evalCleared`/dimension/multiplicity constants for `M=1..3`, Rust computes `G^{(2)}_{4,M}` for `M<=8`, and prose `:80,83` cites absent `code/python/` | `dag/v2/nodes/b2/der-52.json`, `dag/v2/nodes/b8/der-49.json`, `TrotterCharPoly.lean`, `trotter_poly.rs` | **Exact Match** |
| **Historical Open & Wall Counts** | `1,353` open rows; `4,769` nodes / `11,088` edges on wall | `csv.DictReader` yields **`1,353`** unique `dag_id` rows (`e61d056e`; raw `splitlines()` = `1,365` due to embedded newlines); `reconstruction_wall.svg` prints **`4,769`** / **`11,088`** | `atlas/reconstruction_open.tsv`, `atlas/reconstruction_wall.svg` | **Exact Match** |
| **Estate Taxonomy Counts** | `2,654` Lean, `4,569` Rust, `9,027` derivations, `8,322` archive, `1,967` exp, `2,564` edu, `369` NF, `33` relocations, `103` Python-gated | All 9 counts match `dag/taxonomy/summary.json`, `atlas_relocations.tsv`, and `tripartite_correspondence_audit.json` (`RECORDED_UNDER_PYTHON: 103`) | `dag/taxonomy/summary.json`, `dag/tripartite_correspondence_audit.json` | **Exact Match** |
| **`dag_heatmap_review.html`** | `4,796` nodes, `11,216` edges, `253` math passages, `0` missing paths | Decoded gzip+base64 payload: `rev=c83fe2e6...`, `4,796` nodes, `11,216` edges, **`253`** `math` entries, `3` `snips`, `335` `tax`, `1` `caseNotes`, **`0` missing of `9,647` unique paths** | `dag_heatmap_review.html` Script 1 | **Exact Match** |

### 2.2 Verified Round 1 Discrepancies to Fix in Round 2

Direct cross-checking of `implementation_plan.md`, `plan_01`–`plan_04`, `scratch/e26bf216_digest.md`, and `dag_heatmap_review.html` identified seven concrete discrepancies:

1. **Stale `VULN-01` Premise (`implementation_plan.md:93,197`, `plan_01:36`, `plan_02:40`):** Round 1 repeats `dag/test_gap_catalog.md:34-40` in calling `2_mark_checks.py`, `4_frozen_checks.py`, and `5_forcing_checks.py` "zero-assertion minimal-chain scripts". On `c83fe2e6`, those three files already contain **`14`**, **`11`**, and **`20`** `assert` statements respectively (plus `1` `raise` in `2_mark_checks.py`; all 7 scripts under `dag/derivations/01_pregenesis/der_19/evidence/minimal_chain/` contain 11–63 `assert`s). The actual Sprint 1.3 gap is verifying CI execution and replacing bare `assert`s (which `python -O` strips) with explicit non-zero failure paths covering every printed invariant.
2. **Unharmonized `plan_03` and `plan_04`:** Both files were left at the pre-Round-1 baseline (`4:34 PM` vs. `5:11 PM`). `plan_03` omits the thin read-only atlas heatmap milestone, the 25-file `atlas/` inventory/acceptance checks, `dag_heatmap_review.html`, and proof-route / external-credit verification lanes; `plan_03:100` also references `node_retraction_6nf`, which appears in `plan_01`'s ER diagram (`:152`) without Saga 1/2 prose definition. `plan_04:43` omits `edge_kind='discharges'`, proof-route integrity, external-credit/rights checks, and the thin reader acceptance gate.
3. **Schema Parity Gaps Across `plan_01`, `e26bf216_digest.md`, and `dag_v2`:**
   - `edge_kind_domain` (`plan_01:51`) does not enumerate all 5 `EdgeKind` values (`derives`, `supplies_terms`, `extends_to`, `discharges`, `motivates_bridge`) already defined in `dag/v2/schemas/dag_v2.schema.json:400-405` and `code/rust/src/checks/checks_g03/src/dag_v2/model.rs:109-127` (`e26bf216_digest.md:713` omitted `discharges`).
   - `paper_type_domain` (`plan_01:51`) must explicitly include `'external_research_intake'` (queried at `plan_01:128` and `implementation_plan.md:203`, missing from `e26bf216_digest.md:795`).
   - `node_retraction_6nf` must be defined in `plan_01` Saga 1/2 prose, and `stage_readiness_rollup` (`e26bf216_digest.md:584`) must be included in `plan_01`'s ER diagram.
   - `RECEIPT` (`plan_01:52,156`), partitioned `PARTITION BY RANGE (checked_at)`, must specify the composite primary key `(receipt_sha256, checked_at)` required by PostgreSQL declarative range partitioning.
4. **Stale `server.py` Line Count:** `implementation_plan.md:96` and `plan_01:80` cite `apps/codex_reader/chat_api/entrypoints/server.py` as `1,083` lines; at `c83fe2e6` it is **`1,112` lines**.
5. **Seam H Naming Drift:** `implementation_plan.md:83` refers to Seam H as `core.autocrlf=true custody`, whereas `plan_02:32` titles it `Portability & Cross-Platform Custody`. Round 2 should use `Portability & Cross-Platform Custody (core.autocrlf=true)` consistently.
6. **KaTeX Dollar-Delimiter Collision:** `implementation_plan.md:253`, `plan_01:129`, and `plan_03:101` previously placed currency amounts (`$18/hr` and `$60/hr`) in ways that risk KaTeX inline-math parsing or literal backslashes inside backticks. Use `USD 18/hr` / `USD 60/hr` (or bare `$18/hr` inside code spans / escaped \$18/hr in plain prose, never both).
7. **`dag_heatmap_review.html` Exhibit Caveats:** Script 2 line 21 embeds a machine-local `atlasMap` URL (`file:///C:/Users/a343o/.gemini/antigravity/worktrees/omega_codex/redesign_research_dag/atlas/reconstruction_map.html`), and the Connections tab hardcodes `"All edges in this edition carry LEGACY_UNATTESTED."` because edge tuples (`[from, to, kind, note, terms]`) omit per-edge `gate_status`. Both are accurate for this local worktree exhibit at `c83fe2e6` and must be parameterized before reuse on post-Saga-3 editions.

---

## 3. Track B — General Math Expert Rigor Critique & Round 2 Prescriptions

Review Round 1's reader section (`implementation_plan.md` §"Atlas preservation and the first reader release") correctly identified five foundational mathematical/epistemological blind spots, but those requirements were not carried into `plan_01`'s 6NF relvars, `plan_01`'s Rust/Python gate specs, or `plan_02`'s TDD negative controls.

### 3.1 AND-OR Proof-Route B-Hypergraph vs. Reading Order

- **Observed Code & Plan Defect:** `git grep -l '"premise_group_ids"' -- dag/v2/edges/` returns **`0`** matches. Although `dag_v2.schema.json:408-411` and `model.rs:408-409` define `premise_group_ids`, `gate.rs:332-336` uses it **only** for `edge_id` string syntax validation in `SCHEMA_VALID` and ignores it in `ACYCLIC_DEDUCTIVE`, `TERMS_SUPPLIED`, and `EDGE_DOCS_COMPLETE`. Meanwhile, `paper_from_dag_compiler.py:651-781, 872` evaluates `owed_map[nid] = any(owed_map[p] for p in parents_by_child[nid])`, which simultaneously downgrades a `DERIVED` node if *one* disjunctive `OWED` route is attached, while `plan_01:34` and `plan_02:40` specify retraction cascades as flat BFS (`"transitive closure of RETRACTED equals BFS cone"`)—directly contradicting `implementation_plan.md:69` (*"Retract one of two alternative routes. Only consumers that lost their last supported route lose that support."*). By contrast, `dag/v2/indexes/source_graphs_tfqm.json:4-11` and `atlas/reconstruction_tfqm.tsv:1028-1037` already distinguish conjunctive route inputs, disjunctive alternative routes, and non-deductive reading order (`RECORD_PARENT`).
- **Round 2 Prescription:**
  1. Model deduction in `plan_01` as a **directed B-hypergraph (AND-OR graph)** via four 6NF relvars:
     - `proof_route_6nf(route_id PK, target_dag_id FK, route_kind_code FK, route_status_code FK, valid_during)` (multiple rows per `target_dag_id` represent **OR** alternatives)
     - `proof_route_premise_6nf(route_id FK, premise_dag_id FK, edge_id FK, premise_role_code, valid_during)` (rows sharing `route_id` represent **AND** joint premises)
     - `proof_route_evidence_6nf(route_id FK, artifact_sha256 FK, receipt_sha256 FK, checked_at, valid_during)`
     - `route_holds_term_6nf(route_id FK, term_id FK, supplier_dag_id FK, valid_during)`
  2. Keep non-deductive relationships in strictly disjoint relvars (`edge_kind_domain.is_deductive = FALSE`): `transition_bridge_6nf` (editorial "Why Here" seams), `reading_order_edge_6nf` (`RECORD_PARENT` reading order), `motivation_edge_6nf` (`motivates_bridge`), and `citation_import_edge_6nf` (`cites | imports_conditional | adapts | reproduces | refutes`).
  3. Replace flat BFS retraction in `plan_01` (S1.2) and `plan_02` (Saga 1) with **monotone Horn least-fixed-point retraction**: retracting `u` invalidates every route `r` containing `u` as a premise, and node `v` flips to `STALE_UPSTREAM_RETRACTION` if and only if `supported_routes(v) == ∅`.
  4. Restrict `dag_v2_gate --mode strict-subgraph` (`plan_01` S3.1) to certify a node inside the `942`-node `PERFECTED` core only if it has at least one complete AND-route wholly internal to the core (`1,303` internal edges), explicitly surfacing nodes whose routes depend on the **`1,212` entering boundary edges**.

### 3.2 Explicit Obligation Closure & Countermodels

- **Observed Code & Plan Defect:** All `1,279` `DISCHARGED_PROOF_OBLIGATION` nodes have `0` `discharges` edges. `OWE-3665` (`LEGACY_UNATTESTED`) claims `"Resolved by DER-33665"` via an `extends_to` edge (`edge__der-33665__extends_to__owe-3665.json`), while `dag/derivations/integration/agent2_grade_two_native_follow_up/README.md:7` states that `DER-33665` supplies a score-shift countermodel (`0,1` vs. `100,101`) and *"A bridge based on report-grounded dominance would need its own terms."* Grouping all `1,279` prose-discharged obligations under **Green** (`e26bf216_digest.md:240`) conflates legacy prose assertions with verified formal closure.
- **Round 2 Prescription:**
  1. Add `obligation_closure_6nf(closure_id PK, obligation_dag_id FK, obligation_statement_sha256, resolver_dag_id FK, resolver_statement_sha256, edge_id FK, discharge_scope_code FK, success_criterion, remaining_gap_summary, receipt_sha256 FK, checked_at, valid_during)` with closed `discharge_scope_domain ∈ {FULL, PARTIAL, CONDITIONAL, REFUTED_BY_COUNTERMODEL, NOT_NEEDED_WITH_WITNESS, LEGACY_PROSE_ONLY}`.
  2. Add `node_obstruction_countermodel_6nf(countermodel_id PK, source_dag_id FK, obstructed_target_id, countermodel_text, obstructed_inference, witness_artifact_sha256 FK, valid_during)` (separating structural obstruction witnesses like `DER-33665` from derivations).
  3. Enforce color/gate fence: any `DISCHARGED_PROOF_OBLIGATION` lacking an `APPROVED` `discharges` edge + `FULL` `obligation_closure_6nf` + valid `Receipt` **cannot** render Green (renders Yellow/Orange as `LEGACY_PROSE_DISCHARGED` or `PARTIAL_DISCHARGE`).

### 3.3 Four-Medium Separation & `DER-49` Scope Attribution

- **Observed Code & Plan Defect:** `der-49.json` carries `status_detail: "LEAN4_AND_RUST_VERIFIED"` and claims general cyclic/reversal invariance of `3x3` matrix products in `TrotterCharPoly.lean`, whereas `TrotterCharPoly.lean:5-15` explicitly states it does not build the response matrix or derive a characteristic polynomial (only `33` `rfl`/`decide` checks of `evalCleared`, `8M`, `4M-1`, and multiplicity tallies for `M=1,2,3`), while Rust `trotter_poly.rs` / `checks_g02` computes exact rational `G^{(2)}_{4,M}` for `M <= 8` and tests `r = 1/10`. Meanwhile, `der-52.json` binds `local_observation.rs` (`4` `rust_check`s lacking `receipt_path`) shared across `5` DAG IDs, `3,498` of `4,305` claims lack claim-specific atlas prose (`atlas_claim_map.yaml:16-17`), and `paper_from_dag_compiler.py:550-558` grants `ClaimStatus.FORMAL_LEAN4` solely if any `lean_decl` locator exists.
- **Round 2 Prescription:**
  1. Add `node_medium_binding_6nf(dag_id FK, medium_code FK, availability_code FK, artifact_sha256 FK, symbol_or_anchor, source_revision, proven_scope_summary, scope_bound_domain, correspondence_class_code FK, alignment_status_code FK, valid_during)` separating:
     - `medium_code ∈ {PROSE, MATH, LEAN, RUST_IMPL, RUST_CHECK, AGDA}` (never collapsing `Math` with `Prose`, nor `RUST_IMPL` with `RUST_CHECK`).
     - `availability_code ∈ {INDEXED_PRESENT, MISSING_SOURCE, AWAITING_INDEXING, NOT_APPLICABLE}`.
     - `correspondence_class_code ∈ {FORMALLY_CORRESPONDENT, LEAN_ANCHORED_COMPUTATIONAL_CHECK, ARITHMETIC_IDENTITY_CHECK_ONLY, BOUNDED_FINITE_MODEL_CHECK, EXPOSITION_ONLY}` (bringing `DagNodeV2.evidence_class` from `model.rs:364` into 6NF).
     - `alignment_status_code ∈ {MATCHED, MISMATCH, UNREVIEWED}`.
  2. Keep `DER-49` at `MISMATCH`/Yellow until its claim is rescoped to match Lean's `33` constant identities vs. Rust's `M <= 8` rational calculation (or general `3x3` theorems are mechanized in Lean). Fix `paper_from_dag_compiler.py:550-558` so `ClaimStatus.FORMAL_LEAN4` requires `alignment_status == MATCHED` and a valid Lean `Receipt`.

### 3.4 Multi-Claim External Attribution & Credit Preservation

- **Observed Code & Plan Defect:** `external_ingestion_pipeline.py:154-162, 221, 356-357` requires a non-empty `attach_to` target and keys both triage (`source_triage_registry.sql:9`) and `node_id` (`OWE-INGEST-{source_sha256[:8]}`) solely by whole-file `source_sha256`. This collides whenever one file yields multiple claims (e.g., `ravera_dfm_dossier.md:16-80` carries 9 theorems, 2 definitions, and 1 erratum; `atlas/external_lean_sources.md` cites multiple distinct theorems per licensed repo). Downstream, `paper_from_dag_compiler.py:945-951, 1140` falls back to `@misc{omega_codex_dag_v2}` and hardcodes `"creators": [{"name": "Omega Codex Automated Synthesis"}]`.
- **Round 2 Prescription:**
  1. Add seven 6NF attribution relvars in `plan_01` (Sagas 2, 4, 7): `external_work(work_id PK, canonical_title, work_kind)`, `external_work_edition_6nf(edition_id PK, work_id FK, scheme, identifier, uri, source_sha256, disclosure_tier_code, valid_during)`, `external_author_credit_6nf(work_id FK, author_ordinal, preferred_credit, public_or_private_ref, valid_during)`, `external_work_rights_6nf(edition_id FK, modality_code, spdx_or_policy, excerpt_permitted, export_permitted, valid_during)` (`modality_code ∈ {PROSE, CODE, DATA}`), `external_result_claim_6nf(ext_claim_id PK, edition_id FK, result_kind_code, anchor_label, page_or_section, equation_ref, line_span, claim_summary_if_permitted, local_status_code, valid_during)`, optional `external_claim_dag_link_6nf(ext_claim_id FK, dag_id FK, relation_code, valid_during)`, and `external_claim_contributor_6nf(ext_claim_id FK, contributor_ref, contributor_role_code, valid_during)`.
  2. Update `external_ingestion_pipeline.py` (optional `attach_to`, claim-level key `(edition_sha256, ext_claim_id)`, `excerpt_permitted`/`export_permitted` gate) and `paper_from_dag_compiler.py:945-951, 1140` (real BibTeX/Zenodo authors, roles, rights, and pinpoint anchors).

### 3.5 `Terms` Precision & Compiler Wildcard Bypass Fix

- **Observed Code & Plan Defect:** `paper_from_dag_compiler.py:803, 817` initializes `supplied: Set[str] = set(catalog_terms)` before checking `missing = [t for t in required_terms if t not in supplied]`, which silently passes **every** one of the `116` terms in `terms_catalog.json` even when no `supplies_terms` edge exists! Conversely, `gate.rs:562-617` (`TERMS_SUPPLIED`) checks only direct incoming `supplies_terms` edges, missing transitive `Terms` across `derives`/`extends_to` routes, while `_compute_transitive_holds_on` (`paper_from_dag_compiler.py:877-901`) pools `holds_on` across all incoming edges regardless of alternative routes. Additionally, `e26bf216_digest.md:269` wrote `"host axioms"` instead of `"host terms"`, and `plan_01:49,171` did not separate Lean kernel axioms (`propext`, `Quot.sound`) from between-party `Terms`.
- **Round 2 Prescription:**
  1. Remove `supplied = set(catalog_terms)` in `paper_from_dag_compiler.py:817`; compute `Terms(v, r)` per proof route from actual ancestor `supplies_terms` and `defines_terms` bindings.
  2. Add route-scoped transitive `Terms` validation in `gate.rs` and a `plan_02` Red negative control verifying un-supplied catalog terms fail closed.
  3. Enforce `AGENTS.md` `Terms` wording across all plan prose (`"host terms"`, open-ended `term_def` list, and explicit separation of Lean kernel axioms in `receipt_axiom` from domain `Terms` in `node_holds_term_6nf` / `route_holds_term_6nf`).

### 3.6 Claim Hygiene Corrections Across Round 1 Plans

1. Replace the overclaiming verb in the earlier Cogentic loop label (`implementation_plan.md:25,96`, `plan_01:79,85`) with `"Cogentic Propose–Verify–Ledger"`.
2. Narrow `"100% strict 1NF–6NF + Domain-Key (DKNF) zero-NULL PostgreSQL relvar schema"` (`plan_01:15`, `implementation_plan.md:24`) → `"1NF–6NF zero-NULL PostgreSQL relvar core with DKNF-style closed domain tables and declarative CHECK/EXCLUDE constraints"` (graph acyclicity, SHA-256 bindings, AND-OR route soundness, and GiST interval exclusions are multi-tuple/inter-relvar constraints).
3. Qualify `"automatically flips v_kwik_node_knowledge and v_long_rectangle_live Green → Yellow"` (`implementation_plan.md:198`) to state that the closure-hasher / ingest pass updates `artifact_closure_6nf` in PostgreSQL to trigger the transition.
4. Narrow `"unconditionally PERFECTED"` on the `942`-node core (`implementation_plan.md:23,199`, `plan_01:66`) by noting the `1,212` entering boundary edges and evaluating `strict-subgraph` over core-internal routes.

---

## 4. Track C — LLM Expert Token-Efficiency Architecture (`PBNF` + Tier-0/1/2 + Delta Edits)

### 4.1 Measured On-Disk Bloat & Existing Split-Brain Failures

Direct measurement across all `4,796` node shards, `11,216` edge shards, `25` `atlas/` files, `normal_forms/`, and `apps/` code paths at `c83fe2e6` exposed six concrete token-efficiency traps:

| Bloat / Failure Source | Measured Reality (`c83fe2e6`) | Impact on LLM Agents |
|---|---|---|
| **Top-level monoliths (`atlas/` + `dag/`)** | `25` `atlas/` files = **`45,238,614` B (`45.24 MB`, ~11.3M tok)** (`atlas_claim_ledger.md` `10.50 MB`, `atlas_claim_map.yaml` `7.12 MB`); `dag/derivation_dag.json` = **`16,915,881` B (`16.92 MB`)**; `atlas/archive/` = `8,357` files (`396.3 MB`). | Any unconstrained `read_file` or worker scan blows context windows immediately. |
| **`dag/v2/nodes/` inline bloat & outliers** | `4,796` files = **`18,598,180` B (`18.60 MB`)** (mean `3,878` B / `~970` tok; P99 `11,345` B). Outliers: **`OWE-3000`** = **`117,774` B** (`2,400` inline edges), **`OWE-01`** = **`106,473` B** (`2,225` inline edges), **`DER-9710`** = **`23,605` B** (`250+` inline theorem names), **`DER-263`** = `21,353` B. `subjects[]` consumes **`3.86 MB` (`20.8%`)** via repeated 64-char `statement_sha256` strings. | Reading or patching one hub edge copies `~26k–30k` tokens of edge IDs and destroys `plan_03` disjoint ownership on shared hubs (`OWE-01`, `DER-52`). |
| **`0 / 14,327` line spans & schema block** | **`0` of `14,327`** `ArtifactLocator` entries carry `line_start`/`line_end`. `dag_v2.schema.json:101-136` sets `"additionalProperties": false` on `LeanDeclLocator` and `RustCheckLocator`, **forbidding** `line_start`, `line_end`, `symbol`, and `theorem_spans`. | Workers solving gaps cannot slice `.lean`/`.rs` symbols and fall back to whole-file reads. |
| **`TBNF` naming collision** | `normal_forms/nf.representation.tbnf.yaml` and `normal_forms/nf.representation.tbnf.md:144-184` define **`TBNF`** as a **38-symbol wire-string grammar** (`a-z`, `0-9`, `<`, `>`), unrelated to LLM packet token budgets. | Calling LLM packet budgets `TBNF` in `implementation_plan.md:81,96` and `plan_01:86` invites schema/module collision. |
| **Split-brain `chat_api` packet builder** | `dag_v2_store_adapter.py:452-571` silently truncates `statement[:800]` and `supplier.statement[:400]` without `truncated` flags, grabs raw `incoming_edge_ids[:4]`, appends `term_defs` **after** the token-budget loop (`lines 526-553`), and runs `O(N)` scans per term. | Packets silently exceed `token_budget`, drop key premises, and hide missing source context. |
| **Full-store scans & full-node `ProposalV2` copies** | `ShardedDagV2ReadAdapter._load_unlocked()` and `FsStoreReader` (`store.rs:114-124`) scan all `16,012+` JSON files (`17.3k–24.4k+` post-Saga 3) per cold load or `verify_proposal` (`gate.rs:55`). `CreateEdgeProposalUseCase` clones whole `from_node`/`to_node` JSON (`106.5 KB` for `OWE-01`) into `ProposalV2.nodes`. | Single-node checks incur multi-second `scandir` I/O, and parallel proposals cause merge/concurrency collisions. |

### 4.2 Round 2 Token-Efficiency Architecture (`PBNF` + Tier-0/1/2 + `ProposalPatchV2`)

```mermaid
flowchart LR
    AGENT["LLM Worker or Codex Reviewer"] -->|"atlas packet --tier 1 --token-budget 3000"| PBNF["Unified PBNF Packet Engine"]
    AGENT -->|"atlas slice --symbol --max-lines 120"| SLICE["Bounded Source Slicer"]
    AGENT -->|"atlas mutate --patch --dry-run"| PATCH["ProposalPatchV2 Validator + base_etag 409"]

    PBNF --> CACHE["Layer 1: PG 6NF + Incremental SQLite FTS5/Adjacency Cache"]
    SLICE --> SPAN["codex_studio.artifact_symbol_span"]
    PATCH --> GATE["Layer 3: Scoped dag_v2_gate --scope-file"]
    CACHE --> SHARDS["Layer 2: Sharded dag/v2/ Compact JSON + Derived Hub Adjacency"]
    GATE --> SHARDS
```

1. **Rename `TBNF` (Packet Usage) → `PBNF` (*Packet Budget Normal Form*) & Unify Builders:**
   - Reserve `TBNF` (`nf.representation.tbnf.yaml`) strictly for its 38-symbol wire grammar.
   - Define `nf.representation.pbnf` (`PBNF`) unifying `omega_memory.py` (`packet_assembler.py`) and `apps/codex_studio` (`/api/v1/llm/packets/*`), removing `chat_api`'s split-brain builder.
   - Enforce four invariants in code and `Hypothesis` tests: (a) `estimated_tokens_used = packet_wire_size(final_serialized_json)` includes `included_term_definitions`, `included_bridges`, `omitted_by_budget`, and metadata; (b) `estimated_tokens_used <= token_budget` (default `3,000`, slice cap `4,000` per `AGENTS.md`, batch ceiling `16,000`, else `Refusal(INSUFFICIENT_PACKET_BUDGET)`); (c) zero silent `[:800]` slicing (`truncated: true`, `full_chars`, `fetch_handle`); (d) exact partition accounting (`included_ids ∪ omitted_ids == candidate_cone`).

2. **Three-Tier Progressive Disclosure Manifests (`300–3,000` Tokens/Task):**

   | Tier | Budget / Node | Exact Payload Contents | Primary Callers |
   |---|---:|---|---|
   | **Tier-0 (Index Card)** | **60–110 tok** | `id`, `title` (`<= 120` chars), `bucket`, `status_detail`, `gate_status`, `readiness_color`, `stage_key`, `holds_on` (IDs only), `edge_counts: {in_ded, in_mot, out_ded, out_mot}`, `media_flags: {prose, math, lean, rust, receipt}`, `attribution_kind`, `node_etag` (`sha256[:16]`). | Hybrid search hits, `work-queue`, neighbor pagination, `omitted_by_budget`. |
   | **Tier-1 (Working Slice Card)** | **250–450 tok** | Tier-0 + `statement` (`<= 1,000` chars or `truncated: true` + handle), `defines_terms`, `kwio_deficits[]`, top-`k` (`<= 6`) proof-route edges (`route_id`, `premise_group_id`, `from_id`, `to_id`, `kind`, `gate_status`), `"Why Here"` `transition_bridge` summary (`<= 200` chars + price IDs), deduplicated `holds_on_terms` (`<= 160` chars/term), primary `ArtifactLocator` **span pointers** (`path`, `line_start`, `line_end`, `symbol`, `sha256`, `theorems[:8]` + `theorems_total`), `next_fetch_handles`. | Default for `atlas packet` / `POST /api/v1/llm/packets/build`, gap-solving prompts, `plan_03` workers. |
   | **Tier-2 (On-Demand Deep Slice)** | **Bounded per query** | Never bundled in multi-node packets. Fetched explicitly via handle: full `statement`/`Math` passage; paginated `neighbors` (`limit <= 30`, `cursor`, `dir`, `kind`, `route_id`); full `EdgeTermsDoc` + external attribution/rights; `node_proof_edition` (`COMPACT_FORMAL` preferred over `RAW_FORMAL`); `atlas slice` (`<= 120` lines/call); `taxonomy_review` / `legacy_source_record`. | Single-node verification, rebuttal witnesses, UI Workbench tabs. |

3. **First-Class Line/Symbol-Span Pointers & Theorem Caps:**
   - Extend `LeanDeclLocator` and `RustCheckLocator` in `dag_v2.schema.json`, `dag_v2.py`, and `checks_g03/model.rs` to permit optional `line_start`, `line_end`, `symbol`, and `theorem_spans: [{name, line_start, line_end}]`.
   - Cap inline `theorems[]` in Tier-1 to `theorems[:8]` + `theorems_total` (preventing `DER-9710`'s `250+` theorem names from consuming ~1,800 tokens).
   - Add 6NF zero-`NULL` relvar `codex_studio.artifact_symbol_span(artifact_id, symbol_name, symbol_kind, start_line, end_line, symbol_sha256, valid_during)` populated deterministically in Sprint 2.3.
   - Enforce `max_lines = 120` on `atlas slice` and `/api/v1/llm/slice` (returning `Refusal(SLICE_TOO_LARGE)` or cursor if exceeded).

4. **Typed `ProposalPatchV2`, `base_etag` (`409`), `--dry-run` & Hub Adjacency Decoupling:**
   - Replace full-node JSON replacements in `CreateNodeProposalUseCase` and `CreateEdgeProposalUseCase` with a closed domain `PatchOp` union (`set_statement`, `upsert_locator`, `remove_locator`, `set_claim_alignment`, `record_discrepancy`, `set_attribution`, `add_edge`, `remove_edge`, `attach_terms_doc`, `record_discharge`, `upsert_transition_bridge`). Edge ops modify **only** edge shards and `terms_docs/`, with zero endpoint node rewrites.
   - Bind every `ProposalPatchV2` to `(snapshot_revision, target_id, base_etag)` and fail closed with HTTP `409 OPTIMISTIC_CONCURRENCY_MISMATCH` on stale ETags.
   - Support `--dry-run` (`atlas mutate --patch p.json --dry-run` / `POST /api/v1/llm/proposals/patch?dry_run=true`) returning a compact unified diff + scoped `GateReceipt` (`~200–400` tok).
   - Decouple hub edge-ID arrays (`OWE-01` `106.5 KB`, `OWE-3000` `117.8 KB`) into derived read-only `dag/v2/indexes/adjacency/<hh>/<node>.json` regenerated by `dag_v2_gate --sync-index` (via expand-contract schema `2.1.0`), deduplicate `subjects[].statement_sha256` when identical to the node's top-level `statement_sha256`, and keep `taxonomy_review` in Tier-2.

5. **3-Layer Storage Topology & Scoped `dag_v2_gate`:**
   - **Layer 1 (Runtime Hot Path):** `codex_studio` PostgreSQL (6NF + `GIN` + `pgvector`) + incremental local SQLite FTS5/adjacency cache (`omega_memory.sqlite3`) keyed by `git_blob_sha` for O(changed files) updates (`< 50 ms` queries).
   - **Layer 2 (Git-Friendly Source):** Sharded `dag/v2/nodes/<hh>/`, `edges/<hh>/`, and `terms_docs/<hh>/` with an index manifest so single-node lookups never `scandir` `24,400+` files.
   - **Layer 3 (Scoped Rust Gate):** Add `dag_v2_gate --scope-file <changed_paths.txt>` in `checks_g03` so `--target-node` and `--proposal` read only the target node, its proof routes, suppliers, and adjacency index instead of full `load_store()`.

6. **Canonical CLI & `/api/v1/llm/*` Affordances:**

   | Operation | CLI (`omega_memory.py` / `codex-studio`) | FastAPI (`/api/v1/llm/*`) | Bounded Output |
   |---|---|---|---|
   | **Task Packet** | `atlas packet "DER-49" --tier 1 --token-budget 3000` | `POST /api/v1/llm/packets/build` | `<= token_budget` (`PBNF`) |
   | **Tiered Node Read** | `atlas node DER-52 --tier 0\|1\|2 --media prose,lean` | `GET /api/v1/llm/nodes/{id}?tier=1&media=prose,lean` | Tier-0 `~100` tok; Tier-1 `~400` tok |
   | **Paginated Neighbors** | `atlas neighbors OWE-01 --dir out --kind derives --limit 20 --cursor 0` | `GET /api/v1/llm/nodes/{id}/neighbors?dir=out&kind=derives&limit=20` | `20` Tier-0 items + `next_cursor` |
   | **Symbol Source Slice** | `atlas slice lean4/.../LocalCompatibility.lean --symbol three_window_frustrated_parity_obstruction --max-lines 120` | `GET /api/v1/llm/slice?path=...&symbol=...&max_lines=120` | `<= 120` lines + `blob_sha256` |
   | **Dry-Run Delta Patch** | `atlas mutate --patch patch.json --dry-run` | `POST /api/v1/llm/proposals/patch?dry_run=true` | Unified diff + `GateReceipt` |
   | **Scoped Gate Verify** | `atlas validate --target-node DER-49 --mode strict --json` | `POST /api/v1/llm/proposals/{id}/verify` | Compact `GateReceipt` (`<= 500` tok) |

7. **Mandatory Rules for `plan_03` (Swarm) and `plan_04` (Codex Review):**
   - **`plan_03`:** Require all Tier 1 builders and Tier 2 Gemini Flash workers to query `atlas packet --tier 1` / `atlas slice --max-lines 120` (prohibiting direct reads of `derivation_dag.json`, `atlas_claim_ledger.md`, `atlas_claim_map.yaml`, or `dag_heatmap_review.html`), submit `ProposalPatchV2` deltas with `base_etag`, and log `prompt_tokens`, `completion_tokens`, `cache_hit_tokens`, and `pbnf_omitted_count` in ARTEMIS telemetry.
   - **`plan_04`:** Enforce a `<= 24,000`-token `PBNF` budget in `tools/codex_review_packet.py`, replacing repetitive bulk diffs (`terms_docs/`, `taxonomy/`, `ingest/`) with `(file_count, total_bytes, merkle_sha256, schema_gate_receipt, 2-sample diffs)` + explicit `omitted_files` manifest, and bounding command logs to exit code + summary + last `60` lines on failure.

---

## 5. Claim Hygiene Summary

1. **What this document supports:** Source-checked verification of all quantitative and structural claims from Review Round 1 at `c83fe2e6c4dbadbc95f64f297d5935e5c7c58e3e`, seven concrete Round 1 cross-plan/schema/code discrepancies, six mathematical/epistemological gate and relvar requirements (AND-OR proof routes, explicit obligation closure, four-medium separation, multi-claim external attribution, route-scoped `Terms`, and claim-hygiene narrowing), and measured byte/span/packet-builder diagnostics motivating the `PBNF` + Tier-0/1/2 + `ProposalPatchV2` architecture.
2. **What it does not support:** No repository code, Lean proofs, SQL migrations, or DAG files were modified or compiled during this read-only audit; actual BPE tokenizer counts (GPT-6.2 / Gemini) may vary by ~±15% from `bytes / 4` estimates; and runtime PostgreSQL/Rust latency improvements remain design targets until benchmarked in Sagas 1–4.
3. **Narrowest defensible claim:** At `c83fe2e6`, Review Round 1's repository counts match disk, while integrating Tracks A, B, and C into Review Round 2 (`implementation_plan.md`, `plan_01`–`plan_04`) is necessary before implementation starts so the schema, Rust/Python gates, swarm workers, and Codex review packets enforce AND-OR proof routes, explicit obligation closure, per-medium scope boundaries, multi-claim attribution, route-scoped `Terms`, and bounded LLM token budgets without silent bypasses.
4. **Next test needed:** Apply all Round 2 updates across `implementation_plan.md` and `plan_01`–`plan_04`, run an automated verification pass (valid `file:///` links, `0` forbidden hype words, `AGENTS.md` `Terms` compliance, clean Mermaid diagrams, KaTeX/`$` safety, schema parity, and `git status --short` clean), and execute Wave 1 Red tracer-bullet tests upon Architect sign-off.
