# Plan 01 — Sagas, Strict 6NF Schema Blueprint, LLM `PBNF` Architecture & Research Intake Integration (Review Round 2)

**AuthorityEffect:** `None` (Engineering and research planning specification; modifies zero repository files.)  
**Baseline Commit:** `c83fe2e6c4dbadbc95f64f297d5935e5c7c58e3e` (`origin/main`)  
**Integrated Conversation:** [codex_studio architecture design](conversation://e26bf216-107f-4443-820f-1786999e12d1)  
**Parent Plan:** [implementation_plan.md](file:///C:/Users/a343o/.gemini/antigravity/brain/f26809f8-ab89-47c4-b8d6-cc9d82b15ee1/implementation_plan.md) · **Round 1 Critique & LLM Spec:** [plan_05_review_round1_critique_and_llm_ergonomics.md](file:///C:/Users/a343o/.gemini/antigravity/brain/f26809f8-ab89-47c4-b8d6-cc9d82b15ee1/plan_05_review_round1_critique_and_llm_ergonomics.md)

---

## 1. Unified Architectural Thesis

This program unifies three previously separate streams on top of merged PR #581 (`dag/v2/`):

1. **DAG v2 Structural Perfection (`dag/v2/`, `checks_g03`, `dag/taxonomy/`):** Close the `11,216` `LEGACY_UNATTESTED` edge gap, wire `dag_v2_gate` and v1/v2 parity into CircleCI, repair `DER-04` / `TFQ-0003` / `VULN-01` / `VULN-03` / `VULN-06` / `VULN-07`, certify only `942`-core nodes supported by a complete AND-route wholly inside the core (exposing the `1,212` entering boundary edges), populate federated locators (`postgres_pgvector`, `vector_store`, `git_blob`, `external_uri`) with line/symbol spans, and classify the unregistered repository estate.
2. **`apps/codex_studio/` Consolidation & Token-Efficient LLM Ergonomics (`e26bf216` + Round 2):** Unite `apps/codex_reader`, `apps/codex_search`, and `apps/codex_papers` (keeping `apps/codex_omega_one` standalone and preserving legacy entrypoints) behind one Clean Architecture + DDD + canonical Railway-Oriented Programming (`Result` / `Ok` / `Err` / `Refusal`) FastAPI + SQLAlchemy 2.0 application backed by a **1NF–6NF zero-`NULL` relvar core with DKNF-style closed domain tables and declarative CHECK/EXCLUDE constraints**, AND-OR proof routes, obligation closures, four-medium separation, multi-claim external attribution, transitive Lean/Rust `closure_sha256` staleness detection, live **KWIK / KWIO** views, doubly-linked **"Why Here" transition bridges**, a unified **`PBNF` (*Packet Budget Normal Form*)** Tier-0/1/2 + `ProposalPatchV2` LLM interface (`300–3,000` tokens/task), and the **Big-Screen TV Long Rectangle** UI covering the 25 loose files in the [atlas inventory and reader requirements](file:///C:/Users/a343o/.gemini/antigravity/brain/f26809f8-ab89-47c4-b8d6-cc9d82b15ee1/implementation_plan.md#atlas-preservation-and-the-first-reader-release).
3. **November 26, 2026 Research Intake:**
   - **Priority 1 (`DAG architecture and verification`)** is woven directly into active Sagas 1, 2, 3, 4, 5, and 6 (Cogentic propose–verify–ledger & competing verifiers, Riemann Hypothesis multi-checker certification / proof-compression editions / dependency treemap, OpenAI `math/history.md` monotone Horn / AND-OR retraction-cascade propagation, and Matt Pocock agent skills).
   - **Priorities 2–4** enter strictly under the **Accumulating Research ≠ Accumulating Knowledge** policy as `RESEARCH_CATALOG_ONLY` records (`AuthorityEffect: None`) in Saga 7.

---

## 2. Detailed Saga & Sprint Breakdown (7 Sagas · 21 Sprints · 31 PRs)

### Saga 1 — DAG v2 CI Hardening, Known Defects & AND-OR Retraction Cascade (`4 PRs`)
*Focus: Lock down drift, repair cataloged graph/script vulnerabilities, and add monotone Horn / AND-OR fixed-point retraction cascades and route-scoped `Terms` checks to `dag_v2_gate`.*

- **Sprint 1.1 — CI Drift Fence & Baseline Gate Receipt (`PR #1`):**
  - Wire `dag_v2_gate --mode migrated-baseline`, `dag/v2/tools/test_migrate_v1_to_v2.py`, `apps/codex_papers/tests/test_dag_compiler_and_ingest.py`, and `apps/codex_search/atlas/tests/test_dag_v2_persistence.py` into [.circleci/config.yml](file:///C:/Users/a343o/.gemini/antigravity/worktrees/omega_codex/redesign_research_dag/.circleci/config.yml) and [.circleci/test-suites.yml](file:///C:/Users/a343o/.gemini/antigravity/worktrees/omega_codex/redesign_research_dag/.circleci/test-suites.yml).
  - Add `dag/v2/tools/check_v1_v2_parity.py` enforcing SHA-256 parity between `dag/derivation_dag.json` and `dag/v2/manifest.json` (`migrated_from_v1_sha256`), and commit the baseline `GateReceipt` into `dag/v2/receipts/gates/`.
- **Sprint 1.2 — Sovereign Rust Gate Hardening: Route-Scoped `Terms`, Bridge Debt & AND-OR Retraction (`PR #2`):**
  - Extend `code/rust/src/checks/checks_g03/src/dag_v2/gate.rs` with three deterministic checks:
    1. **Route-scoped transitive `Terms` & bridge-debt propagation (`VULN-06`):** Evaluate `premise_group_ids` (`model.rs:408-409`) as conjunctive AND-premises within each route rather than ignoring them in `ACYCLIC_DEDUCTIVE` and `TERMS_SUPPLIED`. Compute `Terms(v, r)` strictly along route `r`'s ancestor cone from actual `supplies_terms` edges (distinct from Lean kernel axioms), flagging any node marked unconditionally `APPROVED`/`PERFECTED` whose active route relies on an unclosed `OWED` bridge or un-supplied `Terms`.
    2. **Disconnected bridge obligation audit (`VULN-07`):** Report outgoing edge counts by kind and flag unresolved bridge requirements. `OWE-05` and `OWE-06` have no outgoing edges. `OWE-10` has two `motivates_bridge` edges and zero deductive outgoing edges. Identify the expected consumer or record a terminal question.
    3. **Monotone Horn / AND-OR Fixed-Point Retraction Cascade (Priority 1 — OpenAI `math/history.md` pattern):** Persist retraction state in `codex_studio.node_retraction_6nf(dag_id, retraction_state_code, retracted_by_event_id, reason_summary, valid_during)` (`ACTIVE | RETRACTED | STALE_UPSTREAM_RETRACTION`) and replace flat BFS retraction with a **monotone Horn / AND-OR fixed-point pass**: `retract(u)` invalidates every `proof_route_6nf` `r` where `u` is a conjunctive premise in `proof_route_premise_6nf(r)`, and downstream node `v` transitions to `STALE_UPSTREAM_RETRACTION` if and only if `supported_routes(v) == empty` (leaving `v` supported when an alternative OR-route remains intact, and leaving reading/motivation neighbors unaffected). Include a negative-control fixture modeled on OpenAI `history.md` trace-cancellation sign-error withdrawals.
- **Sprint 1.3 — Known Audit Defects & Claim-Mismatch Cleanup (`PR #3`, `PR #4`):**
  - **PR #3 (`VULN-01` & `VULN-03`):** `2_mark_checks.py` (`14` `assert`s + `1` `raise`), `4_frozen_checks.py` (`11` `assert`s), and `5_forcing_checks.py` (`20` `assert`s) in `dag/derivations/01_pregenesis/der_19/evidence/minimal_chain/` already contain assertions on `c83fe2e6`; the real remediation is wiring them into CI execution, replacing `assert` statements vulnerable to `python -O` silent stripping with explicit fail-closed `if not ...: raise SystemExit(1)` checks, and verifying full `soundness_holds`/exit-code coverage. For `VULN-03` (`DER-49`), record the four-medium scope mismatch in `node_medium_binding_6nf`: `lean4/WitnessedDifference/TrotterCharPoly.lean` (`33` `rfl`/`decide` theorems checking `evalCleared`, `8M`, `4M-1` at `M = 1, 2, 3`) and `code/rust/src/wdp_quantum_supplements/trotter_poly.rs` (`G^{(2)}_{4,M}` for `M <= 8` and `r = 1/10`), while noting the historical `code/python/src/wdp/...` path is absent on disk; keep `DER-49` **`MISMATCH` / Yellow** until its claim prose is rescoped to match Lean and Rust or general `3x3` theorems are mechanized in Lean.
  - **PR #4 (Claim Alignment Mismatches):** Reconcile the two recorded `MISMATCH` nodes (`DER-04` and `TFQ-0003` in [tripartite_correspondence_audit.md](file:///C:/Users/a343o/.gemini/antigravity/worktrees/omega_codex/redesign_research_dag/dag/tripartite_correspondence_audit.md)) against their Lean theorems, regenerate v1/v2 parity artifacts, and verify zero regression.

---

### Saga 2 — 1NF–6NF Zero-NULL PostgreSQL Core (`apps/codex_studio`), Hypergraph Relvars & Closure Hashing (`5 PRs`)
*Focus: Implement conversation `e26bf216`'s Codd/Boyce/Date/Darwen/Fagin/Lorentzos relational core extended with Round 2 AND-OR proof routes, obligation closures, four-medium bindings, multi-claim external attribution, symbol spans, zero `NULL`s, transitive `closure_sha256`, and live KWIK/KWIO views.*

- **Sprint 2.1 — Pure Domain Sink, Canonical ROP & Clean-Arch Fitness Gate (`PR #5`):**
  - Create `apps/codex_studio/backend/domain/` with zero external/framework imports: canonical ROP (`Result`, `Ok`, `Err`, `Refusal` conforming to `RRNF`), exact-type Value Objects (`DerivationNodeId`, `Terms`, `ProofRoute`, `ObligationClosure`, `MediumBinding`, `TransitionBridge`, `ClosureHash`, `ReadinessColor`, `ProofEdition`, `PbnfPacket`, `ProposalPatchV2`, `AuditFinding`), domain ports (`typing.Protocol`), and an AST fitness test (`tests/architecture/test_clean_arch_boundaries.py`) blocking outer-layer imports.
- **Sprint 2.2 — Alembic Migration `0001`: 1NF–6NF Zero-NULL Relvar Core + Partitioning (`PR #6`, `PR #7`):**
  - **PR #6 (DDL + Zero-NULL Gate):** Implement schema `codex_studio` with SQLAlchemy 2.0 + Alembic:
    - **100% `NOT NULL` across every base column** (enforced by automated `information_schema.columns` CI gate rejecting `is_nullable = 'YES'`).
    - **Zero PostgreSQL `ARRAY` columns (`TEXT[]`)**: every multi-valued fact (`holds_on`, `defines_terms`, `subjects`, `axioms`, `theorems`, `stay_terms`, `advance_terms`, `priced_steps`, `premise_group_ids`, `author_credits`) is an atomic 4NF/5NF/6NF join relvar.
    - **Zero `NULL` temporal bounds**: `valid_during TSTZRANGE` uses `'infinity'::timestamptz` with `CHECK (NOT isempty(valid_during) AND lower_inc(valid_during) AND NOT upper_inc(valid_during) AND lower(valid_during) < upper(valid_during))` and `EXCLUDE USING gist (entity_id WITH =, valid_during WITH &&)`.
    - **DKNF-Style Closed Domain Relvars + Composite Foreign Keys (zero triggers in Sprint 2.2):**
      - `status_detail_domain(bucket_code, status_detail_code, base_color_code)`
      - `edge_kind_domain(edge_kind, is_deductive)` enumerating all 5 `EdgeKind`s: `('derives', TRUE)`, `('supplies_terms', TRUE)`, `('extends_to', TRUE)`, `('discharges', TRUE)`, `('motivates_bridge', FALSE)`
      - `paper_type_domain(paper_type)` enumerating `('research', 'internal', 'monograph', 'external_blueprint', 'external_research_intake')`
      - `discharge_scope_domain(discharge_scope_code)` enumerating `('FULL', 'PARTIAL', 'CONDITIONAL', 'REFUTED_BY_COUNTERMODEL', 'NOT_NEEDED_WITH_WITNESS', 'LEGACY_PROSE_ONLY')`
      - `medium_code_domain` (`PROSE | MATH | LEAN | RUST_IMPL | RUST_CHECK | AGDA`), `availability_domain` (`INDEXED_PRESENT | MISSING_SOURCE | AWAITING_INDEXING | NOT_APPLICABLE`), `correspondence_class_domain` (`FORMALLY_CORRESPONDENT | LEAN_ANCHORED_COMPUTATIONAL_CHECK | ARITHMETIC_IDENTITY_CHECK_ONLY | BOUNDED_FINITE_MODEL_CHECK | EXPOSITION_ONLY`), `alignment_status_domain` (`MATCHED | MISMATCH | UNREVIEWED`)
      - `artifact_kind_domain`, `host_kind_domain`, `verifier_kernel_domain`, `observer_domain` (`7NF` observer tagging)
    - **Round 2 Mathematical & Attribution 6NF Relvars:**
      - *AND-OR Proof-Route Hypergraph & Non-Deductive Separation:* `proof_route_6nf`, `proof_route_premise_6nf`, `proof_route_evidence_6nf`, `route_holds_term_6nf`, plus disjoint non-deductive relvars `transition_bridge_6nf` (editorial Why-Here), `motivation_edge_6nf` (`motivates_bridge`), `citation_import_edge_6nf` (`cites | imports_conditional | adapts | reproduces | refutes`), `reading_order_edge_6nf` (`RECORD_PARENT`), and `node_retraction_6nf` (SCD-2 retraction state & cascade parent).
      - *Obligation Closure & Countermodels:* `obligation_closure_6nf` and `node_obstruction_countermodel_6nf` (requiring an `APPROVED` `discharges` edge + `FULL` closure + valid `Receipt` for `Green`; blocking `Green` for the `1,279` legacy prose-only discharges such as `OWE-3665`, which render Yellow/Orange as `LEGACY_PROSE_DISCHARGED` or `PARTIAL_DISCHARGE`).
      - *Four-Medium Separation:* `node_medium_binding_6nf` keeping `PROSE`, `MATH`, `LEAN`, `RUST_IMPL`, `RUST_CHECK`, and `AGDA` distinct and carrying `proven_scope_summary`, `scope_bound_domain`, `correspondence_class_code`, and `alignment_status_code`.
      - *Multi-Claim External Attribution:* `external_work`, `external_work_edition_6nf`, `external_author_credit_6nf`, `external_work_rights_6nf` (`PROSE | CODE | DATA`), `external_result_claim_6nf`, `external_claim_dag_link_6nf`, and `external_claim_contributor_6nf`.
      - *Line/Symbol Spans & Rollups:* `artifact_symbol_span(artifact_id, symbol_name, valid_during, symbol_kind, start_line, end_line, symbol_sha256)` and `stage_readiness_rollup`.
    - **Hot/Cold & Range Partitioning (Explicit Composite PKs & `Terms` vs. Kernel Axioms):** Generated `is_current` hot-index partitioning on high-churn 6NF temporal tables; monthly `PARTITION BY RANGE (checked_at)` on append-only `receipt` (composite PK `(receipt_sha256, checked_at)`), `receipt_artifact_binding`, `receipt_axiom` (storing **Lean kernel axioms** such as `propext` and `Quot.sound` — explicitly separate from between-party domain **`Terms`** stored in `node_holds_term_6nf` / `route_holds_term_6nf` / `term_def`, which stays open per `AGENTS.md`), `receipt_theorem`, and `loss_ledger_event` (`CertF`, `LLF`, `TMNF`).
    - **Isolated FTS & Vector Tables:** `GIN` `tsvector` on `node_title_6nf` / `node_statement_6nf` and `jsonb_path_ops` on `paper_body_json_6nf` (plus `packet_pbnf_jsonb` packet telemetry); `pgvector` HNSW on `node_embedding_6nf` / `paper_embedding_6nf`.
    - **Optional-fact 6NF Presence Tables:** `snapshot_parent`, `stage_parent_6nf`, `artifact_local_path_6nf`, `artifact_cloud_uri_6nf`, `artifact_head_excerpt_6nf`.
  - **PR #7 (KWIK / KWIO / Long Rectangle Views & `AS OF` Time-Travel):** Create indexed SQL views and `MATERIALIZED VIEW`s (`REFRESH CONCURRENTLY`): `v_artifact_receipt_freshness` (`FNF`), `v_kwik_node_knowledge` (`ANF` + `EQNF`, gating `Green` on `alignment_status='MATCHED'` and `FULL` closure), `v_kwio_node_obligations`, `v_kwio_llm_gap_queue`, `v_long_rectangle_live` / `stage_readiness_rollup`, and `kwik_kwio_as_of(TIMESTAMPTZ)`.
- **Sprint 2.3 — Transitive Lean/Rust Closure Hasher, Symbol-Span Extractor & 3-Layer Ingest (`PR #8`, `PR #9`):**
  - **PR #8 (Closure Hasher & Symbol Spans):** Deterministic Merkle closure hasher computing `closure_sha256` across Lean `import` DAGs (`lean4/` + `lean-toolchain` + `lakefile.toml`) and Rust crate/module graphs (`code/rust/` + `Cargo.lock`), storing `artifact_dep_edge` and `artifact_closure_6nf` plus extracting `artifact_symbol_span` (`line_start`, `line_end`, `symbol`, `theorem_spans`) so any upstream edit flags downstream receipts `STALE_DEPENDENCY_CHANGED` (Green → Yellow) once the closure-hasher / ingest sync step runs.
  - **PR #9 (Unified Idempotent Ingest CLI & 3-Layer Cache):** Ingest all `4,796` `dag/v2` nodes, `11,216` edges, `dag/codex_spine.json`, `dag/taxonomy/*`, and all `25` `atlas/` files into `codex_studio` with idempotent SCD-2 diffing, plus populate the local incremental `git_blob_sha` SQLite FTS5/adjacency cache (`omega_memory.sqlite3`, `< 50 ms` point queries) and derived hub adjacency index (`dag/v2/indexes/adjacency/<hh>/<node>.json`).

---

### Saga 3 — Deterministic `EdgeTermsDoc` Attestation, "Why Here" Bridges, RH Proof-Architecture & Estate Closure (`5 PRs`)
*Focus: Convert `LEGACY_UNATTESTED` core edges with complete in-core AND-routes to verified `EdgeTermsDoc` records, separate editorial bridges and reading order from deductive routes, adopt Riemann Hypothesis independent-checker & proof-edition models, and close the unregistered estate inventory.*

- **Sprint 3.1 — Deterministic `EdgeTermsDoc` Attester for Perfected Core (`PR #10`, `PR #11`):**
  - **PR #10 (Attester Tool + Tests):** Build `dag/v2/tools/attest_perfected_edges.py` reading `dag/tripartite_correspondence_audit.json` + existing Lean SHA-256 receipts + Rust checks to emit canonical `EdgeTermsDoc` files (`dag/v2/terms_docs/<hh>/`) for deductive edges wholly inside the `942`-node `PERFECTED` core (with exact `doc_sha256`, `rule_ids`, `terms_applied`, `witness_locators`). Edges crossing the `1,212` entering boundary (`supplies_terms: 1,133`, `derives: 62`, `extends_to: 17`) or lacking verified `node_medium_binding_6nf` / `obligation_closure_6nf` stay honestly `LEGACY_UNATTESTED` (zero rubber-stamping!).
  - **PR #11 (Attested Subgraph Commit + Strict Subgraph Gate):** Run the attester on the perfected core, extend `dag_v2_gate` with `--mode strict-subgraph` certifying **only** `942`-core nodes that have at least one complete AND-route wholly inside the `PERFECTED` core (explicitly reporting boundary-dependent nodes, blocking `Green` for `1,279` legacy prose-only discharges / `OWE-3665` and `DER-49` `MISMATCH`, and reporting whole-DAG coverage), and commit the generated `terms_docs/` + `GateReceipt` (scoped via `--scope-file`).
- **Sprint 3.2 — Doubly-Linked "Why Here" Bridges & RH Multi-Checker / Compression Editions (`PR #12`, `PR #13`):**
  - **PR #12 ("Why Here" Bridge & Reading-Order Seeder):** Link an editorial transition (`transition_bridge_6nf`) or TFQ reading-order link (`reading_order_edge_6nf` / `RECORD_PARENT`) to a separately attested `proof_route_6nf` only when evidence supports that link. Populate `bridge_stay_term_6nf`, `bridge_advance_term_6nf`, and `bridge_priced_step_6nf` from `atlas/reconstruction_steps.tsv` and the four rung TSVs (`floor`, `distinction`, `succession`, `information`), flagging unauthored seams as `AUTO_SKELETON_GAP`.
  - **PR #13 (Priority 1 — RH Proof Architecture Extension):** Add/wire `receipt_secondary_checker_6nf` (independent multi-kernel verification and statement-equivalence comparator runs separate from primary compiler receipts) and `node_proof_edition_6nf` (`RAW_FORMAL` / `COMPACT_FORMAL` / `HUMAN_RECONSTRUCTION` linked to the same `statement_sha256`), explicitly separating *machine verification* from *human intelligibility*.
- **Sprint 3.3 — Estate Classification, Taxonomy Refresh & On-Paper Depth-2 Projection (`PR #14`):**
  - Refresh `dag/taxonomy/summary.json` and `dag/taxonomy/inventory_comparison.json` to current `HEAD`.
  - Classify every unreferenced file across `lean4/` (`2,654`), `code/rust/` (`4,569`), `dag/derivations/` (`9,027`), `atlas/archive/` (`8,322`), `experiments/` (`1,967`), `education/` (`2,564`), and `normal_forms/` (`369`) into explicit tracked dispositions, resolve the `33` `atlas_relocations.tsv` pointers, and project `e26bf216`'s max-depth-2 `s01..s11+` + `x_rails` taxonomy virtually in `codex_studio`.

---

### Saga 4 — Unified FastAPI Mid-Tier, Cogentic Propose–Verify–Ledger Gap Engine, `PBNF` & Federated Locators (`5 PRs`)
*Focus: Replace the `1,112`-line stdlib server with FastAPI + SQLAlchemy 2.0, unify `omega_memory.py` and `chat_api` under `PBNF` Tier-0/1/2 + `ProposalPatchV2`, wire Cogentic's competing-agent + auditor + persistent-ledger loop into `/api/v1/llm/*`, and fix compiler/ingest attribution & `Terms` bugs.*

- **Sprint 4.1 — FastAPI Composition Root, SQLAlchemy Unit-of-Work & Unified `PBNF` Read APIs (`PR #15`):**
  - Stand up `apps/codex_studio/backend/entrypoints/api.py` (FastAPI + typed Pydantic v2 DTOs mapped strictly from ROP `Result`/`Refusal`, zero raw `Exception` leaks) replacing the **`1,112`-line** `apps/codex_reader/chat_api/entrypoints/server.py` and serving `/api/v1/ui/rectangle`, `/api/v1/ui/nodes/{id}`, `/api/v1/ui/walls`, `/api/v1/ui/atlas`, `/api/v1/ui/provenance`, `/api/v1/ui/external-sources`, `/api/v1/search/hybrid`, and `/api/v1/chat/stream` (SSE).
  - Unify `apps/codex_search/atlas/domain/services/packet_assembler.py` (`omega_memory.py`) and `apps/codex_reader/chat_api/infrastructure/dag_v2_store_adapter.py:452-571` (`build_context_packet`) into one **`PBNF`** engine: fix `term_defs` appended after the budget loop, eliminate silent `[:800]`/`[:400]` truncation (require `truncated: true`, `full_chars`, and `fetch_handle`), and serve via local key / Supabase JWT + thin legacy CLI shims.
- **Sprint 4.2 — Cogentic Propose–Verify–Ledger LLM Engine, `PBNF` Tier-0/1/2 & `ProposalPatchV2` (`PR #16`, `PR #17`):**
  - **PR #16 (`PBNF` Endpoints, Line Spans & `ProposalPatchV2`):** Implement the 6 exact CLI (`omega_memory.py` / `codex-studio`) and `/api/v1/llm/*` endpoints (`packet`, `node`, `neighbors`, `slice`, `mutate --patch --dry-run`, `validate`) specified in Section 4 below:
    - Enforce **Tier-0 (`60–110` tok) / Tier-1 (`250–450` tok) / Tier-2 (on-demand)** progressive disclosure targeting `300–3,000` tokens/task (`AGENTS.md` `3,000` default, `4,000` max slice) and `<= 120` lines per `atlas slice`.
    - Extend `dag_v2.schema.json` (`LeanDeclLocator`, `RustCheckLocator`), `dag_v2.py`, and `checks_g03/model.rs` with `line_start`, `line_end`, `symbol`, and `theorem_spans`; cap Tier-1 `theorems[:8]` + `theorems_total` (`DER-9710` `250+` theorem mitigation).
    - Replace full-node JSON copies in `CreateNodeProposalUseCase` / `CreateEdgeProposalUseCase` with **`ProposalPatchV2` + `base_etag` (`409` on stale etag) + `--dry-run`**, decouple hub edge arrays (`OWE-01` `106.5 KB`, `OWE-3000` `117.8 KB`) into derived adjacency indexes, deduplicate `subjects[].statement_sha256`, and add `dag_v2_gate --scope-file`.
  - **PR #17 (Priority 1 — Cogentic Multi-Agent Ledger & Auditor Mechanics):** Add:
    1. **Comparative / Side-by-Side Verifier Stage** (evaluating multiple candidate `ProposalPatchV2` submissions for the same `dag_id` gap side-by-side).
    2. **Auditor Sub-Lemma & Negative-Result Extraction** (extracting independently verified partial lemmas and falsified dead-ends into `loss_ledger_event` and `codex_studio.verified_sublemma_6nf`).
    3. **Process Advisor Feedback Hooks** (reading `loss_ledger_event` metrics to emit bounded prompt-instruction updates — never injecting raw mathematical claims).
- **Sprint 4.3 — Federated Locators & Multi-Claim Compiler / Ingest Fixes (`PR #18`, `PR #19`):**
  - **PR #18 (Federated Locator Enricher):** Build `dag/v2/tools/attach_federated_locators.py` populating verified `git_blob`, `postgres_pgvector`, `vector_store`, and `external_uri` (Zenodo/arXiv DOI) locators with line/symbol spans across a real pilot subgraph, checked by `dag_v2_gate` locator health probes.
  - **PR #19 (Compiler & External Ingest Fixes + Real Paper Pilot):**
    - Fix `paper_from_dag_compiler.py:817`: remove `supplied = set(catalog_terms)` wildcard bypass in `_verify_terms_supplied` and evaluate route-scoped `Terms`.
    - Fix `paper_from_dag_compiler.py:550-558`: require `alignment_status == MATCHED` and a valid Lean receipt before assigning `ClaimStatus.FORMAL_LEAN4`.
    - Fix `paper_from_dag_compiler.py:1140` & `945-951`: emit real `external_author_credit_6nf` creators, roles, `external_work_rights_6nf`, and pinpoint citations instead of hardcoded `"Omega Codex Automated Synthesis"` / fallback `@misc{omega_codex_dag_v2}`.
    - Update `external_ingestion_pipeline.py`: make `attach_to` optional (citation-only / pre-DAG entries), key claims by `(edition_sha256, ext_claim_id)` rather than `source_sha256` alone, enforce `excerpt_permitted`/`export_permitted`, compile one real paper from `dag/v2/`, and ingest one multi-claim external source into `proposals/pending/` (`QUARANTINED_UNVERIFIED`).

---

### Saga 5 — Big-Screen TV "Universe Wall" & Expanding-Square Workbench (`4 PRs`)
*Focus: Deliver the human visual window designed in `e26bf216` plus RH-inspired interactive proof dependency treemaps and PR #581's Algebrica 2D/3D views.*

- **Sprint 5.1 — Frontend Clean Architecture Shell & Big-Screen Long Rectangle (`PR #20`):**
  - React + Vite + TypeScript SPA under `apps/codex_studio/frontend/` with ESLint `no-restricted-imports` inward boundary rule (`app -> presentation -> application -> domain <- infrastructure`).
  - Full-bleed **Universe Wall (Long Rectangle)** rendering extensible ordered stages (`S01..S11+` + `x_rails`), strict traffic-light tiles (**Green / Yellow / Orange / Red / Horizon**), stage counts and readable status labels. The first view follows the [atlas inventory and reader requirements](file:///C:/Users/a343o/.gemini/antigravity/brain/f26809f8-ab89-47c4-b8d6-cc9d82b15ee1/implementation_plan.md#atlas-preservation-and-the-first-reader-release). Open stage-health detail and worker lease ticker from the workbench.
- **Sprint 5.2 — Focused Expanding-Square Workbench & Doubly-Linked Seams (`PR #21`):**
  - Clicking any square expands a focused panel showing **only** that node's **KWIK** (verified knowledge + scope envelope), **KWIO** (exact deficits + stale upstream diffs), doubly-linked **`Prev ⇄ [Why Here + Stay/Advance Price] ⇄ Current ⇄ Next`** seams, AND-OR `proof_route_6nf` vs `reading_order_edge_6nf`, `obligation_closure_6nf` / countermodels, and tabs for **Prose**, **Math**, **Lean**, **Rust** (`rust_implementation` vs `rust_check`), **Connections**, and **Receipts**. Show source revision, line/symbol span, scope, and availability (`node_medium_binding_6nf`) for every medium.
- **Sprint 5.3 — Integrated Atlas Hub, Papers Studio, RH Dependency Treemap & Algebrica 2D/3D (`PR #22`, `PR #23`):**
  - **PR #22:** Preserve the native formats and reader behaviours for all 25 loose files in the [atlas inventory and reader requirements](file:///C:/Users/a343o/.gemini/antigravity/brain/f26809f8-ab89-47c4-b8d6-cc9d82b15ee1/implementation_plan.md#atlas-preservation-and-the-first-reader-release). Test them using the [reader acceptance checks](file:///C:/Users/a343o/.gemini/antigravity/brain/f26809f8-ab89-47c4-b8d6-cc9d82b15ee1/implementation_plan.md#acceptance-checks-for-the-reader). Add Papers Studio and Hybrid Search / **`PBNF`** Packet Inspector behind the entry view.
  - **PR #23:** Interactive **RH-inspired Proof Dependency Treemap** (`riemann-rev` style top-layer dependency explorer + compact-vs-readable edition switcher) alongside PR #581's Algebrica `DagLayered2D` / `DagSphere3D` toggle.

---

### Saga 6 — Parallel Swarm Harness, Pocock Skill Harvest & Automated Codex Review Loop (`4 PRs`)
*Focus: Institutionalize the Priority 1 Matt Pocock skills, Cogentic orchestration, and automated hostile Codex handoff/rebuttal pipeline.*

- **Sprint 6.1 — Skill Security Vetting & Pattern Extraction (`PR #24`):**
  - Audit Matt Pocock's locally installed skills (`grill-me`, `codebase-design` + `DESIGN-IT-TWICE.md`, `to-spec`, `to-tickets`, `tdd`, `domain-modeling`, `code-review`, `diagnosing-bugs`) through `thanatos-skill-security-spector` and `lib-skill-admission-hygiene`; write a concise Omega Codex workflow binding guide linking Pocock vertical slicing (`to-tickets` + `tdd`) with our `techne-code-soviet-inspector` + `blackrod` + `woland` gates.
- **Sprint 6.2 — Automated `PBNF`-Bounded Codex Review Handoff & Antibody Loop (`PR #25`, `PR #26`):**
  - **PR #25:** Build `tools/codex_review_packet.py` packaging exact `base..head` SHAs, seam contracts, executed local receipts, claim-hygiene scan, and targeted adversarial attack prompts within a `<= 24,000`-token `PBNF` cap (summarizing bulk JSON PRs like `terms_docs/`, `taxonomy/`, or `ingest/` via `(file_count, total_bytes, merkle_sha256, gate_receipt, 2-sample diffs)` + explicit `omitted_files` manifest).
  - **PR #26:** Build a deterministic `AuditFindingV1` triage ledger + antibody miner linking resolved Codex P1/P2 findings directly into regression test templates and `episteme-negative-result-register` / `auto-learn` lessons.
- **Sprint 6.3 — Supabase Cloud Sync & Multi-Box Smoke Verification (`PR #27`):**
  - Verify Alembic `0001` migrations, zero-`NULL` gates, and `/api/v1/*` smoke suite against both local `uv pgserver` AND a live Supabase PostgreSQL instance (`verify_postgres_schema_migration.py`), plus verify parallel worktree single-heavy-build locking.

---

### Saga 7 — Quarantined Research Intake (Priorities 2–4), Gated Rust Receipts & Release Verification (`4 PRs`)
*Focus: Safely catalog Priorities 2–4 without smuggling DAG authority, burn down Python-only gated Rust receipts, and pass full 4-tier E2E verification.*

- **Sprint 7.1 — Research Intake Catalogue: Priorities 2–4 (`PR #28`, `PR #29`):**
  - **PR #28 (Priority 2 & 3 Intake):** Register Chandrasekaran null-cone quantization (`arXiv:2611.34924`, tagged `COMPARISON_THEOREM_CANDIDATE`, noting 4D Lorentzian spacetime starting premise vs Omega Codex's containerless floor), OpenAI `openai/math` Families 379 & 380 + `history.md` correction log, and Cogentic's 6 manuscripts (explicitly tagged `MANUSCRIPT_ONLY_NO_PUBLIC_LEAN`) into `codex_studio.paper(paper_type='external_research_intake')`, `external_work*` relvars, and `source_triage_registry.jsonl` with `AuthorityEffect: None`.
  - **PR #29 (Priority 4 Intake):** Register Google Gemma 4 QLoRA/GRPO recipe (mapping Rust/Lean verifiable receipts as candidate GRPO reward signals), Stanford ARTEMIS (`arXiv:2512.09882`, orchestration & verification cost benchmark: `USD 18/hr` agent vs `USD 60/hr` human), and OpenAI/Nature GPT-6 protein biology (`35/322` lab-verified binding — empirical case study separating proposal generation from external witnessing) with `AuthorityEffect: None`.
- **Sprint 7.2 — Gated Rust Execution Receipt Burn-Down Wave (`PR #30`):**
  - Build a deterministic batched Rust gated-receipt re-recorder and re-record the first priority wave (at least `35` of the `103` `RECORDED_UNDER_PYTHON` real-Lean mutation suites) as native Rust execution receipts, verifying strict schema compliance and updating `tripartite_correspondence_audit.json`.
- **Sprint 7.3 — Full 4-Tier E2E, BQNF Readiness Evaluation & Release Sign-Off (`PR #31`):**
  - Execute the full 4-tier `tests/e2e_dag_v2/` suite + `apps/codex_studio` end-to-end suite (including `core.autocrlf=true` checkout checks and `dag_v2_gate`), evaluate whether `BQNF` CDC triggers are needed based on measured write latency (only adding them if benchmarked necessary), and emit the final signed release receipt + `walkthrough.md`.

---

## 3. 1NF–6NF Zero-NULL Core Relvar Architecture & ER Diagram (`codex_studio`)

```mermaid
erDiagram
    SNAPSHOTS ||--o{ SNAPSHOT_PARENT : "0-or-1 parent"
    SNAPSHOTS ||--o{ NODE_STATEMENT_6NF : "anchors"
    SNAPSHOTS ||--o{ ARTIFACT_CLOSURE_6NF : "anchors"
    SNAPSHOTS ||--o{ STAGE_READINESS_ROLLUP : "materializes"

    DERIVATION_NODE ||--o{ NODE_CODE_6NF : "6NF code"
    DERIVATION_NODE ||--o{ NODE_TITLE_6NF : "6NF title + GIN"
    DERIVATION_NODE ||--o{ NODE_STATEMENT_6NF : "6NF prose + GIN"
    DERIVATION_NODE ||--o{ NODE_STATUS_6NF : "6NF status (FK domain)"
    DERIVATION_NODE ||--o{ NODE_PLACEMENT_6NF : "6NF Long Rectangle"
    DERIVATION_NODE ||--o{ NODE_EMBEDDING_6NF : "6NF pgvector HNSW"
    DERIVATION_NODE ||--o{ NODE_PROOF_EDITION_6NF : "RH raw/compact/human"
    DERIVATION_NODE ||--o{ NODE_RETRACTION_6NF : "Horn retraction cascade"
    DERIVATION_NODE ||--o{ NODE_HOLDS_TERM_6NF : "4NF node holds_on"
    DERIVATION_NODE ||--o{ NODE_MEDIUM_BINDING_6NF : "Prose/Math/Lean/Rust"
    DERIVATION_NODE ||--o{ NODE_OBSTRUCTION_COUNTERMODEL_6NF : "obstructing witness"
    DERIVATION_NODE ||--o{ PROOF_ROUTE_6NF : "OR-alternative routes"
    DERIVATION_NODE ||--o{ OBLIGATION_CLOSURE_6NF : "explicit closure"
    DERIVATION_NODE ||--o{ DAG_EDGE_6NF : "WIR irreflexive edge"
    DERIVATION_NODE ||--o{ TRANSITION_BRIDGE_6NF : "Why-Here prev/next"
    DERIVATION_NODE ||--o{ MOTIVATION_EDGE_6NF : "motivates_bridge"
    DERIVATION_NODE ||--o{ CITATION_IMPORT_EDGE_6NF : "cites/imports/adapts"
    DERIVATION_NODE ||--o{ READING_ORDER_EDGE_6NF : "RECORD_PARENT order"
    DERIVATION_NODE ||--o{ RECEIPT : "monthly partitioned CertF"

    STATUS_DETAIL_DOMAIN ||--o{ NODE_STATUS_6NF : "composite FK"
    EDGE_KIND_DOMAIN ||--o{ DAG_EDGE_6NF : "5 EdgeKinds (is_deductive)"
    DISCHARGE_SCOPE_DOMAIN ||--o{ OBLIGATION_CLOSURE_6NF : "scope enum FK"
    MEDIUM_CODE_DOMAIN ||--o{ NODE_MEDIUM_BINDING_6NF : "6 media FK"
    CORRESPONDENCE_CLASS_DOMAIN ||--o{ NODE_MEDIUM_BINDING_6NF : "correspondence FK"
    ALIGNMENT_STATUS_DOMAIN ||--o{ NODE_MEDIUM_BINDING_6NF : "alignment FK"
    PAPER_TYPE_DOMAIN ||--o{ PAPER : "5 paper_types FK"

    PROOF_ROUTE_6NF ||--o{ PROOF_ROUTE_PREMISE_6NF : "conjunctive AND inputs"
    PROOF_ROUTE_6NF ||--o{ PROOF_ROUTE_EVIDENCE_6NF : "route artifact+receipt"
    PROOF_ROUTE_6NF ||--o{ ROUTE_HOLDS_TERM_6NF : "route-scoped Terms"

    TRANSITION_BRIDGE_6NF ||--o{ BRIDGE_STAY_TERM_6NF : "atomic stay price"
    TRANSITION_BRIDGE_6NF ||--o{ BRIDGE_ADVANCE_TERM_6NF : "atomic advance price"
    TRANSITION_BRIDGE_6NF ||--o{ BRIDGE_PRICED_STEP_6NF : "atomic micro-steps"

    ARTIFACT ||--o{ ARTIFACT_LOCAL_PATH_6NF : "0-or-1 local"
    ARTIFACT ||--o{ ARTIFACT_CLOUD_URI_6NF : "0-or-N cloud URI"
    ARTIFACT ||--o{ ARTIFACT_CLOSURE_6NF : "Merkle closure_sha256"
    ARTIFACT ||--o{ ARTIFACT_DEP_EDGE : "Lean/Rust import graph"
    ARTIFACT ||--o{ ARTIFACT_SYMBOL_SPAN : "line_start..line_end"

    RECEIPT ||--o{ RECEIPT_ARTIFACT_BINDING : "pins (sha256, checked_at)"
    RECEIPT ||--o{ RECEIPT_AXIOM : "Lean kernel axioms only"
    RECEIPT ||--o{ RECEIPT_THEOREM : "atomic theorems"
    RECEIPT ||--o{ RECEIPT_SECONDARY_CHECKER_6NF : "RH multi-kernel checks"

    EXTERNAL_WORK ||--o{ EXTERNAL_WORK_EDITION_6NF : "edition / source_sha256"
    EXTERNAL_WORK ||--o{ EXTERNAL_AUTHOR_CREDIT_6NF : "ordered creator credit"
    EXTERNAL_WORK_EDITION_6NF ||--o{ EXTERNAL_WORK_RIGHTS_6NF : "PROSE/CODE/DATA rights"
    EXTERNAL_WORK_EDITION_6NF ||--o{ EXTERNAL_RESULT_CLAIM_6NF : "pinpoint result claims"
    EXTERNAL_RESULT_CLAIM_6NF ||--o{ EXTERNAL_CLAIM_DAG_LINK_6NF : "optional DAG link"
    EXTERNAL_RESULT_CLAIM_6NF ||--o{ EXTERNAL_CLAIM_CONTRIBUTOR_6NF : "local adapter/checker"

    PAPER ||--o{ PAPER_BODY_JSON_6NF : "opaque JSONB + GIN"
    PAPER ||--o{ PAPER_NODE_LINK : "DAG IDs to Paper"
    GAP_WORK_ORDER ||--o{ VERIFIED_SUBLEMMA_6NF : "Cogentic auditor ledger"
    GAP_WORK_ORDER ||--o{ LOSS_LEDGER_EVENT : "LLF negative results"
```

### Mandatory DDL Contracts, Partition Keys & Domain Separations

1. **DKNF-Style Closed Domain Relvars (Zero `NULL`s, Zero Triggers):**
   - `edge_kind_domain(edge_kind PK, is_deductive BOOLEAN NOT NULL)` contains exactly the 5 `EdgeKind`s from `dag_v2.schema.json:405` and `checks_g03/model.rs:109-115`: `('derives', TRUE)`, `('supplies_terms', TRUE)`, `('extends_to', TRUE)`, `('discharges', TRUE)`, `('motivates_bridge', FALSE)`.
   - `paper_type_domain(paper_type PK)` contains `'research'`, `'internal'`, `'monograph'`, `'external_blueprint'`, `'external_research_intake'`.
   - `discharge_scope_domain(discharge_scope_code PK)` contains `FULL`, `PARTIAL`, `CONDITIONAL`, `REFUTED_BY_COUNTERMODEL`, `NOT_NEEDED_WITH_WITNESS`, `LEGACY_PROSE_ONLY`.
2. **Partitioned `RECEIPT` Composite Primary Key:** `receipt` and all monthly `PARTITION BY RANGE (checked_at)` append-only tables (`receipt_artifact_binding`, `receipt_axiom`, `receipt_theorem`, `loss_ledger_event`) declare composite primary key **`(receipt_sha256, checked_at)`** (matching PostgreSQL declarative range-partition constraints).
3. **Lean Kernel Axioms vs. Domain `Terms` (`AGENTS.md` Compliance):**
   - `receipt_axiom` records **only** formal proof-assistant kernel axioms emitted by `lean4checker` / Lean `--print-axioms` (e.g., `propext`, `Quot.sound`, `Classical.choice`).
   - Between-party domain **`Terms`** (per `AGENTS.md`: *"what must hold between the parties for it to count... the list of terms may stay open"*) live strictly in `term_def` (open catalog), `node_holds_term_6nf`, `route_holds_term_6nf`, `bridge_stay_term_6nf`, and `bridge_advance_term_6nf`.
4. **AND-OR Hypergraph vs. Non-Deductive Relations & `node_retraction_6nf`:**
   - `proof_route_6nf(route_id PK, target_dag_id FK, route_kind_code, route_status_code, valid_during)` represents disjunctive **OR** alternatives per `target_dag_id`; `proof_route_premise_6nf(route_id FK, premise_dag_id FK, edge_id FK, premise_role_code, valid_during)` groups conjunctive **AND** inputs.
   - `node_retraction_6nf(dag_id FK, retraction_state_code, root_retracted_dag_id, affected_route_id, reason_summary, valid_during)` tracks withdrawals and monotone Horn fixed-point cascades (`STALE_UPSTREAM_RETRACTION` iff `supported_routes(v) == empty`), while `transition_bridge_6nf`, `motivation_edge_6nf`, `citation_import_edge_6nf`, and `reading_order_edge_6nf` (`RECORD_PARENT`) stay structurally disjoint and unaffected by deductive retractions.
5. **Four-Medium Scope Attribution & Obligation Closure (`Green` Gate):**
   - `node_medium_binding_6nf(dag_id, medium_code, availability_code, artifact_sha256, symbol_or_anchor, source_revision, proven_scope_summary, scope_bound_domain, correspondence_class_code, alignment_status_code, valid_during)` forbids collapsing `PROSE` vs `MATH` or `RUST_IMPL` vs `RUST_CHECK`.
   - `v_kwik_node_knowledge` and `v_long_rectangle_live` allow `Green` **only** when `alignment_status_code = 'MATCHED'` (blocking `DER-49` `MISMATCH` and `ARITHMETIC_IDENTITY_CHECK_ONLY`), closure hashes are fresh (`FNF`), and any obligation discharge carries an `APPROVED` `discharges` edge + `FULL` `obligation_closure_6nf` + valid `Receipt` (blocking `Green` for `1,279` legacy prose-only discharges / `OWE-3665`).
6. **Multi-Claim External Attribution (`external_work*`):**
   - One source file (`source_sha256` on `external_work_edition_6nf`) supports 1-to-N distinct `external_result_claim_6nf` records (each keyed by `(edition_sha256, ext_claim_id)` with theorem/page/equation/line-span pinpoint), preserving `external_author_credit_6nf`, `external_work_rights_6nf` per modality (`PROSE | CODE | DATA`), and `external_claim_contributor_6nf`, with optional `external_claim_dag_link_6nf`.
7. **Summary Rollup:** `stage_readiness_rollup(snapshot_id, stage_key, green_count, yellow_count, orange_count, red_count, horizon_count, unplaced_count, boundary_dependent_count, refreshed_at)` drives the Long Rectangle strip counts in `O(stages)`.

---

## 4. LLM Token-Efficiency Architecture (`PBNF`, Tier-0/1/2, Line Spans, `ProposalPatchV2`, 3-Layer Storage & API)

To keep LLM agents within **`300–3,000` tokens per task** (`AGENTS.md` default `3,000` estimated tokens, `4,000` hard slice ceiling) instead of paying `106–118 KB` per hub node or dumping `45.2 MB` `atlas/` / `16.9 MB` `derivation_dag.json` files:

1. **Rename `TBNF` (Packet Usage) → `PBNF` (*Packet Budget Normal Form*, `nf.representation.pbnf`):**
   - Reserve **`TBNF`** strictly for `normal_forms/nf.representation.tbnf.yaml` (the 38-symbol wire-string grammar).
   - Unify `apps/codex_search/atlas/domain/services/packet_assembler.py` (`omega_memory.py`) and `apps/codex_reader/chat_api/infrastructure/dag_v2_store_adapter.py:452-571` (`build_context_packet`) under one `PBNF` engine (`packet_pbnf_jsonb`). Enforce `estimated_tokens_used = packet_wire_size(final_json) <= token_budget` **including** `included_term_definitions`, `included_bridges`, and `omitted_by_budget` (closing `chat_api`'s post-loop `term_defs` bypass), forbid silent `[:800]`/`[:400]` slicing (require `truncated: true`, `full_chars`, and `fetch_handle`), and enforce `included_ids ∪ omitted_ids == candidate_cone`.
2. **3-Tier Progressive Disclosure Manifests:**

| Tier | Budget / Node | Exact Payload Shape | Primary Callers |
|---|---:|---|---|
| **Tier-0 (Index Card)** | **60–110 tok** | `id`, `title` (≤120 chars), `bucket`, `status_detail`, `gate_status`, `readiness_color`, `stage_key`, `holds_on` (IDs only), `edge_counts: {in_ded, in_mot, out_ded, out_mot}`, `media_flags`, `attribution_kind`, `node_etag` (`sha256` prefix `16` hex). | Search hits, `work-queue`, neighbor pagination, `omitted_by_budget`, Long Rectangle hover. |
| **Tier-1 (Working Slice Card)** | **250–450 tok** | Tier-0 + `statement` (≤1,000 chars or `truncated:true` + handle), `defines_terms`, `kwio_deficits[]`, top-`k` (`<=6`) AND-OR `proof_route` edges, adjacent `transition_bridge` summary (≤200 chars + price IDs), deduplicated `holds_on_terms` summaries (≤160 chars/term), primary `ArtifactLocator` **span pointers** (`path`, `line_start`, `line_end`, `symbol`, `sha256`, `theorems[:8]` + `theorems_total`), and `next_fetch_handles`. | Default for `atlas packet` / `POST /api/v1/llm/packets/build`, gap-solving prompts, `plan_03` workers. |
| **Tier-2 (On-Demand Deep Slice)** | **Bounded per query** | Fetched only by explicit handle: full `statement` / `Math` passage; paginated `neighbors` (`limit<=30`, `cursor`, `dir`, `kind`, `premise_group_id`); full `EdgeTermsDoc` + external `attribution`/`rights`; `node_proof_edition` (`COMPACT_FORMAL` preferred over `RAW_FORMAL`); `atlas slice` source lines (`<=120` lines/call); `taxonomy_review` / `legacy_source_record`. | Single-node verification, rebuttal witness fetching, UI Workbench tabs. |

3. **Schema & Span Pointers (`dag_v2.schema.json` + `artifact_symbol_span`):**
   - Extend `LeanDeclLocator` and `RustCheckLocator` in `dag_v2.schema.json`, `dag_v2.py`, and `checks_g03/model.rs` with optional `line_start`, `line_end`, `symbol`, and `theorem_spans: [{name, line_start, line_end}]`; back them with `codex_studio.artifact_symbol_span`; enforce `<= 120` lines per `atlas slice` (`Refusal(SLICE_TOO_LARGE)` if exceeded).
4. **`ProposalPatchV2` Delta Envelopes & Hub Decoupling:**
   - Replace full-node JSON copies in `CreateNodeProposalUseCase` / `CreateEdgeProposalUseCase` (`proposals_and_leases.py`) with a closed `PatchOp` union (`set_statement`, `upsert_locator`, `remove_locator`, `set_claim_alignment`, `record_discrepancy`, `set_attribution`, `add_edge`, `remove_edge`, `attach_terms_doc`, `record_discharge`, `upsert_transition_bridge`), binding `(snapshot_revision, target_id, base_etag)` with fail-closed HTTP `409 OPTIMISTIC_CONCURRENCY_MISMATCH` and `--dry-run` returning a compact diff + `GateReceipt` (`~200–400` tok).
   - Decouple hub inline edge arrays (`OWE-3000` `117.8 KB` / `2,400` edge IDs, `OWE-01` `106.5 KB` / `2,225` edge IDs) into derived `dag/v2/indexes/adjacency/<hh>/<node>.json` regenerated by `dag_v2_gate --sync-index` / DB triggers, and deduplicate `subjects[].statement_sha256` against top-level `node.statement_sha256`.
5. **3-Layer Storage Topology & Scoped Rust Gate:**
   - **(1) Hot Query & Mutation Store:** `codex_studio` PostgreSQL + local incremental **`omega_memory.sqlite3`** (FTS5 + adjacency updated strictly by `git_blob_sha` / `mtime+size` delta, `< 50 ms` queries).
   - **(2) Git-Friendly Sharded Source (`dag/v2/`):** 256-bucket `nodes/<hh>/`, `edges/<hh>/`, and `terms_docs/<hh>/` indexed via manifests (never `os.scandir`-ing `24,400+` files on single-node lookups).
   - **(3) Scoped Rust Gate:** `dag_v2_gate --scope-file <changed_paths.txt>` reads only target nodes, 1-hop routes/suppliers, and pre-indexed adjacency instead of full-tree `load_store` (`gate.rs:55`).
6. **Exact 6 CLI & `/api/v1/llm/*` Affordances:**

| Operation | CLI (`omega_memory.py` / `codex-studio`) | FastAPI (`/api/v1/llm/*`) | Max Default Output |
|---|---|---|---|
| **Bounded Task Packet** | `atlas packet "DER-49" --tier 1 --token-budget 3000` | `POST /api/v1/llm/packets/build` | `<= token_budget` (hard `PBNF` cap) |
| **Tiered Node Read** | `atlas node DER-52 --tier 0\|1\|2 --media prose,lean` | `GET /api/v1/llm/nodes/{id}?tier=1&media=prose,lean` | Tier-0 `~100` tok; Tier-1 `~400` tok |
| **Paginated Neighbors / Routes** | `atlas neighbors OWE-01 --dir out --kind derives --limit 20 --cursor 0` | `GET /api/v1/llm/nodes/{id}/neighbors?dir=out&kind=derives&limit=20` | `20` Tier-0 edges + `next_cursor` |
| **Line/Symbol Source Slice** | `atlas slice lean4/.../LocalCompatibility.lean --symbol three_window_frustrated_parity_obstruction --max-lines 120` | `GET /api/v1/llm/slice?path=...&symbol=...&max_lines=120` | `<= 120` lines + `blob_sha256` |
| **Dry-Run Delta Mutate** | `atlas mutate --patch patch.json --dry-run` | `POST /api/v1/llm/proposals/patch?dry_run=true` | Unified diff + scoped `GateReceipt` |
| **Scoped Gate Validate** | `atlas validate --target-node DER-49 --mode strict --json` | `POST /api/v1/llm/proposals/{id}/verify` | Compact `GateReceipt` (`<= 500` tok) |

---

## 5. Claim Hygiene Summary

1. **What this blueprint supports:** Complete Saga 1–7 / Sprint 1.1–7.3 boundaries, a source-verified 1NF–6NF zero-`NULL` relvar architecture (`codex_studio`) covering AND-OR proof routes, obligation closures, four-medium bindings, multi-claim external attribution, `PBNF` Tier-0/1/2 + `ProposalPatchV2` LLM ergonomics, and concrete fixes for `gate.rs`, `paper_from_dag_compiler.py`, `external_ingestion_pipeline.py`, `dag_v2_store_adapter.py`, and `proposals_and_leases.py`.
2. **What it does not support:** No SQL migrations, Rust crates, Python modules, or DAG v2 shards have been written or executed in this planning stage; all runtime latency estimates (`< 50 ms` SQLite point lookup) and token-budget projections (`300–3,000` tok/task) remain design targets pending Wave 1–2 implementation and `Hypothesis`/`proptest` measurement.
3. **Narrowest defensible claim:** `plan_01` defines a harmonized, Round 2 complete relational and `PBNF` execution blueprint that resolves every verified schema-parity, mathematical-rigor, and token-bloat defect identified in `plan_05` at baseline `c83fe2e6`.
4. **Next test needed:** Architect sign-off on Open Decisions 1–4, followed by Wave 1 Red tests for `check_v1_v2_parity.py`, monotone Horn / AND-OR retraction in `gate.rs`, `information_schema` zero-`NULL`/closed-domain enforcement in Alembic `0001`, and `PBNF` budget accounting in `packet_assembler`.
