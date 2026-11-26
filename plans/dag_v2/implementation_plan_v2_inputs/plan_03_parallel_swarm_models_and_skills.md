# Plan 03 — Parallel Swarm, Model/Effort Allocation & Skill Harvest Matrix

**AuthorityEffect:** `None` (Orchestration and resource allocation plan — Review Round 2; modifies zero repository files.)  
**Baseline Commit:** `c83fe2e6c4dbadbc95f64f297d5935e5c7c58e3e` (`origin/main`)  
**Parent Plan:** [implementation_plan.md](file:///C:/Users/a343o/.gemini/antigravity/brain/f26809f8-ab89-47c4-b8d6-cc9d82b15ee1/implementation_plan.md)  
**Companion Plans:** [plan_01_sagas_and_schema_blueprint.md](file:///C:/Users/a343o/.gemini/antigravity/brain/f26809f8-ab89-47c4-b8d6-cc9d82b15ee1/plan_01_sagas_and_schema_blueprint.md) · [plan_02_tdd_and_verification_attack.md](file:///C:/Users/a343o/.gemini/antigravity/brain/f26809f8-ab89-47c4-b8d6-cc9d82b15ee1/plan_02_tdd_and_verification_attack.md) · [plan_04_codex_adversarial_review_workflow.md](file:///C:/Users/a343o/.gemini/antigravity/brain/f26809f8-ab89-47c4-b8d6-cc9d82b15ee1/plan_04_codex_adversarial_review_workflow.md) · [plan_05_review_round1_critique_and_llm_ergonomics.md](file:///C:/Users/a343o/.gemini/antigravity/brain/f26809f8-ab89-47c4-b8d6-cc9d82b15ee1/plan_05_review_round1_critique_and_llm_ergonomics.md)

---

## 1. Multi-Cloud Parallel Execution Architecture

To maximize throughput without causing Cargo/Lake build lockups, context-window bloat, or merge collisions on shared manifests or hub nodes (`OWE-01`, `OWE-3000`, `DER-52`), execution spans **three coordinated tiers** governed by one Coordinator (holding the sole merge/build token):

```mermaid
flowchart TB
    COORD["Lead Coordinator (Local Antigravity · Gemini 4 Neon XHigh · Branch Topology, Manifest Merges, Single Heavy Build Mutex)"]

    subgraph LOCAL["Tier 1: Local Antigravity Isolated Worktrees (workspace share · PBNF Slices Only)"]
        L1["Lane A: Rust Sovereign Gate (checks_g03/src/dag_v2/* · AND-OR routes + strict-subgraph + Terms)"]
        L2["Lane B: 6NF PG Schema & Views (apps/codex_studio/backend/db/* · 20 Round-2 Relvars + Rollups)"]
        L3["Lane C: FastAPI, PBNF, ProposalPatchV2 & Cogentic Propose-Verify-Ledger (backend/{domain,use_cases,entrypoints}/*)"]
        L4["Lane D: Thin Atlas Heatmap Milestone & Big-Screen React UI (apps/codex_studio/frontend/* · 25-file Atlas + 4 Media)"]
        L5["Lane E: DAG Tools, Attester, Multi-Claim External Credit & Taxonomy (dag/v2/tools/* & apps/codex_papers/*)"]
    end

    subgraph GEMINI_CLOUD["Tier 2: Gemini Cloud / Batch Workers (Stateless Fan-Out · PBNF + ProposalPatchV2)"]
        G1["High-Volume Taxonomy & Estate Classification (2,654 Lean + 4,569 Rust + 9,027 Derivation cards)"]
        G2["Drafting AUTO_SKELETON_GAP Why-Here Bridges, DER-49 Scope Audits & Multi-Claim External Credit Deltas"]
        G3["Cogentic Propose-Verify-Ledger Parallel Candidates & Comparative Verifiers (AuthorityEffect: None)"]
    end

    subgraph CODEX_CLOUD["Tier 3: OpenAI / Codex Cloud Boxes (Independent Review & Replay)"]
        C1["Hostile Adversarial PR Review (GPT-6.2-Astra / Codex XHigh — Zero Shared Context)"]
        C2["Helpful Architecture & Test-Gap Review (GPT-6.2-Sol / Codex High)"]
        C3["Seam H Clean-Checkout Portability & Mutation Replay (Linux + autocrlf=true + Isolated Sandbox)"]
    end

    COORD -->|"Disjoint File Briefs + PBNF Tier-1 Packets (300-3,000 tok)"| LOCAL
    COORD -->|"Stateless Batch Fan-Out (atlas packet --tier 1 & atlas slice <=120 lines)"| GEMINI_CLOUD
    LOCAL -->|"Opened PR + Bounded Codex Review Packet (<=24k tok PBNF)"| CODEX_CLOUD
    GEMINI_CLOUD -->|"ProposalPatchV2 JSON Deltas + base_etag (AuthorityEffect: None)"| COORD
    CODEX_CLOUD -->|"Typed AuditFindingV1 Review"| COORD
```

### Core Parallelism Guardrails (Preventing Self-Sabotage & Hub Contention)
1. **Strict Disjoint File Ownership & Hub-Node Decoupling:** No two concurrent lanes may edit the same file. Shared anchors (`dag/v2/manifest.json`, `dag/derivation_dag.json`, `.circleci/config.yml`, `code/rust/Cargo.toml`, `apps/codex_studio/alembic/versions/`) have **one designated owner per wave**. Hub nodes (`OWE-01` at `106.5 KB`, `OWE-3000` at `117.8 KB`, `DER-52`) have their inline adjacency arrays decoupled into derived `dag/v2/indexes/adjacency/` indexes and are mutated only via **`ProposalPatchV2` JSON deltas** (`base_etag` optimistic concurrency; HTTP `409 OPTIMISTIC_CONCURRENCY_MISMATCH` on stale targets; `--dry-run` pre-check), so parallel lanes attaching edges or external credits never collide on full-node rewrites.
2. **Mandatory Token-Budgeted Worker Access Rule (`PBNF` / `nf.representation.pbnf`):**
   - Tier 1 local builders (`L1`–`L5`) and Tier 2 Gemini Flash workers (`G1`–`G3`) **MUST** query `atlas packet --tier 1` (`PBNF`: Tier-0 `60–110` tok, Tier-1 `250–450` tok, Tier-2 on-demand; task budget `300–3,000` tok, max `4,000` for slices) and `atlas slice --max-lines 120` (via `artifact_symbol_span` / `LeanDeclLocator` / `RustCheckLocator` spans).
   - Workers **MUST NOT** read `atlas/` monoliths (`45.2 MB` across `25` immediate files, including `atlas_claim_ledger.md`, `atlas_claim_map.yaml`, `reconstruction_map.html`, `reconstruction_tfqm.tsv`), `atlas/archive/` (`396 MB`), `dag/derivation_dag.json` (`16.9 MB`), `dag/tripartite_correspondence_audit.json` (`12.2 MB`), or `dag_heatmap_review.html` (`2.78 MB`) directly into LLM context.
   - Note: `PBNF` (*Packet Budget Normal Form*, `nf.representation.pbnf`) replaces `TBNF` for all LLM packet contracts, reserving `TBNF` strictly for the `38`-symbol wire grammar in `normal_forms/nf.representation.tbnf.yaml`.
3. **Mandatory `ProposalPatchV2` Output for Tier 2 Workers:** Tier 2 enrichment workers (`G1`–`G3`: `AUTO_SKELETON_GAP` `transition_bridge_6nf` drafters, taxonomy taggers, `node_medium_binding_6nf` scope auditors, and `external_result_claim_6nf` credit/rights indexers) **MUST** emit typed **`ProposalPatchV2` JSON deltas** carrying `(snapshot_revision, target_id, base_etag)` rather than full `DagNodeV2` JSON replacements, preserving disjoint ownership on hub nodes (`OWE-01`, `OWE-3000`, `DER-52`).
4. **Single Heavy Build Mutex (`AGENTS.md`):** Parallel `share` worktrees write code and run fast unit checks (`py -3.12 -m pytest <1-file>`, `ruff`, `vitest`); heavy `cargo test --workspace`, full `lake build`, and full `dag/v2/` regenerations execute **strictly serialized** on the integration branch once a wave merges.
5. **Separation of Powers (`Builder != Verifier != Reviewer`):** The model/agent that writes a PR never self-certifies it. Local `techne-code-soviet-inspector` + `blackrod` screen every PR before push, and **Codex Cloud (OpenAI model family)** performs independent cross-family adversarial review after push.

---

## 2. Round 2 Harmonized Lane Scope & Milestone Alignment

Every Round 1 and Round 2 requirement maps cleanly onto the five local lanes (`L1`–`L5`) and three cloud lanes (`G1`–`G3`) without cross-lane overlap:

| Lane | Round 2 Scope Additions & Canonical Relvar Ownership | Target Milestone / Acceptance Link |
|---|---|---|
| **Lane A (`L1`) — Rust Sovereign Gate** | Monotone Horn / AND-OR proof-route soundness (`proof_route_6nf`, `proof_route_premise_6nf`), `node_retraction_6nf` cascade, route-scoped `Terms` (`route_holds_term_6nf`), `edge_kind='discharges'` enforcement, `dag_v2_gate --mode strict-subgraph` (`1,303` internal vs `1,212` entering core boundary), `--scope-file` incremental checks, `LeanDeclLocator`/`RustCheckLocator` span support. | Sagas 1 & 3 (`checks_g03`) |
| **Lane B (`L2`) — Strict 1NF–6NF PG Core** | Alembic `0001` zero-`NULL` / zero-`ARRAY` DDL with closed domain tables and declarative `CHECK`/`EXCLUDE` constraints across all Round-2 relvars: `proof_route_6nf`, `proof_route_premise_6nf`, `proof_route_evidence_6nf`, `route_holds_term_6nf`, `transition_bridge_6nf`, `reading_order_edge_6nf`, `motivation_edge_6nf`, `citation_import_edge_6nf`, `obligation_closure_6nf`, `node_obstruction_countermodel_6nf`, `node_medium_binding_6nf`, `node_retraction_6nf`, `stage_readiness_rollup`, `artifact_symbol_span`, `external_work`, `external_work_edition_6nf`, `external_author_credit_6nf`, `external_work_rights_6nf`, `external_result_claim_6nf`, `external_claim_dag_link_6nf`, `external_claim_contributor_6nf`. | Saga 2 (`codex_studio/backend/db`) |
| **Lane C (`L3`) — FastAPI, `PBNF` & Cogentic Engine** | Replaces the `1,112`-line stdlib `server.py` while keeping thin legacy CLI compatibility; unifies `PBNF` (`nf.representation.pbnf`) packet builder (`omega_memory.py` + `/api/v1/llm/*`, no post-loop `term_defs` bypass), `ProposalPatchV2` + `base_etag` (`409`), `<= 120`-line `atlas slice`, and **Cogentic Propose–Verify–Ledger** comparative verifier + auditor sublemma extractor + Process Advisor hooks. | Sagas 2 & 4 (`codex_studio/backend`) |
| **Lane D (`L4`) — Thin Reader First Milestone & Big-Screen UI** | **Milestone 1 (Thin Read-Only Atlas Heatmap):** Delivers the horizontal stage strip + filtered node list + 4-media (`Prose`, `Math`, `Lean`, `Rust`) + `Connections` + `Receipts` tabs + `25`-file immediate `atlas/` inventory/acceptance suite (`dag_heatmap_review.html` pattern, replacing local worktree `file://` `atlasMap` URLs with portable relative/API routes) **prior** to full workbench, worker feed, and RH treemap. | Sagas 5.1–5.3 (`codex_studio/frontend`) |
| **Lane E (`L5`) & `G1`–`G3` — Attester, Scope Audits & Multi-Claim External Credit** | `attest_perfected_edges.py` (`942`-node core), `seed_transition_bridges` (`transition_bridge_6nf`), `DER-49`/`DER-52` `node_medium_binding_6nf` scope reconciliation, `OWE-3665` `obligation_closure_6nf` backfill, `paper_from_dag_compiler.py` (`_verify_terms_supplied` without `catalog_terms` wildcard bypass + `ClaimStatus.FORMAL_LEAN4` gate + real Zenodo/BibTeX creators), and `external_ingestion_pipeline.py` multi-claim shared-`source_sha256` ingestion without mandatory `attach_to`. | Sagas 1, 3, 4, 7 (`dag/v2/tools`, `apps/codex_papers`) |

---

## 3. Model × Role × Effort Allocation Matrix

| Role / Lane | Primary Model | Effort / Tier | Runtime Environment | Max Concurrency | Rationale |
|---|---|---|---|---:|---|
| **Lead Coordinator & Architect** | Gemini 4 Neon (XHigh) | `xhigh` | Local Antigravity | 1 | Cross-saga coherence, 6NF schema parity, hub-node `ProposalPatchV2` merge arbitration, and Codex rebuttal adjudication. |
| **Rust Sovereign Gate (`checks_g03`) & 6NF DDL Architect** | Gemini 4 Neon (XHigh) | `xhigh` | Local `share` worktree | 2 | Zero-`NULL` SQL with closed domain tables + GiST exclusions, AND-OR Horn retraction cascades, route-scoped `Terms`, and Rust ownership precision. |
| **FastAPI / `PBNF` / Cogentic Propose–Verify–Ledger & React UI Builders** | Gemini 4 Neon (High) | `high` | Local `share` worktrees | 3–4 | High-throughput vertical-slice TDD across Python Clean Arch, `PBNF` / `ProposalPatchV2`, thin atlas heatmap milestone, and TypeScript/React. |
| **Deterministic Scripts, Taxonomy Triage, Scope Tagging & Credit Indexing** | Gemini Flash (`flash`) | `medium` / `low` | Local subagents + Gemini Cloud fan-out (`PBNF` Tier-1 only) | 6–10 | Low-cost, token-budgeted execution (`<= 3,000` tok/task via `atlas packet --tier 1` + `atlas slice --max-lines 120`) emitting `ProposalPatchV2` JSON deltas. |
| **Local Pre-Push Adversarial QA & Soviet Inspector** | Gemini 4 Neon (High) | `high` | Local read-only subagent | 2 | Pre-screens every PR for tautologies, silent skips, AST leaks, `Terms` drift, and hype words before spending Codex review cycles. |
| **Hostile Cross-Family PR Red-Team Reviewer** | OpenAI Codex / `gpt-6.2-astra` | `xhigh` | OpenAI / Codex Cloud | 3–4 PRs in parallel | Independent model family; zero shared context with Gemini builders; edge-case, `PBNF`/`ProposalPatchV2`, and security falsification (as demonstrated on PR #582, #584, #585). |
| **Helpful Architecture & Test Reviewer** | OpenAI Codex / `gpt-6.2-sol` | `high` | OpenAI / Codex Cloud | 2–3 PRs in parallel | Constructive seam/interface critique, Seam H portability checks, and test-coverage blind-spot detection. |
| **Future Local GRPO / Triage Specialist (Saga 7 Research Track)** | Gemma 4 (12B–31B QLoRA) | — | Parked (`RESEARCH_CATALOG_ONLY`) | 0 (post-v1) | Not on critical path; cataloged in Saga 7 for future training on verified Rust/Lean receipt traces. |

---

## 4. Orchestration Modes (`/teamwork`, `/boost`, `invoke_subagent`, `run_workflow`)

| Mechanism | When to Use in This Project | Concrete Example |
|---|---|---|
| **`invoke_subagent` (`workspace: "share"`)** | Default workhorse for Waves 1–3: 3–5 concurrent implementation lanes with strict disjoint file paths and `PBNF` context packets. | Wave 1 runs Lane A (Rust AND-OR gate), Lane B (6NF DDL), and Lane C (`PBNF` / ROP domain) simultaneously in isolated worktrees. |
| **`/teamwork` (`teamwork-preview`)** | Complex multi-part Sagas where the dynamic team benefits from self-routing builders + internal reviewers (e.g., Saga 5 thin heatmap + workbench or Saga 4 Cogentic Propose–Verify–Ledger). | Spawn a teamwork run for `apps/codex_studio/frontend/` starting with the thin horizontal heatmap milestone, 25-file `atlas/` checks, and DOM/ESLint gates. |
| **`/boost`** | High-difficulty architectural or proof-audit choke points requiring multi-perspective deep thinking before coding. | Saga 2 `0001` strict 1NF–6NF zero-`NULL` DDL review; Saga 1 monotone Horn retraction semantics; Saga 3 RH multi-checker + `DER-49` scope model. |
| **`run_workflow` (Python DAG orchestration)** | Embarrassingly parallel stateless fan-outs (>10 independent items) with deterministic aggregation via `ProposalPatchV2`. | Classifying `2,654` Lean + `4,569` Rust + `9,027` derivation files and drafting `AUTO_SKELETON_GAP` bridges or multi-claim external credits across `4,796` nodes via `atlas packet --tier 1`. |
| **`/woland` (`woland` + `auto-learn`)** | End-of-wave retrospective and immune learning: converts every valid Codex finding into an antibody and regression test. | Post-Wave 1/2/3 learning pass ensuring Codex never hits the same defect class twice. |

---

## 5. Skill Inventory: Existing Skills Used vs. External Skills to Harvest

### 5.1 Already-Installed Skills Deployed Across Sagas

| Phase / Role | Installed Repository & Plugin Skills (Exact Names) |
|---|---|
| **Pre-Design & Vertical Slicing** | `grill-me`, `grilling`, `codebase-design` (incl. `DESIGN-IT-TWICE.md` + `DEEPENING.md`), `domain-modeling`, `to-spec`, `to-tickets`, `oikonomia-product-manager` |
| **TDD & Implementation** | `tdd`, `techne-code-rust-principal-developer`, `techne-code-python-principal-developer`, `techne-code-normal-forms-developer`, `techne-database-architect`, `techne-front-end-designer-dev`, `techne-code-soviet-builder` |
| **Clean Arch, ROP & Normal-Form Audits** | `governance-clean-arch`, `governance-rop-runtime`, `techne-ast-cochain-exactness-enforcer`, `techne-code-normal-forms-reviewer`, `techne-code-normal-forms-tester`, `panep-relational-algebra-theory`, `silent-failure-hunter` |
| **Verification, Testing & Mutation Custody** | `techne-code-soviet-inspector`, `techne-software-qa-manager`, `techne-test-silent-skip-detector`, `techne-mutation-evidence-custody`, `techne-code-rust-tester`, `techne-code-python-tester`, `governance-test-isolation`, `lean4-axiom-audit` |
| **Adversarial Review, Security & Claim Hygiene** | `omega-old-man-red-team`, `adversarial-receipt-audit`, `blackrod`, `glossa-claim-hygiene-linter`, `thanatos-skill-security-spector`, `lib-skill-admission-hygiene`, `human-promotion-firewall`, `aletheia-phantom-citation-auditor` |
| **Git, PRs, Deadlock Breaking & Learning** | `github`, `resolving-merge-conflicts`, `diagnosing-bugs`, `ow-bureau-gauge-breaks`, `episteme-negative-result-register`, `auto-learn`, `auto-anti-skill`, `woland` |

### 5.2 External Skills & Research Patterns to Harvest (Strict Security Intake Gate)

> [!IMPORTANT]
> **Intake Security Rule:** Zero external repo bulk-imports. Every external skill or orchestration pattern passes **`thanatos-skill-security-spector`** (zero prompt injection, zero ambient network sockets, zero `curl | sh`, zero credential access) and **`lib-skill-admission-hygiene`** (`AuthorityEffect: None`, pinned source commit, canary test) before entering `.agents/skills/` or `codex_studio`.

| Source | Specific Mechanism to Harvest | Target Home in Omega Codex | Status |
|---|---|---|---|
| **Matt Pocock (`mattpocock/skills`)** | Already **34 skills installed locally** (`C:\Users\a343o\.gemini\config\plugins\mattpocock\skills\`). Extract two concrete practices into our Omega Codex workflow: (1) **`DESIGN-IT-TWICE.md`** (parallel competing interface designs before locking Saga 2/4 seams), and (2) **`to-tickets`** vertical tracer-bullet + **expand-contract** wide-refactor slicing (migrating v1 consumers to `dag/v2` + `ProposalPatchV2`). | Saga 6 Sprint 6.1 workflow binding + `to-tickets` issue templates | Local copy ready; security audit in Sprint 6.1 |
| **Google Cogentic (`arXiv:2609.40324`)** | **Cogentic Propose–Verify–Ledger:** (1) **Independent + Side-by-Side Comparative Verifier** prompt topology; (2) **Auditor Sub-Lemma Extractor** promoting verified partial steps from failed drafts into `verified_sublemma_6nf` and `loss_ledger_event`; (3) **Process Advisor** tuning strategy from verification logs without injecting raw math claims. | Saga 4 Sprint 4.2 (`apps/codex_studio` `/api/v1/llm/*` Gap Engine) | Design pattern extraction (no external code copy) |
| **RH Lean Community (`grh-lean`, `riemann-rev`, `comparator`)** | (1) **Multi-kernel independent verification** (`receipt_secondary_checker_6nf`); (2) **Compact vs. Readable Proof Editions** (`node_proof_edition_6nf`) bound to one `statement_sha256`; (3) **Interactive Top-Layer Proof Dependency Treemap** (behind the thin reader milestone). | Saga 3 Sprint 3.2 + Saga 5 Sprint 5.3 | Schema + UI pattern extraction |
| **OpenAI `openai/math` (`history.md`)** | **Error/Withdrawal Cascade Test Fixtures** & monotone Horn `STALE_UPSTREAM_RETRACTION` propagation across proof routes. | Saga 1 Sprint 1.2 (`dag_v2_gate`) + Saga 2 (`node_retraction_6nf`) | Negative-control fixture & gate rule |
| **Stanford ARTEMIS (`arXiv:2512.09882`)** | Dynamic task decomposition and explicit **cost-per-verified-finding** telemetry (`actual_microusd`, `prompt_tokens`, `completion_tokens`, `cache_hit_tokens`, and `pbnf_omitted_count` vs. USD 18/hr agent to USD 60/hr human benchmark) for overnight LLM workers. | Saga 7 Sprint 7.1 (`RESEARCH_CATALOG_ONLY`) + `codex_studio` worker telemetry | Cataloged in Saga 7; telemetry schema in Saga 4 |

---

## Claim Hygiene Summary

1. **What this plan supports:** Multi-cloud execution topology, model/effort routing, installed and harvested skill rosters, `PBNF` (`300–3,000` tok/task) + `ProposalPatchV2` worker access rules, ARTEMIS token/cost telemetry fields, and lane alignment to all Round 2 deliverables (thin atlas heatmap milestone, AND-OR routes, `discharges`, `node_medium_binding_6nf`, and multi-claim external credit).
2. **What it does not support:** Empirical throughput, token-cost savings, or overnight gap-closure rates on live Gemini/Codex runs have not been benchmarked yet, and no external skills have completed Sprint 6.1's `thanatos-skill-security-spector` audit.
3. **Narrowest defensible claim:** Enforcing `PBNF` Tier-1 packets, `<= 120`-line `atlas slice` access, and `ProposalPatchV2` deltas with `base_etag` removes the measured context-bloat (`45.2 MB` `atlas/`, `16.9 MB` `derivation_dag.json`) and hub-node write-contention (`OWE-01`, `OWE-3000`) bottlenecks identified in `plan_05` under the declared orchestration rules.
4. **Next test needed:** Architect approval of the swarm topology and worker access mandate, followed by Sprint 2.2/4.2 Red tests verifying `ProposalPatchV2` `base_etag` conflict handling and `PBNF` packet budget compliance before launching Tier 2 batch fan-out.
