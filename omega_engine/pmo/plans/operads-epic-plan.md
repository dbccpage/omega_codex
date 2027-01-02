# Operads Epic — Full Estate Review & Multi-Sprint Migration Plan

**AuthorityEffect:** `None`.
**Status:** `PROPOSED — AWAITING REVIEW (NOT EXECUTED)`.
**Target branch / coordination:** Companion to [epic-of-sagas-roadmap.md](epic-of-sagas-roadmap.md) and [woland-migration-plan.md](woland-migration-plan.md).
**Baselines:**
- `origin/main` at `bb57ce990d` (clean planning base).
- `operad-walk-` (PR #2015) at `71f0118f9f` for `experiments/sg0/operad_walk_2027/ledger_expedition/summary.json` (25 completed rounds).
- Commit `4d504b9e23` relocated `nano_walk_plan.md` to `experiments/sg0/walks/operads/nano_walk_plan.md`.
- Local working state surveyed during review (2027-01-01): `omega_engine_operads/` had 576 remaining files after prior docs/receipts consolidation into `atlas/ANA-005-OPERADS/docs/` (862 files). **No migration sprint described below has been executed.**

---

## Goal Description

This document records the source-first review of 9 Operads surfaces and defines a 6-sprint, TDD-gated migration plan to consolidate:
1. Python operads code, data, registries, rules, workflows, fixtures, and skills into `omega_engine/moscow/operads/`.
2. Sovereign Rust operad crates into `src/omega_engine_v0_runtime/crates/` under `src/Cargo.toml`.
3. Lean 4 crosswalk modules, `operad_golden.json`, `ledger_expedition` admissibility constraints, and `atlas/ANA-005-OPERADS/` crosswalk documents into a coherent, receipt-backed state.

All 5 architectural decisions are locked to the recommended options below. Cross-epic reference rewrites are held under Epic-of-Sagas coordination locks so shared paths are updated once across Operads, Omega Engine OS (OEOS), Woland, Symbol Game, Prompt Civilization (PCIV), and Epistemic Immune System (EIS).

---

## Locked Architectural Decisions (D1–D5)

| ID | Decision | Locked Choice | Rationale & Terms |
|---|---|---|---|
| **D1** | Runtime Assets vs. Docs Archive Split | Restore live-consumed structured data trees into `omega_engine/moscow/operads/`; keep `atlas/ANA-005-OPERADS/docs/` strictly for documentation, specs, dictionary, manifest, and consolidated historical archives (`request.json`, `result.json`, `logs.log`, `receipts__*`). | Code scans show active Python, CI, `.agents/`, and Rust consumers reading exact paths under `catalog/`, `contracts/`, `documentation/`, `manifests/`, `data/pilots/pilot035/`, `governance/`, `hooks/`, `infrastructure/`, and `migration/`. |
| **D2** | `ana054_operads` Consolidation | Fold OP-18 `subcolours.rs` from `atlas/ANA-005-OPERADS/code/rust/src/subcolours.rs` into `src/omega_engine_v0_runtime/crates/omega_operad_canon::subcolours`; verify `compose.rs` parity against `omega_operads`; drop the duplicate `ana054_operads` crate and its temporary vendored `ddc.rs`; remove stale `code/rust/target/` (~520 build files). | Avoids maintaining two drifted copies of `types.rs`, `render.rs`, and `subcolour.rs` and eliminates the temporary `ddc.rs` duplicate. |
| **D3** | `omega_moscow_operads` Dependency Coordination | Decouple `omega_moscow_operads` from the absent `omega_obstruction_transfer` crate and coordinate its `omega_types` and `engine_symbol_host_runtime` / `omega_symbol_game_runtime` path wiring with the shared-crate and Symbol Game waves of [epic-of-sagas-roadmap.md](epic-of-sagas-roadmap.md). | `omega_obstruction_transfer` has 0 `Cargo.toml` matches in the repository; `symbol_host_runtime` lives at `atlas/ANA-004-SYMBOLGAME/code/symbol_host_runtime/`, while `omega_symbol_game_runtime` and `omega_types` live in `omega_engine/crates_rs/`. Batching path wiring avoids repeated Cargo rewrites. |
| **D4** | License Preservation | Retain `license.workspace = true` (`PolyForm-Noncommercial-1.0.0`) on migrated archive crates (`omega_operad_canon`, `omega_operad_theory`, `omega_operads`, `pfp_operads`) and preserve `NOTICE.md` plus the PolyForm Required Notice (`Copyright 2026 Jeremy H. Carroll`) on `omega_moscow_operads`. | Matches `src/Cargo.toml` workspace pins and honors the explicit non-relicensing requirement in `atlas/ANA-005-OPERADS/code/rust/NOTICE.md`. |
| **D5** | Naming Alias & Golden Fixture | Keep folder path `atlas/ANA-005-OPERADS/` with an explicit `ANA-005` / `ANA-054` alias note in `README.md` and `CROSSWALK.md` (no breaking folder rename). Populate `atlas/ANA-005-OPERADS/operads/operad_golden.json` (currently 0 bytes) as a deterministic cross-layer parity fixture (Lean ↔ Rust ↔ Python) verified by TDD. | Preserves existing links across 26+ encyclopedia files and atlas references while closing the empty placeholder file. |

---

## Full Estate Review Matrix (9 Audited Surfaces + 2 Targets)

Counts below reflect the local working-tree inspection conducted on 2027-01-01 (prior to creating this plan-only PR). They are inventory observations (`supplied` / `observed`), not build or test receipts.

| # | Audited Surface | Observed State | Key Findings & Blockers | Target Disposition |
|---|---|---|---|---|
| 1 | `omega_engine_operads/` | 576 remaining files: `registry/` (14), `rules/` (47), `skill_operad/` (33: `_docs/`, `json/`, `yaml/`, `skill_compiler/eval_bank/`), `skills/` (453), `tests/fixtures/prompt_hierarchy/` (15), `workflows/` (10), `__pycache__/` | Live symlink stubs inside Moscow (`skill_operad/json`, `skill_operad/yaml`) still target `../../../../omega_engine_operads/skill_operad/...`. Only 1 overlapping file with Moscow: `skills/techne-code-lean4-anti-patterns/SKILL.md` (1,971 B here vs newer 3,025 B in Moscow carrying `AP_LN_005`–`AP_LN_008`). | Move remaining 6 trees into `omega_engine/moscow/operads/` (Sprints 1–2); replace symlink stubs with real directories; retire `omega_engine_operads/` after Wave 4 reference cutover. |
| 2 | `atlas/ANA-005-OPERADS/docs/` | 862 files (surveyed after prior flattening/consolidation): 6 authoring docs + `request.json` + `result.json` + `logs.log` + ~467 `receipts__*` + flattened live runtime configs | Live-consumed runtime/test assets currently sit flattened here (`catalog/`, `contracts/`, `documentation/`, `manifests/`, `data/pilots/pilot035/`, `governance/`, `hooks/`, `infrastructure/`, `migration/`). `omega_operads_contracts.py` has not yet been executed (route-fenced during prior landing). Cited `nano_walk_plan.md` now lives at `experiments/sg0/walks/operads/nano_walk_plan.md`. | Restore live runtime assets to `omega_engine/moscow/operads/` (Sprint 1); retain docs and consolidated historical archives here; run `omega_operads_contracts.py` and record receipt. |
| 3 | `atlas/ANA-005-OPERADS/lean/` | 4 `.lean` files: `Crosswalk.lean`, `PlanarGraftSystem.lean`, `SymmetricOperadSpec.lean`, `AxiomAudit.lean` | Statement-level crosswalk (33 check theorems) referencing `fm/lean/OmegaEngine/Moscow/Operads/` (332 column-0 declarations, registered in `fm/lean/lakefile.toml` as `OmegaEngineMoscowOperads`). `PlanarGraftSystem` discharges all law fields from owner theorems; `SymmetricOperadSpec` is explicitly `ShapeOnly`. Not yet wired into `fm/lean/lakefile.toml`; D2 crosswalk remains `PENDING`. | Wire `Ana054Operads` into `fm/lean/lakefile.toml`, run `lake build` + `#print axioms` audit, and close D2 crosswalk (Sprint 4). |
| 4 | `atlas/ANA-005-OPERADS/operads/` | 1 file: `operad_golden.json` (0 bytes) | Empty placeholder file with no test consumer yet. | Populate as deterministic Lean ↔ Rust ↔ Python parity fixture under TDD (Sprint 4). |
| 5 | `atlas/ANA-005-OPERADS/CROSSWALK.md`, `crosswalk_appendix_tree1.md`, `crosswalk_appendix_trees23_code.md` | 3 crosswalk documents (+ `paper.md`, `paper_claim_ledger.md`, `paper_change_log.md`) | Titled `ANA-054-OPERADS` inside folder `ANA-005-OPERADS`. D1 Rust and D2 Lean crosswalks marked `PENDING`. Trees 2–3 (`src/omega_engine/{operad_canon,pfp_operads}`) no longer exist at those legacy paths (superseded by `omega_engine/crates_rs/` and `src/omega_engine_v0_runtime/crates/`). Stray `paper_lean_reference_map copy.yaml` and `paper_rust_reference_map copy.yaml` files present. | Close D1 and D2 crosswalks, record `ANA-005`/`ANA-054` alias note, reconcile/remove stray `copy.yaml` files, update counts and receipts (Sprint 6). |
| 6 | `atlas/ANA-005-OPERADS/code/` | 2 crates (`omega_moscow_operads` + `ana054_operads`) + ~520 stale build artifacts in `code/rust/target/` | `omega_moscow_operads/Cargo.toml` has broken `../../../code/rust/...` paths, references absent `omega_obstruction_transfer`, and points at `engine_symbol_host_runtime`. `ana054_operads` duplicates `omega_operad_canon` (`types.rs`, `render.rs`, `subcolour.rs` drifted) while holding unique OP-18 `subcolours.rs`, `compose.rs`, and temporary `ddc.rs`. | Clean `target/`, fold `subcolours.rs` into `omega_operad_canon`, verify `compose.rs` parity against `omega_operads`, migrate `omega_moscow_operads` into `src/omega_engine_v0_runtime/crates/`, delete `atlas/ANA-005-OPERADS/code/` (Sprint 3). |
| 7 | `experiments/sg0/operad_walk_2027/ledger_expedition/` | 126 files (`summary.json` + `TR-001`..`TR-025`, each with `prompt.txt`, `raw.json`, `record.json`, `response.md`, `usage.json`) | 25 completed rounds (`$0.0345581142`; 15 `checked`, 3 `refused`, 6 `unverified`, 1 `malformed` `TR-007`). Surfaces host-checked constraints on witness-preserving middle ports, residual status taxonomy, budget enrichment, and conditional unification scope (`TR-025`). | Keep immutable as experimental evidence; encode surviving constraints into `operad_system_specification.md` v2 and TDD countermodel tests (Sprint 5). |
| 8 | Target: `omega_engine/moscow/operads/` | 2,053 files (1,666 `.py`, 237 `.md`, 129 `.json`) | Already owns `application/`, `contracts/`, `controllers/`, `domain/`, `encyclopedia/`, `frontend/`, `hooks/`, `infrastructure/`, `migration/`, `patterns/`, `receipts/`, `skill_operad/` (Python), `skills/` (176), `structurebench/`, `tests/` (200), `ffi.py`. Still missing structured `catalog/`, `manifests/`, `registry/`, `rules/`, `workflows/`, `data/pilots/pilot035/`, real `skill_operad/{json,yaml,_docs,eval_bank}`, 452 `skills/`, and 15 `tests/fixtures/`. | Canonical Python, contract, registry, rule, skill, and data owner for Operads (Sprints 1–2). |
| 9 | Target: `src/omega_engine_v0_runtime/crates/` | 22 crate directories; `src/Cargo.toml` lists `omega_operad_theory` (46 files, tests integrated) and `omega_operad_canon` (9 files, 4 diffs vs `crates_rs`) in `members`, with 20 archive crates in `exclude` | `omega_operad_canon` uses a temporary path bridge to `omega_engine/crates_rs/omega_types`. `omega_operads` (14 `.rs` + 20 tests/fixtures) and `pfp_operads` (84 `.rs` + 70 tests) still reside only in `omega_engine/crates_rs/`. | Active workspace owner for `omega_operad_canon`, `omega_operad_theory`, `omega_operads`, `pfp_operads`, and `omega_moscow_operads` (Sprint 3). |

---

## Live Cross-Package Consumer Summary

Scoped `os.walk` reference counts for `omega_engine_operads` paths observed across live code/config files (excluding `target/`, `__pycache__/`, `.git/`, `encyclopedia/`):

- `omega_engine/crates_rs/`: `skill_operad/` (347 hits, mainly test fixtures `compose_goldens.json`, `op_inventory_goldens.json`), `catalog/` (5 hits in `omega_symbol_game`, `omega_woland`), `patterns/` (2 hits).
- `omega_engine/moscow/operads/`: `patterns/` (218), `<root>` (87), `skills/` (46), `skill_operad/` (30), `registry/` (21), `catalog/` (20), `rules/` (12), `contracts/` (10), `receipts/` (5), `documentation/` (3), `workflows/` (2), `manifests/` (1).
- `.agents/`: `skills/` (51), `catalog/` (40), `<root>` (2), `hooks/` (2), `patterns/` (2), `rules/` (1), `skill_operad/` (1).
- `omega_engine_operations/`: `skill_operad/` (26), `<root>` (19), `skills/` (18), `tests/` (4), `registry/` (3).
- `omega_engine_woland/`: `catalog/` (15), `<root>` (6), `skill_operad/` (4), `patterns/` (2), `skills/` (2), `application/` (1) + `pilot035_check.py`.
- `src/omega_engine_v0_runtime/`: `patterns/` (2 hits in `omega_operad_theory/src/catalog/operad_colours.v1.json` and `tests/colour_catalog_pins.rs`).

Because Woland, OEOS, Symbol Game, PCIV, and EIS will all migrate under the coordinated Epic of Sagas, **cross-package path rewrites are governed by the single Path & Crate Mapping Table in [epic-of-sagas-roadmap.md](epic-of-sagas-roadmap.md)** rather than edited ad hoc during each saga.

---

## Target Architecture

```mermaid
flowchart TD
    subgraph Lean["fm/lean/ (Kernel-Checked Reference)"]
        L1["OmegaEngine.Moscow.Operads (332 col-0 decls)"]
        L2["Ana054Operads (Crosswalk + PlanarGraftSystem + AxiomAudit)"]
        L2 --> L1
    end

    subgraph Rust["src/omega_engine_v0_runtime/crates/ (src/Cargo.toml)"]
        R0["omega_types (Wave 0 shared owner)"]
        R1["omega_operad_canon (+ OP-18 subcolours.rs)"]
        R2["omega_operad_theory"]
        R3["omega_operads (14 src + 20 tests/fixtures)"]
        R4["pfp_operads (84 src + 70 tests)"]
        R5["omega_moscow_operads (woland_swarm_operad + parity)"]
        R1 --> R0
        R3 --> R0
        R3 --> R1
        R3 --> R2
        R4 --> R1
        R5 --> R1
        R5 --> R2
        R5 --> R3
        R5 --> R4
    end

    subgraph Moscow["omega_engine/moscow/operads/ (Canonical Python & Data)"]
        M1["domain / application / infrastructure / contracts / controllers / ffi.py"]
        M2["skill_operad/ (Python + real json/, yaml/, _docs/, eval_bank/)"]
        M3["catalog/ + manifests/ + registry/ + rules/ + workflows/ + data/pilots/pilot035/"]
        M4["skills/ (merged) + patterns/ + encyclopedia/ + tests/"]
        M1 --> M2
        M1 --> M3
        M2 --> M3
    end

    subgraph Atlas["atlas/ANA-005-OPERADS/ (Paper, Crosswalks & Archive)"]
        A1["paper.md + paper_claim_ledger.md + CROSSWALK.md (D1/D2 closed)"]
        A2["docs/ (Spec v2 + Dictionary + Synthesis + Manifest + Consolidated Archives)"]
        A3["operads/operad_golden.json (populated parity fixture)"]
    end

    M1 -. "OEOS FFI seam" .-> R3
    M1 -. "OEOS FFI seam" .-> R2
    L2 -. "parity vectors" .-> A3
    A3 -. "parity checks" .-> R5
    A3 -. "parity checks" .-> M1
    A2 -. "governs vocabulary & terms" .-> M3
```

---

## TDD Protocol (Required on Every Sprint)

Every sprint in this Epic follows **Red → Green → Refactor + Mutation Control**:

1. **Red:** Write or run the targeted characterization, contract, or countermodel test asserting the target path, interface, or refusal invariant **before** editing production code or moving files. Record the failing test output and commit SHA.
2. **Green:** Perform the smallest move/edit/wiring change required to pass the targeted test batch.
3. **Refactor:** Remove duplicated modules, temporary shims, and stale stubs only after GREEN holds.
4. **Mutation Control (for guard/refusal logic):** Temporarily weaken or remove each guard (e.g., witness-erasure refusal, exhaustion-certificate requirement, budget rejection), confirm the targeted test goes RED, restore byte-identically, confirm GREEN, and record SHA-pinned evidence.
5. **Test-execution fence:** Never run whole-suite pytest sweeps or concurrent heavy Cargo/Lake builds. Run 1–3 targeted pytest files per invocation and per-crate `cargo test --offline --manifest-path src/Cargo.toml -p <crate>`.

---

## 6-Sprint Operads Epic Plan

### Sprint 1 — Live Runtime Data Restoration & Symlink Elimination

**Coordination:** Executes in **Wave 1** of [epic-of-sagas-roadmap.md](epic-of-sagas-roadmap.md) (after Wave 0 freezes the canonical Path & Crate Mapping Table).

- **TDD Red:** Run the 4 Moscow contract tests against the current broken/flattened paths and record expected RED failures:
  - `omega_engine/moscow/operads/tests/unit/test_implementation_source_manifest.py`
  - `omega_engine/moscow/operads/tests/unit/test_typed_package_refresh.py`
  - `omega_engine/moscow/operads/tests/unit/test_canonical_skill_source.py`
  - `omega_engine/moscow/operads/tests/architecture/test_class_and_result_contracts.py`
- **Green — Restore live runtime assets from flat `atlas/ANA-005-OPERADS/docs/` into structured subdirs under `omega_engine/moscow/operads/`:**
  - `catalog/` (60 files: `claim_hygiene_pilot_v{1,2}.json`, `contracts/v1/*.json`, `contracts/v1/instructions/*.md`, `contracts/v1/lessons/*.json`, `contracts/v1/prompts/*.md`, `operands/v1/*`)
  - `contracts/implementation_sources_v1.json` and `contracts/implementation_binding_v1.json`
  - `documentation/{architecture_class_inventory.json,host_instructions.md,host_sources.md,typed_canonical_contracts_v1.md}`
  - `manifests/{host_discovery_version.txt,skill_budget_baseline.json,woland_engineering_v1.json}`
  - `data/pilots/pilot035/{task.json,tao.yaml,tao.binding.yaml,answer.schema.json}`
  - `governance/instruction_admission/v1/README.md`
  - `hooks/hooks.json`
  - `infrastructure/python_development_office/python_quality_policy.v1.json` and `infrastructure/skill_garden/cull_policy.json`
  - `migration/migration_manifest_v3.json`
- **Green — Replace Moscow symlink stubs with real directories from `omega_engine_operads/skill_operad/`:**
  - Replace 50-byte symlink stub `omega_engine/moscow/operads/skill_operad/json` with real `json/` (9 files).
  - Replace 50-byte symlink stub `omega_engine/moscow/operads/skill_operad/yaml` with real `yaml/` (13 files).
  - Move `_docs/{OWNERSHIP.md,SEMANTICS_MAP.md}` and `skill_compiler/eval_bank/` (9 files).
- **Green — Execute open check:** Run `py -3.12 atlas/ANA-005-OPERADS/docs/omega_operads_contracts.py` and save the observed receipt (closes the route-fenced open check).
- **Refactor:** Confirm `atlas/ANA-005-OPERADS/docs/` holds only canonical prose/specs/dictionary/manifest plus consolidated archives (`request.json`, `result.json`, `logs.log`, `receipts__*`).
- **Exit Gate:** All 4 targeted Moscow unit tests GREEN; `omega_operads_contracts.py` exit 0 with recorded stdout receipt; zero symlink stubs in `omega_engine/moscow/operads/skill_operad/{json,yaml}`.

### Sprint 2 — Complete `omega_engine_operads/` → `omega_engine/moscow/operads/` Move

**Coordination (Cross-Saga Lock):** Do **not** rewrite cross-package references inside `omega_engine_woland/`, `omega_engine_operations/`, `omega_engine_eis/`, `.agents/`, or host generators during Sprint 2 if those epics are still moving. Record every target mapping in the shared Path & Crate Mapping Table and execute the single-pass cross-package reference cutover and `omega_engine_operads/` retirement in **Wave 4** of [epic-of-sagas-roadmap.md](epic-of-sagas-roadmap.md). (If Operads is executed standalone after Wave 4 approval, run the cutover step here.)

- **TDD Red:** Write targeted path-resolution and manifest-parity tests for `registry/`, `rules/`, `workflows/`, `tests/fixtures/prompt_hierarchy/`, and merged `skills/` (including asserting Moscow's 3,025 B `techne-code-lean4-anti-patterns/SKILL.md` retaining `AP_LN_005`–`AP_LN_008`).
- **Green — Move remaining 5 subtrees into `omega_engine/moscow/operads/`:**
  - `registry/` (14 files) → `omega_engine/moscow/operads/registry/`
  - `rules/` (47 files across 14 domain subfolders) → `omega_engine/moscow/operads/rules/`
  - `workflows/` (10 files) → `omega_engine/moscow/operads/workflows/`
  - `tests/fixtures/prompt_hierarchy/` (15 files) → `omega_engine/moscow/operads/tests/fixtures/prompt_hierarchy/`
  - `skills/` (452 unique files) → merge into `omega_engine/moscow/operads/skills/`; keep Moscow's newer 3,025 B `skills/techne-code-lean4-anti-patterns/SKILL.md` and record the diff in the sprint walkthrough.
- **Green — Update Moscow-internal path constants:** `capability_catalog_compiler_support.py`, `skill_budget_census_support.py`, `anti_skill_catalog_compiler.py`, `governance_digest/`, `autopoiesis/`, `workflow_graph.py`, `ffi.py` docstring.
- **Wave 4 Cutover Targets (registered in shared mapping table):**
  - `omega_engine_operations/` (`operad_law_audit.py`, `agent_skill_manifest_audit.py`, `pr_fast_gate.py`, `skill_frontmatter_audit.py`, tests)
  - `omega_engine_woland/` (`live_configuration.py`, `report_learning_host.py`, `pilot035_check.py`, entrypoints)
  - `.agents/` (`hooks/hooks.json`, `skills/governance-clean-arch/bounded_contexts.yaml`, regenerate `.agents/skill_operads/capability_catalog.v1.json`)
  - Host instruction generator sources (`AGENTS.md` / `GEMINI.md` rule links)
  - Rust fixture path strings (`omega_operad_theory/tests/colour_catalog_pins.rs`, `omega_operads` golden fixtures)
- **Exit Gate:** Targeted Moscow tests GREEN; zero Moscow-internal references to `omega_engine_operads/`; Wave 4 deletion gate verifies zero live non-historical references repository-wide before deleting `omega_engine_operads/`.

### Sprint 3 — Sovereign Rust Consolidation into `src/omega_engine_v0_runtime/crates/`

**Coordination:** Respects **D2**, **D3**, and **D4**. Depends on Wave 0 (`omega_types` canonical home) for clean path resolution; coordinates `omega_moscow_operads`'s `engine_symbol_host_runtime` / `omega_symbol_game_runtime` link with Saga 4 (Symbol Game).

- **TDD Red:** Record baseline compilation and integration-test results for `omega_operad_canon`, `omega_operad_theory`, `omega_operads`, and `pfp_operads` before moving crates. Add unit tests for `omega_operad_canon::subcolours` OP-18 erasure/refinement parity.
- **Green — Reconcile `omega_operad_canon`:**
  - Reconcile the 4 diffs between `omega_engine/crates_rs/omega_operad_canon/` and `src/omega_engine_v0_runtime/crates/omega_operad_canon/` (`Cargo.toml`, `src/bin/operad_canon.rs`, `src/render.rs`, `tests/canon.rs`).
  - Fold `atlas/ANA-005-OPERADS/code/rust/src/subcolours.rs` into `src/omega_engine_v0_runtime/crates/omega_operad_canon/src/subcolours.rs` (eliminating duplicate `ana054_operads` and its temporary `ddc.rs`).
- **Green — Migrate `omega_operads`:**
  - Move `src/omega_engine_v0_runtime/crates/omega_operads/` (14 `.rs` src files) and `omega_engine/crates_rs/tests/omega_operads/` (20 tests/fixtures) into `src/omega_engine_v0_runtime/crates/omega_operads/`.
  - Check `compose.rs` parity against `atlas/ANA-005-OPERADS/code/rust/src/compose.rs`.
  - Keep `license.workspace = true` (`PolyForm-Noncommercial-1.0.0`).
- **Green — Migrate `pfp_operads`:**
  - Move `src/omega_engine_v0_runtime/crates/pfp_operads/` (84 `.rs` src files + 70 tests) into `src/omega_engine_v0_runtime/crates/pfp_operads/`.
  - No `omega_types` dependency; re-point `core_operad_canon` to `../omega_operad_canon`.
- **Green — Migrate `omega_moscow_operads`:**
  - Move `atlas/ANA-005-OPERADS/code/{Cargo.toml,src/{lib,parity,woland_swarm_operad}.rs,tests/{parity_vectors,woland_swarm_operad}.rs}` into `src/omega_engine_v0_runtime/crates/omega_moscow_operads/`.
  - Fix broken `../../../code/rust/...` paths; remove absent `omega_obstruction_transfer` dependency; wire `engine_symbol_host_runtime` per the Wave 0/Wave 2 mapping table; preserve `NOTICE.md` and PolyForm Required Notice.
- **Green — Update `src/Cargo.toml`:** Add `omega_operads`, `pfp_operads`, and `omega_moscow_operads` to `members`.
- **Refactor / Delete:** Delete `atlas/ANA-005-OPERADS/code/` (including ~520 stale `code/rust/target/` artifacts) once all 5 crates compile and pass offline tests.
- **Exit Gate:** `cargo test --offline --manifest-path src/Cargo.toml -p <crate>` exits 0 for `omega_operad_canon`, `omega_operad_theory`, `omega_operads`, `pfp_operads`, and `omega_moscow_operads`; `#![forbid(unsafe_code)]` preserved.

### Sprint 4 — Lean 4 Crosswalk Build, Axiom Audit & `operad_golden.json`

- **TDD Red:** Verify `lake build Ana054Operads` fails/missing before wiring `fm/lean/lakefile.toml`; write failing parity test reading `atlas/ANA-005-OPERADS/operads/operad_golden.json` (currently 0 bytes).
- **Green — Lean wiring & check:**
  - Register `Ana054Operads` (`Crosswalk`, `PlanarGraftSystem`, `SymmetricOperadSpec`, `AxiomAudit`) in `fm/lean/lakefile.toml` (check for active Lake/Cargo builds across worktrees first).
  - Run `lake build OmegaEngineMoscowOperads` and `lake build Ana054Operads`.
  - Capture exact `#print axioms` output from `AxiomAudit.lean` and verify footprint is a subset of `{propext, Quot.sound}` (zero `sorryAx`, zero `Classical.choice`, zero custom axioms).
- **Green — Populate `operad_golden.json`:**
  - Generate deterministic cross-layer parity JSON covering the 10 colours, OP-18 subcolour erasure, and planar graft/refusal cases jointly checked by `omega_moscow_operads` (`parity_vectors`) and Python `omega_engine/moscow/operads/` tests.
- **Exit Gate:** Passing `lake build` receipt for both targets, recorded axiom output, and green cross-layer `operad_golden.json` parity test in Rust and Python.

### Sprint 5 — Incorporate `ledger_expedition` (`TR-001`–`TR-025`) Constraints & Countermodel TDD

Based on `experiments/sg0/operad_walk_2027/ledger_expedition/summary.json` (25 rounds: 15 `checked`, 3 `refused`, 6 `unverified`, 1 `malformed` `TR-007`).

- **TDD Red — Author 4 failing countermodel falsifier tests** in Rust (`omega_moscow_operads/tests/expedition_countermodels.rs`) and Python (`omega_engine/moscow/operads/tests/unit/test_expedition_countermodels.py`):
  1. **`TR-002` (amber swap):** Name-only colour merge/renaming that swaps labels while altering demand `d` must be refused.
  2. **`TR-005` (`x -> m <- y` witness-erasing graft):** Middle port with `p(x) = p(y)` and `d(x) != d(y)` must fail closed unless `(demand_id, witness_status, original_pair_flag, certificate_ref)` are preserved.
  3. **`TR-018` (zero residual without exhaustion certificate):** `|curl| = 0` or zero-count probe without an exhaustion/non-reducibility certificate must report `unavailable`, not `exact_certified` or `exhausted_certified`.
  4. **`TR-020` (two-dispatch budget reuse):** Budget/cost check must enforce a boundary guard + obligation on an enriched/refined colour grade with explicit rejection certificates rather than inert metadata or seat-name binding.
- **Green — Update `atlas/ANA-005-OPERADS/docs/operad_system_specification.md` (v2):**
  - Extend the 5-field `Port` admissibility contract with typed `(demand_id, witness_status, original_pair_flag, certificate_ref)` (`TR-002`, `TR-003`, `TR-005`, `TR-009`, `TR-015`, `TR-023`).
  - Upgrade residual vocabulary from `{unknown, exact, contractive}` to `{unavailable, exact_certified, contractive_certified, exhausted_certified, invalid}` (`TR-006`, `TR-012`, `TR-017`, `TR-018`).
  - Specify budget/cost/lifecycle on an enriched/refined colour grade with monoidal composition and rejection certificates (`TR-013`, `TR-019`, `TR-020`).
  - Keep live-corpus associativity `OPEN` and frame the synthesis as a conditional typed-admission specification until a common `(X, p, d)` workflow fixture is executed (`TR-007`, `TR-008`, `TR-021`, `TR-022`, `TR-025`).
- **Green — Implement minimal guard enforcement** in Rust and Python so all 4 countermodel tests pass, then apply **Mutation Control** (disable each guard, confirm RED, restore byte-identically, confirm GREEN).
- **Exit Gate:** Spec v2 reviewed against all 25 rounds; all 4 Rust + Python countermodel tests GREEN with mutation-control receipts.

### Sprint 6 — Crosswalk Closure, Paper Reconciliation & Hygiene Gate

- Close `PENDING` D1 (Rust) and D2 (Lean) crosswalks in `atlas/ANA-005-OPERADS/CROSSWALK.md`, `docs/disposition_manifest.md`, and `paper_change_log.md`.
- Add the `ANA-005` / `ANA-054` alias note in `atlas/ANA-005-OPERADS/README.md` and `CROSSWALK.md`.
- Reconcile and remove stray `paper_lean_reference_map copy.yaml` and `paper_rust_reference_map copy.yaml`.
- Update citations pointing at the old `nano_walk_plan.md` location to `experiments/sg0/walks/operads/nano_walk_plan.md`.
- Document remaining out-of-scope items explicitly: `experiments/omega_engine/operads/` Tree 1 HOLD, SQLite ledger inspection (`ledger.sqlite3`, `budget.sqlite`), and Nano 25-step loader generalization.
- **Exit Gate:** Clean `git status`, zero stray `target/` or `copy.yaml` files, all sprint receipts recorded (command, revision, tool version, exit code, scope).

---

## Verification Plan (Commands to Run During Execution Only)

```pwsh
# Sprint 1 — Contracts & restored runtime data (1-3 files per batch)
py -3.12 atlas/ANA-005-OPERADS/docs/omega_operads_contracts.py
py -3.12 -m pytest omega_engine/moscow/operads/tests/unit/test_implementation_source_manifest.py omega_engine/moscow/operads/tests/unit/test_typed_package_refresh.py
py -3.12 -m pytest omega_engine/moscow/operads/tests/unit/test_canonical_skill_source.py omega_engine/moscow/operads/tests/architecture/test_class_and_result_contracts.py

# Sprint 2 — Moscow consumer tests (Wave 4 runs cross-package suites once)
py -3.12 -m pytest omega_engine/moscow/operads/tests/unit/test_moscow_operads_challenger_regressions.py omega_engine/moscow/operads/tests/test_lean_comment_scanner.py

# Sprint 3 — Sovereign Rust workspace (check active builds first)
cargo test --offline --manifest-path src/Cargo.toml -p omega_operad_canon
cargo test --offline --manifest-path src/Cargo.toml -p omega_operad_theory
cargo test --offline --manifest-path src/Cargo.toml -p omega_operads
cargo test --offline --manifest-path src/Cargo.toml -p pfp_operads
cargo test --offline --manifest-path src/Cargo.toml -p omega_moscow_operads

# Sprint 4 — Lean 4 build & axiom audit (check active builds first)
Push-Location fm/lean
lake build OmegaEngineMoscowOperads
lake build Ana054Operads
Pop-Location

# Sprint 5 — Ledger expedition countermodels
cargo test --offline --manifest-path src/Cargo.toml -p omega_moscow_operads --test expedition_countermodels
py -3.12 -m pytest omega_engine/moscow/operads/tests/unit/test_expedition_countermodels.py
```

---

## Claim Hygiene Summary

1. **What this plan supports:** A source-first inventory of 9 Operads surfaces and both target directories, 5 locked architectural decisions (D1–D5), an explicit TDD-first 6-sprint migration sequence, and cross-epic coordination hooks tied to [epic-of-sagas-roadmap.md](epic-of-sagas-roadmap.md).
2. **What this plan does not support:** It does not show that any Python test suite, Rust crate, or Lean target currently builds or passes (no builds or migration commands were run while authoring this plan), nor does it establish live-corpus associativity or a unified theorem across Omega Engine, Woland, and Symbol Game.
3. **Narrowest defensible claim:** Completing the Operads migration without breaking live consumers requires restoring flattened runtime assets to `omega_engine/moscow/operads/`, replacing two legacy symlink stubs, consolidating 5 Rust operad crates while coordinating shared crate dependencies under `src/Cargo.toml`, wiring `Ana054Operads` into `fm/lean/lakefile.toml`, and implementing the host-checked `TR-001`–`TR-025` admissibility guards under TDD.
4. **Next test needed:** Finish planning Sagas 2–6 (starting with OEOS) per [epic-of-sagas-roadmap.md](epic-of-sagas-roadmap.md), freeze the shared Path & Crate Mapping Table, and then execute Wave 0 + Operads Sprint 1 beginning with the 4 targeted Moscow contract tests and `omega_operads_contracts.py`.
