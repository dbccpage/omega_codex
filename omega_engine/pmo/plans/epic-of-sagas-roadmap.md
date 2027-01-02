# Epic of Sagas — Coordinated Moscow & `src/` Migration Roadmap

**AuthorityEffect:** `None`.
**Status:** `DRAFT COORDINATOR — SAGA 1 PLANNED, SAGAS 2–6 QUEUED FOR PLANNING (NO EXECUTION STARTED)`.
**Companion plans:** [operads-epic-plan.md](operads-epic-plan.md) (Saga 1, awaiting review) and [woland-migration-plan.md](woland-migration-plan.md) (existing vertical-slice reference for Woland/SG0).

---

## Goal Description

Six tightly coupled subsystems — **Operads**, **Omega Engine OS (OEOS)**, **Woland**, **Symbol Game**, **Prompt Civilization (PCIV)**, and **Epistemic Immune System (EIS)** — are currently split across legacy top-level Python trees (`omega_engine_*`), the archive crate workspace (`omega_engine/crates_rs/`), staged `atlas/ANA-00*/code/` crates, and the target homes (`omega_engine/moscow/`, `omega_engine/os/`, `src/omega_engine_v0_runtime/crates/`).

If each epic executes and rewrites cross-package references independently, the same imports, `Cargo.toml` path dependencies, `.agents/` hooks, CI gates, and generated host instructions get updated repeatedly. This roadmap coordinates all 6 epics as one **Epic of Sagas** so that:
1. **All 6 epic plans are authored and reviewed before cross-cutting renames begin.**
2. **One canonical Path & Crate Mapping Table governs every rename and move.**
3. **Execution proceeds bottom-up in acyclic dependency waves**, starting with shared contracts and foundational leaves.
4. **One single-pass reference cutover (Wave 4)** updates all cross-package consumers once and retires legacy roots after fail-closed verification.
5. **Every story across all 6 sagas runs under TDD (Red → Green → Refactor + Mutation Control).**

---

## The 6 Coordinated Sagas

| Saga | Domain | Legacy Python / Asset Root | Rust Crates to Consolidate | Canonical Target Homes | Planning Status |
|---|---|---|---|---|---|
| **Saga 1** | **Operads** | `omega_engine_operads/` (+ flattened live configs in `atlas/ANA-005-OPERADS/docs/`) | `omega_operad_canon` (+ OP-18 `subcolours.rs`), `omega_operad_theory`, `omega_operads`, `pfp_operads`, `omega_moscow_operads` | `omega_engine/moscow/operads/` and `src/omega_engine_v0_runtime/crates/` | **Planned** — [operads-epic-plan.md](operads-epic-plan.md) (awaiting review) |
| **Saga 2** | **Omega Engine OS (OEOS)** | `omega_engine_operating_system/` | Native host services (`src/oeos_host` / `omega_engine_v0_runtime` adapters; confirm exact `crates_rs` inventory in Saga 2 plan) | `omega_engine/os/` and `src/omega_engine_v0_runtime/` (or `src/oeos_host/`) | **Next to plan** |
| **Saga 3** | **Woland** | `omega_engine_woland/` | `omega_woland`, `omega_woland_bench` | `omega_engine/moscow/woland/` and `src/omega_engine_v0_runtime/crates/` (reconcile with [woland-migration-plan.md](woland-migration-plan.md)) | Queued for planning |
| **Saga 4** | **Symbol Game** | `atlas/ANA-004-SYMBOLGAME/` (keep pinned Lean project at `atlas/ANA-004-SYMBOLGAME/lean/`) | `omega_symbol_game`, `omega_symbol_game_runtime`, `atlas/ANA-004-SYMBOLGAME/code/symbol_host_runtime` | `omega_engine/moscow/symbol_game/` and `src/omega_engine_v0_runtime/crates/` | Queued for planning |
| **Saga 5** | **Prompt Civilization (PCIV)** | `omega_engine_pciv/` | `omega_prompt_civilization`, `omega_prompt_workbench` (already staged under `src/Cargo.toml` `exclude`) | `omega_engine/moscow/pciv/` (confirm in Saga 5 plan) and `src/omega_engine_v0_runtime/crates/` | Queued for planning |
| **Saga 6** | **Epistemic Immune System (EIS)** | `omega_engine_eis/` | `omega_epistemic_immune_system`, `pfp_immune` | `omega_engine/moscow/eis/` and `src/omega_eis/` (or `src/omega_engine_v0_runtime/crates/` — confirm in Saga 6 plan) | Queued for planning |

---

## Dependency & Execution Wave Architecture

```mermaid
flowchart TD
    subgraph PhaseA["Phase A — Plan All 6 Sagas & Freeze Contracts (Current Phase)"]
        P1["Saga 1: Operads Plan (done, awaiting review)"]
        P2["Saga 2: OEOS Plan (next)"]
        P3["Saga 3: Woland Plan"]
        P4["Saga 4: Symbol Game Plan"]
        P5["Saga 5: PCIV Plan"]
        P6["Saga 6: EIS Plan"]
        PM["Canonical Path & Crate Mapping Table"]
        P1 & P2 & P3 & P4 & P5 & P6 --> PM
    end

    subgraph PhaseB["Phase B — Acyclic Bottom-Up Execution Waves"]
        W0["Wave 0: Shared Crates (omega_types, core contracts) + Baseline TDD Pinning"]
        W1["Wave 1: Foundational Leaves (Operads + EIS)"]
        W2["Wave 2: Domain Engines (Symbol Game + PCIV)"]
        W3["Wave 3: Orchestration & Host Shell (Woland + OEOS)"]
        W4["Wave 4: Single-Pass Reference Cutover & Legacy Root Retirement"]
        PM --> W0
        W0 --> W1
        W1 --> W2
        W2 --> W3
        W3 --> W4
    end

    subgraph PhaseC["Phase C — Cross-Saga Verification & Closure"]
        C1["Targeted Rust Workspace Tests (src/Cargo.toml)"]
        C2["Lean 4 lake build + Axiom Audits"]
        C3["Targeted Python Integration & Parity Tests"]
        C4["Atlas ANA-001..ANA-007 Crosswalk Closure"]
        W4 --> C1 & C2 & C3 --> C4
    end
```

---

## Zero-Churn Reference-Update Protocol

### Phase A — Full Planning & Path-Contract Freeze
Before moving any cross-cutting code or rewriting shared references:
1. Author and review separate `<saga>-epic-plan.md` plans under `omega_engine/pmo/plans/` for **OEOS**, **Woland**, **Symbol Game**, **PCIV**, and **EIS**.
2. Extract every cross-saga dependency edge (Python imports, Rust `Cargo.toml` path deps, `include_str!`/`include_bytes!`, `.agents/` hooks/catalogs, `omega_engine_operations/` CI gates, symlink targets, and `AGENTS.md`/`GEMINI.md` generators).
3. Publish one **Canonical Path & Crate Mapping Table** mapping every legacy path to its single target path, with explicit license preservation (`Apache-2.0` vs `PolyForm-Noncommercial-1.0.0`), ownership, and deletion-eligibility terms.
4. Resolve shared blockers up front (e.g., `omega_types` canonical home, absent `omega_obstruction_transfer`, `symbol_host_runtime` vs `omega_symbol_game_runtime`, and `pilot035` binding to EIS antibodies).

### Phase B — Dependency-Ordered Execution Waves

| Wave | Scope | Why This Ordering | Wave Exit Gate |
|---|---|---|---|
| **Wave 0** | Shared contracts & baseline: migrate `omega_types` (and any shared core crate required by 2+ sagas) into `src/`; freeze the Path & Crate Mapping Table; pin baseline TDD characterization tests across all 6 sagas. | Eliminates temporary cross-workspace bridge paths (`../../../../omega_engine/crates_rs/omega_types`) before downstream crates move. | `omega_types` builds and passes offline Cargo tests under `src/Cargo.toml`; mapping table reviewed and frozen; baseline characterization tests recorded. |
| **Wave 1** | Foundational leaves: **Saga 1 (Operads)** and **Saga 6 (EIS)**. | Neither should carry reverse dependencies on Woland, Symbol Game, PCIV, or OEOS (matching `woland-migration-plan.md`). | Operads Sprints 1–5 and EIS equivalent sprints green within their own packages; cross-package references logged for Wave 4 rather than edited piecemeal. |
| **Wave 2** | Domain engines: **Saga 4 (Symbol Game)** and **Saga 5 (PCIV)**. | Both consume Wave 1 (Operads types/composition and EIS guards/antibodies). | Symbol Game (`omega_symbol_game_runtime`, `omega_symbol_game`, `symbol_host_runtime` reconciliation) and PCIV (`omega_prompt_civilization`, `omega_prompt_workbench` promoted out of `src/Cargo.toml` `exclude`) compile and pass targeted offline tests. |
| **Wave 3** | Orchestration & host shell: **Saga 3 (Woland)** and **Saga 2 (OEOS)**. | Composes Waves 0–2 through `_v0` ports and `omega_engine_v0_runtime`. | Two-seat vertical slice and host shell checks pass through canonical `src/` crates and Moscow/OS shells. |
| **Wave 4** | Single-pass reference cutover & legacy retirement. | Every target directory now exists and passes its own tests, so every import, path constant, CI filter, `.agents/` hook/catalog, and host-instruction link is updated **once**. | Zero stale non-historical references to retired roots (`omega_engine_operads/`, `omega_engine_operating_system/`, `omega_engine_woland/`, `omega_engine_pciv/`, `omega_engine_eis/`, archive `omega_engine/crates_rs/`); deletion ledger checked before removing each root. |

### Phase C — Cross-Saga Verification & Atlas Crosswalk Closure
1. Run targeted offline Cargo tests for every promoted member of `src/Cargo.toml` (one heavy build at a time).
2. Run Lean 4 `lake build` and `#print axioms` checks for affected targets (including `OmegaEngineMoscowOperads` and `Ana054Operads`).
3. Run targeted Python characterization and cross-layer integration suites (1–3 files per pytest invocation; no whole-suite sweeps).
4. Close D1/D2 crosswalks and update `atlas/ANA-001-OEOS` through `atlas/ANA-007-PCIV` documentation with exact commit SHAs, receipts, and remaining scope fences.

---

## Shared TDD Discipline Across All Sagas

Every story across Waves 0–4 adheres to the same verification discipline:

1. **Characterization First:** Pin observable behavior and refusal codes with tests **before** relocating any module, crate, or data fixture.
2. **Red → Green → Refactor:** Demonstrate each new contract or countermodel test failing (RED) before implementing the minimal change (GREEN), then refactor duplicates/shims while keeping GREEN.
3. **Mutation Control on Guards:** For every refusal/admissibility/immune/budget guard, weaken or remove the guard, observe the targeted test turn RED, restore byte-identically, observe GREEN, and record SHA-pinned evidence.
4. **Targeted Execution Only:** Never run whole-suite pytest sweeps or concurrent Cargo/Lake builds across worktrees. Run 1–3 targeted pytest files per batch and per-crate `cargo test --offline --manifest-path src/Cargo.toml -p <crate>`.
5. **Disjoint Evidence Classes & Receipts:** Label every claim as `kernel-checked`, `executable-check`, `observed`, or `supplied`. Never promote a supplied note or plan prediction into a passing receipt. Record command, tool version, git revision, exit status, and scope on every verification result.
6. **Terms & Authority Discipline:** Every candidate, plan, receipt, and handoff retains `AuthorityEffect: None` unless a separate signed grant applies. Results hold only on declared `Terms` (`holds_on` / `supplies_terms`).

---

## Immediate Next Planning Steps

1. Review this roadmap and [operads-epic-plan.md](operads-epic-plan.md) (PR review before any execution).
2. Author **Saga 2 — OEOS Epic Plan** (`omega_engine/pmo/plans/oeos-epic-plan.md`).
3. Author **Saga 3 — Woland Epic Plan** (aligning with existing [woland-migration-plan.md](woland-migration-plan.md)).
4. Author **Saga 4 — Symbol Game Epic Plan**.
5. Author **Saga 5 — PCIV Epic Plan**.
6. Author **Saga 6 — EIS Epic Plan**.
7. Generate and freeze the **Canonical Path & Crate Mapping Table** before authorizing Wave 0 execution.

---

## Claim Hygiene Summary

1. **What this plan supports:** A dependency-ordered coordination structure across 6 migration sagas (Operads, OEOS, Woland, Symbol Game, PCIV, EIS) designed to freeze shared path mappings before cross-package rewrites and apply one shared TDD and verification discipline.
2. **What this plan does not support:** It does not complete the inventories for Sagas 2–6 (only Saga 1 has a completed source-first review in [operads-epic-plan.md](operads-epic-plan.md)), nor does it report any build, test, or migration results.
3. **Narrowest defensible claim:** Planning all 6 sagas and freezing one Path & Crate Mapping Table prior to Wave 4 cutover separates per-domain migration from cross-package reference updates, reducing repeated rewrite churn while keeping every saga testable at wave boundaries.
4. **Next test needed:** Review and approve Saga 1 + this roadmap, then perform the source-first inventory and draft the Saga 2 (OEOS) epic plan before editing any production code or moving files.
