# Operads Crate Re-Census for PR #2019 — Re-Pin from `bb57ce99` to Current Main

**AuthorityEffect:** `None`. **Type:** Read-only census. No plan edited, no code moved, no build run.

## Pin

| Item | Value |
|---|---|
| Census pin (current `main`) | `8e3e36f3078913717b0d2d306204351532a673ed` |
| Pin commit | "move omega_engine Python crates into omega engine folder (#2021)", merged 2027-01-02T01:38:45Z |
| PR #2019 plan base (stale) | `bb57ce990d13198a747097c7842af6e44b833442` |
| PR #2019 head (unchanged) | `b5916409ddad676428a5f4670a7499371eccb6c9`, branch `plan/operads-epic-and-saga`, open/unmerged |
| Method | GitHub connector directory listings + `Cargo.toml` contents, all read at the pinned ref. Code-search results were **not** used for existence claims (the search index still resolves refs at `7c5829a8`, one main-step behind the pin). |

## What landed between the plan base and the pin

1. **PR #2016 (merged)** — deleted `omega_engine/crates_rs/omega_operad_theory` and `omega_engine/crates_rs/omega_operad_canon`; rewired consumers to the runtime copies; no shims.
2. **PR #2018 (merged 2027-01-02T01:18:04Z)** — deleted the one surviving file `omega_engine/crates_rs/tests/omega_operad_theory/operad_theory_tests.rs`.
3. **PR #2021 (merged 2027-01-02T01:38:45Z)** — bulk move of the `omega_engine_*` Python trees into `omega_engine/` (28,716 files changed). The plan's Saga 1 legacy Python root no longer exists at its stated path.

## Component census — plan assumption vs. reality at the pin

| Component (plan's Saga 1 list) | Plan's assumed source | Actual at `8e3e36f3` | Disposition for G_current |
|---|---|---|---|
| `omega_operad_canon` | `omega_engine/crates_rs/` (to consolidate into runtime) | **Absent from `crates_rs/`** (36 entries listed, not among them). Sole copy: `src/omega_engine_v0_runtime/crates/omega_operad_canon` | Already canonical in the runtime home. Remove from the migration source list; it is a *consumer-side* node now |
| `omega_operad_theory` | `omega_engine/crates_rs/` | **Absent from `crates_rs/`**. Sole copy: `src/omega_engine_v0_runtime/crates/omega_operad_theory` (carries its own in-crate `tests/`) | Same as canon |
| `omega_engine/crates_rs/tests/omega_operad_theory/` | External test tree for the deleted crate | **Gone entirely** — not among the 55 entries of `omega_engine/crates_rs/tests/` at the pin | Closed by #2016+#2018; no residual |
| `omega_operads` | `omega_engine/crates_rs/` | Present: `omega_engine/crates_rs/omega_operads` (`Cargo.toml` + `src/` only; its 12 integration-test targets live in `../tests/omega_operads/`, which is present) | Still a crates_rs resident; genuine migration candidate |
| `pfp_operads` | `omega_engine/crates_rs/` | Present: `omega_engine/crates_rs/pfp_operads` (4479-byte `Cargo.toml`, ~70 test targets in-crate, bin `pfp_operad`) | Still a crates_rs resident; genuine migration candidate |
| `omega_moscow_operads` | `code/rust/omega_engine/moscow/operads` lineage | The crate actually lives at **`atlas/ANA-005-OPERADS/code/`** (package `omega_moscow_operads`, Apache-2.0, own `[workspace]`). `code/rust/omega_engine` does not exist at the pin; there is no repo-root `code/rust/` tree at all (only `atlas/*/code/rust/`) | See "dangling wiring" below — this is the worst-wired crate in the set |
| `ana054_operads` (D2 target for retirement) | `atlas/ANA-005-OPERADS/code/rust/` | Present and intact: package `ana054_operads`, Apache-2.0, deps only `serde`/`serde_json`; `src/` holds the OP-18 `subcolours.rs` D2 wants folded into canon | Unchanged by #2016/#2018/#2021; D2 still executable as planned |
| `omega_types` (shared contract, D3) | `omega_engine/crates_rs/` | Present: `omega_engine/crates_rs/omega_types`, member of the crates_rs workspace | Still has **no owner under `src/`** — canon's own Cargo.toml comment says exactly this ("no omega_types owner exists under src/ at the migration baseline") |
| `omega_symbol_game_runtime` (D3 wiring partner) | `omega_engine/crates_rs/` | Present: `omega_engine/crates_rs/omega_symbol_game_runtime` | Already a *consumer* of the runtime operad crates (see edges) |
| Python operads root | `omega_engine_operads/` (576 files at plan survey) | **Path gone** (404 at pin). The tree now sits at `omega_engine/moscow/omega_engine_operads/` (16 top-level entries: `catalog/`, `contracts/`, `data/`, `documentation/`, `governance/`, `hooks/`, `infrastructure/`, `manifests/`, `migration/`, `receipts/`, `registry/`, `rules/`, `skill_operad/`, `skills/`, `tests/`, `workflows/`) | #2021 already performed the physical move the plan's D1 describes — into `moscow/`, but under the `omega_engine_operads` name |
| Moscow operads Python home (D1 target) | `omega_engine/moscow/operads/` (to be restored/populated) | **Already exists and is populated**: 20 top-level entries incl. `__init__.py`, `ffi.py` (10,766 B), `contracts/`, `domain/`, `application/`, `infrastructure/`, `migration/`, `receipts/`, `skills/`, `tests/` | ⚠️ **Two Python operads homes now coexist under `moscow/`**: `operads/` and `omega_engine_operads/`. Which is canonical is an R03/R04 question the plan does not yet pose, because at its base only one of them was there |

## G_current — actual dependency edges (from `Cargo.toml` at the pin)

```text
omega_operad_theory   (runtime)  ->  (no internal deps; leaf)
omega_operad_canon    (runtime)  ->  omega_types            [crates_rs]   (path ../../../../omega_engine/crates_rs/omega_types)
omega_operads         (crates_rs)->  omega_types            [crates_rs]
                                  ->  omega_operad_theory   [runtime]
                                  ->  omega_operad_canon    [runtime]
pfp_operads           (crates_rs)->  omega_operad_canon     [runtime]    (as package alias core_operad_canon)
omega_types           (crates_rs)->  omega_policy [crates_rs], omega_kernel [crates_rs], omega_functional [runtime]
omega_symbol_game_runtime (crates_rs, Saga 4)
                               ->  omega_operad_theory   [runtime]
                                  ->  omega_prompt_civilization [runtime], + 7 further runtime crates
ana054_operads        (atlas code/rust) -> (no internal deps; leaf)
omega_moscow_operads  (atlas code)    -> ana054_operads [../rust — RESOLVES]
                                  ->  7 further path deps, ALL DANGLING (below)
```

### Finding 1 — the workspace-level cycle the roadmap assumes away (R01, concrete)

At crate level the graph above is acyclic. At **workspace/location level** — the level the migration actually moves things — it is not:

```text
crates_rs workspace  --(omega_operads, pfp_operads depend on)-->  runtime workspace (canon, theory)
runtime workspace    --(canon depends on)-->                      crates_rs workspace (omega_types)
```

`omega_types` is the interface responsible for the cycle, exactly the extraction candidate R01 predicts. Until `omega_types` gets a `src/` owner (or canon's dependency on it is otherwise resolved), **no wave ordering that moves Operads (Wave 1) before Shared Contracts can leave both workspaces building**, and the roadmap's "acyclic waves" claim is false at the level that matters for intermediate buildability (R02). Saga 2 planning should treat `omega_types` extraction as a Wave 0 item, not a D3 coordination footnote.

### Finding 2 — `omega_moscow_operads` is worse than D3 states

D3 singles out the absent `omega_obstruction_transfer`. At the pin, **all seven** of this crate's non-Atlas path dependencies point into a repo-root `code/rust/` tree that does not exist:

| Dependency | Declared path (relative to `atlas/ANA-005-OPERADS/code/`) | Resolves? |
|---|---|---|
| `ana054_operads` | `../rust` | ✅ (only one) |
| `omega_operad_canon` | `../../../code/rust/protocol/operad_canon` | ❌ |
| `engine_operad_theory` | `../../../code/rust/math/operad_theory` | ❌ |
| `omega_operads` | `../../../code/rust/protocol/operads` | ❌ |
| `omega_obstruction_transfer` | `../../../code/rust/protocol/obstruction_transfer` | ❌ |
| `engine_symbol_host_runtime` | `../../../code/rust/runtime/symbol_host_runtime` | ❌ |
| `engine_types` | `../../../code/rust/core/types` | ❌ |

So the §4.2 question ("stale import, obsolete, missing operation, or mis-homed contract?") applies to the crate's *entire wiring*, not one dependency: the paths are pre-reorganization addresses for crates that now live in `crates_rs/` and the runtime workspace under partly different names (`engine_operad_theory` vs `omega_operad_theory`, `engine_types` vs `omega_types`, `engine_symbol_host_runtime` vs `omega_symbol_game_runtime`). The crate as wired cannot build at the pin. Whether its *source* (`src/lib.rs`, `parity.rs`, `woland_swarm_operad.rs` — 3 files, present) is a canonical implementation, a duplicate of the `_v0` components (per the Dec 25 Moscow determination, PR #1667: component-by-component already owned in `_v0`), or historical evidence is the R03 classification Saga planning still owes.

### Finding 3 — licensing split is real and per-crate (D4)

- crates_rs workspace package license: `PolyForm-Noncommercial-1.0.0`; `omega_operads`, `pfp_operads`, `omega_types`, `omega_symbol_game_runtime`, canon and theory all inherit via `license.workspace = true` (canon/theory from the `src/` workspace).
- `ana054_operads` and `omega_moscow_operads` declare **`Apache-2.0` individually** — they are not under the PolyForm workspace. D4's preservation rule must record license *per component* in the registry (R05), not per workspace, or the Atlas pair will be silently mislabelled.

### Finding 4 — Symbol Game is already a downstream consumer of Operads (wave-order evidence)

`omega_symbol_game_runtime` (Saga 4, Wave 2 in the roadmap) already depends on `omega_operad_theory` (runtime). Dependency direction is compatible with Operads-first, but it means Operads' public API is already load-bearing for a later saga: any canon/theory API change in Wave 1 is a Saga 4 breaking change, and the registry must list `omega_symbol_game_runtime` as a consumer of `omega_operad_theory` from the start.

## What this census does NOT establish

- No Cargo/Python/Lean build or test was run. "Dangling" means the declared path does not exist at the pin, not that a build was attempted.
- File bodies beyond `Cargo.toml` files and directory listings were not read; declaration-level duplication between e.g. `omega_moscow_operads/src/` and `_v0` components is asserted only via the earlier PR #1667 determination, not re-verified here.
- The `src/Cargo.toml` workspace member list and the crates_rs member list were not reconciled against directories beyond the operads-relevant entries (the crates_rs member list names further crates whose folders were not in the crates_rs listing — out of scope for this census, worth a line in Saga 2's inventory).
- `operad_golden.json` (D5) was not located in the `atlas/ANA-005-OPERADS/` top-level listing at the pin; its current path/size still needs a direct check before Saga planning relies on the "0-byte" description.

## Handoff for Saga 2 (OEOS) planning

1. Re-pin all six saga inventories to `8e3e36f3` (or later) — the `bb57ce99` base is three merges stale, and #2021 moved every legacy Python root the roadmap's saga table names (`omega_engine_operads/`, and by the same move the OEOS/Woland/PCIV/EIS `omega_engine_*` roots — verify each saga's new `omega_engine/moscow/omega_engine_*` / `omega_engine/omega_engine_operating_system` home at inventory time).
2. Compute G_current from `Cargo.toml` edges (as above), run SCC at workspace level, and put `omega_types` extraction in Wave 0.
3. Classify `omega_moscow_operads` under R03 before any D3-style decoupling; its wiring is dangling in full, not in part.
4. Resolve the two coexisting Moscow Python operads homes (`operads/` vs `omega_engine_operads/`) as an R04 logical-ownership decision.
5. Record license per component in the machine-readable registry (R05): PolyForm workspace crates vs. Apache-2.0 Atlas pair.
