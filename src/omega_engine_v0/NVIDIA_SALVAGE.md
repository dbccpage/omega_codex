# Nvidia salvage — `experiments/nvidia/` verdict ledger

Date: 2026-12-25. Base main: `51e744d816eeb9d7d52ec96d4246f60d023d2ab7`.
AuthorityEffect: None.

`experiments/nvidia/` held the Python prototype of this engine
(Stages 0–10, PR #1598/#1602 lineage) plus two live-call experiment
drivers. Jeremy ordered the folder reviewed, its best parts stolen into
this crate, and the folder deleted. Census: **41 files**, reconciled
against `git ls-files`. No LICENSE, credit, or third-party attribution
file exists anywhere in the folder (name census + content scan), so
nothing was held on the license rule. No embedded credentials: both
drivers read keys from environment / `.env` only.

## Stolen (rebuilt into `_v0` in this slice)

| Source | Destination | Note |
|---|---|---|
| `omega_engine/ablation.py` (Stage 9) | `src/app/ablation.rs` (new) | The one stage with no `_v0` owner. Paired-arm validation (identical seeds/models/crucible/checker/budgets/origin; problem/state/checker/prompt bound by caller-supplied digests — digests are indexes, not proof), run binding, duplicate run-id and receipt-reuse refusals, claimed-vs-replayed terminal refusal, counting only at `CheckerReexecuted` for mathematical terminals, synthetic-checker runs tallied separately, never-promoted research status. New structures admitted in `ACCOUNT.md` (RN-030 ledger). |

## Already stolen in earlier slices — duplicates retired here

The remaining engine modules were ported into `_v0` by Slices 1–3;
their Python copies were named temporary duplicates in the receiving
modules' ownership notes, which this slice updates to single-owner.

| Source | Canonical owner in `_v0` |
|---|---|
| `omega_engine/gate.py`, `omega_engine/gate/src/lib.rs`, `omega_engine/gate/Cargo.toml`, `omega_engine/gate/Cargo.lock` | `domain::gate` (canonical; the `diagnostic` input the Python copies carried was already dropped there as unread) |
| `omega_engine/state.py` | `domain::state` |
| `omega_engine/stage_graph.py` | `domain::stage_graph` |
| `omega_engine/opposition.py` | `domain::opposition` |
| `omega_engine/consolidator.py` | `domain::state::validate_consolidation`, `app::gardens` |
| `omega_engine/controller.py` | `domain::budget` (BudgetAccountant), `app::ports` (retry/fallback), `app::gardens` (trace replay levels), `domain::gate` (terminals) |
| `omega_engine/verifiers.py` | `domain::verification`, `domain::status` — except the two subprocess checkers below |
| `omega_engine/archive.py` | `domain::state`, `app::gardens` |
| `omega_engine/roster.py` | `domain::roster` |
| `omega_engine/atlas.py` | `app::gardens` (claim-ledger card + binding) |
| `omega_engine/engine.py`, `omega_engine_v0.py` | `app::ports`, `app::fake`, `app::controller`, `app::entryway` (offline/fake round pipeline) |
| `omega_engine/errors.py` | Per-module typed refusals across `domain`/`app` |
| `omega_engine/__init__.py` | — (package marker for the retired shell) |
| `omega_engine/examples/{controller,roster,state}.yaml` | Typed configs + fixtures in the Rust test suites |
| `tests/*.py` (14 files; the shell suite stood at 93 passing tests at retirement) | Behavior covered by the `_v0` Rust suites (domain/app slice tests, exhaustive gate decision table, slice-3 e2e); ablation behaviors re-tested in `app::ablation` |

## Not stolen — named gaps, recorded not papered over

- `verifiers.py::LeanChecker` / `LeanReplayVerifier` and
  `CrucibleChecker`: subprocess adapters (Lean toolchain pin 4.35.0,
  `#print axioms` audit, sorryAx refusal; crucible harness evaluation).
  This crate's application layer is zero-I/O by charter, so a process
  adapter does not belong in it; Lean replay remains owned by the Lean
  estate tooling. If a `_v0`-side Lean adapter is ever wanted, it is a
  new adapters-layer slice, not part of this deletion.
- Live model calling (`engine.py::LlmCallProvider`): deliberately not
  ported; `_v0` consumes a `ModelPort`. Live transport is the runtime's
  job, and model assignments are configuration (owned by
  `domain::retinue`).

## Deleted outright

| Source | Verdict |
|---|---|
| `llm_call.py` | DELETE — one-shot live-call driver; stale model registry (configuration, superseded by `domain::retinue` assignments); no engine logic |
| `nvidia.py` | DELETE — multi-provider progressive research runner over `prompts.md`; experiment driver, no engine logic |
| `prompts.md` | DELETE — research prompt inputs for that runner (Projection Obstruction prompt set); not engine code; preserved in git history |
| `nvidia_output.md` | DELETE — output record of a failed run (HTTP 504, no response content); no result to preserve beyond git history |
| `omega_engine/README.md` | DELETE — shell documentation; its fences are carried by the receiving modules' docs |
| `omega_engine/STAGES_RECEIPT.md` | DELETE — the Python shell's review/repair receipt (R01–R12, §§01–15); evidence preserved in git history; its discipline is encoded in `domain::status` / `domain::verification` and their tests |

## Reconciliation

41 source files = 1 stolen-and-rebuilt (`ablation.py`) + 34
duplicate/superseded engine, gate-crate, example, and test files
retired against named `_v0` owners (gate 4, engine modules 12,
`omega_engine_v0.py` 1, examples 3, tests 14) + 6 deleted outright.
Folder deleted in full; no file held back.

## Verification (this slice)

- `cargo test` (debug) and `cargo test --release` in
  `src/omega_engine_v0`: all suites pass, 162 tests total in each
  profile (lib 112, incl. 6 new ablation tests; contract suite incl.
  the RN-030 ledger test).
- `measure` from repo root: duplicated mathematical constructions 0;
  reconstructed Rust files 44 (ablation.rs added).
- `observe` runs; `authority_effect: null`.
- `cargo fmt --check` still fails crate-wide (pre-existing; touched
  files formatted individually). Clippy is not installed for this
  toolchain — not run, not claimed.
