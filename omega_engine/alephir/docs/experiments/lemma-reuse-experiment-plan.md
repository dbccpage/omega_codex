# Plan: does learned mathematics make new mathematics cheaper?

Hand-off plan for an agent on another machine. It assumes no earlier conversation.
Written 2026-12-30 (New York) against `dbccpage/omega_codex` main at `a98186ae39`, Lean 4.35.0.

## 1. Goal

Test one claim with no language model and no GPU:

> Lemmas from earlier modules let fixed Lean tactics prove more later theorems, at lower total cost, than the same number of random earlier lemmas.

If it holds, and grows as more earlier mathematics is available, it is direct evidence that accumulated mathematics lowers the cost of new mathematics. If it fails, do not train a model yet.

This replaces phases 11 to 15 in `omega_engine/alephir/docs/plans/alephir_planning_phases_11_15.md` as the next piece of work. Section 11 says what happens to those phases.

## 2. Rules for the agent

- Read `AGENTS.md` and `CLAUDE.md` first. Work on a new branch. Do not merge.
- Do not copy code from the phases 11 to 15 plan. Its Rust and Lean checkers accept false results.
- Do not add a database, a second `aleph_ir` crate, a router, embeddings or a model.
- Do not look at test results until section 6 is frozen and committed.
- Report failures and unfavourable numbers. Never drop a failed or timed-out attempt from a total.
- Stop and report if any gate in section 8 fails.

## 3. What was checked, and what was not

Checked on Linux with Lean 4.35.0:

- A theorem can be tried with only its module's own imports loaded, so it cannot be proved by its own name. Appendix A does this.
- There are enough theorems. Usable means every constant in the statement is already available from the imports.

| Module | Theorems | Usable | Sampled | Fixed tactic | Proved |
|---|---|---|---|---|---|
| Init.Data.List.Perm | 98 | 96 | 48 | simp | 3 |
| Init.Data.Nat.Lemmas | 420 | 411 | 68 | omega | 28 |
| Init.Data.Array.Lemmas | 850 | 769 | 38 | grind | 2 (support missing for 25) |
| Std.Data.HashMap.Lemmas | 682 | 622 | 31 | simp | 0 |
| Std.Data.DHashMap.Lemmas | 972 | 875 | 72 | grind | 0 (support missing for 20) |
| Std.Data.TreeMap.Lemmas | 993 | 861 | 28 | simp | 0 |

- The baseline leaves plenty unsolved, so there is room to see an improvement.
- One process on Std.Data.DHashMap.Lemmas peaked at 1.8 GB of RAM.
- `aleph-export-ir`, `aleph-ir ingest` (database schema 5) and `aleph-ir normal-forms` work on `Init.Data.List.Perm`.

Two traps found:

- **Tactic support can be missing.** `grind` and `omega` may fail with "Unknown constant" because the module's imports lack their support files. That is a setup failure, not a hard theorem. Section 7 handles it.
- **`aleph-blind-replay` refuses `Init` and `Std` targets** with `target-olean-reachable`, because they ship inside the toolchain. Use the kernel check in Appendix A for those.

Not checked: whether retrieved lemmas help (that is the experiment), Windows, Mathlib, and any GPU.

## 4. Inputs

Use the data you already have if it passes all of these. Otherwise export it again.

- Lean version is 4.35.0. The records use schema `export-ir-v2`.
- Database `PRAGMA user_version` is 5.
- No active declaration appears twice. Re-ingesting a changed declaration keeps both versions (open item F11b), so this must return no rows:

```sql
SELECT module, name, COUNT(*) FROM declaration
WHERE stale = 0 AND superseded_by IS NULL AND pending_generation IS NULL
GROUP BY module, name HAVING COUNT(*) > 1;
```

- Each target's `.olean` belongs to the same Lean build as the records.

If it returns rows, build a fresh database. You do not need to fix F11b first.

To export and ingest one module (Bash; repeat per module):

```bash
(cd fm/lean && lake build aleph-export-ir aleph-blind-replay)
(cd src/alephir && cargo build --release)
L="$(lean --print-prefix)/lib/lean"
fm/lean/.lake/build/bin/aleph-export-ir --pairs Init.Data.List.Perm \
  "$L/Init/Data/List/Perm.olean" --structured-names > perm.jsonl 2> perm.receipt
src/alephir/target/release/aleph-ir ingest --db fresh.sqlite --input perm.jsonl
src/alephir/target/release/aleph-ir normal-forms --db fresh.sqlite --limit 100000 --member-limit 100000 > nf.json
```

`--pairs` must come first. Proof bodies are not needed: `deps_value` lists the constants a proof uses even when the body is omitted. The memory cap is 2 GB by default; use `--max-memory 4G` if a large module stops early.

**Default corpus:** the `Init.Data.*` and `Std.Data.*` modules shipped with Lean 4.35.0. Export every module in their import closure, because those supply the lemmas. If your existing data is the Aleph library instead, you may use it, but name it in the frozen file and do not mix the two in one result.

## 5. Experiment design

**Target:** a non-internal theorem whose statement uses only constants from its module's imports.

**Memory for a target:** theorems in its module's import closure. Lean guarantees these come earlier. Lemmas from the target's own module are not used.

**Seven conditions plus a ceiling, on the same targets:**

| Name | Lemmas given to the tactics |
|---|---|
| N | None |
| M25, M50, M100 | 8 retrieved from 25%, 50%, 100% of the memory |
| R25, R50, R100 | 8 random from the same 25%, 50%, 100% |
| O (ceiling) | Up to 8 from `deps_value`, the lemmas the real proof used |

- Build the 25% and 50% memories by hashing module names with a fixed salt. Make them nested: 25% inside 50% inside 100%.
- Draw random lemmas with a fixed seed from the same statement-size quarter as the retrieved ones, so size is not the explanation.
- O reads the real proof, so it is only a ceiling. It must never influence M or R.

**Retrieval, version 1:** BM25 over the constant names in the statement, with ties broken by declaration name. `aleph_ir/infrastructure/retrieval_eval.py` already has `_const_names`, `_build_idf` and `_bm25_score`; reuse or move them. Its command-line tool scores retrieval and is not itself a retriever. `declaration_search_cli.py` calls an outside service, so do not use it.

**Leak rules:**

- The query may use only the target's statement. It may not use its name, proof, `deps_value`, `deps_direct` or documentation.
- Remove any lemma with the same L2a normal-form key as the target. Take keys from `aleph-ir normal-forms`; read the JSON totals to confirm nothing was cut off.
- L2a misses some twins (open item F15). So also remove lemmas whose statement closes the target by `exact` alone with no arguments.
- Remove generated and private helper names, such as `_simp_` and `_private`.
- Several versions of one theorem (Nat and Int, List and Array) are fair reuse. Report how many solved targets needed only one lemma, so a reader can judge this.

## 6. Freeze before testing

1. Put modules into families by their first three name parts, such as `Std.Data.HashMap`.
2. Assign whole families to development or test by hash. No family may be in both.
3. Pick 100 development and 500 test targets by hash, at most 60 per module.
4. Tune only on development targets: number of lemmas, step limits and tactic order.
5. Commit `frozen.json` with target names, statement hashes, salts, seeds, memory lists, tactic scripts, limits, the commit and the Lean version. Then run test once.

If fewer than 500 test targets qualify, use all of them and say so. Below 200, stop.

## 7. One attempt

Start from Appendix A. Keep its rule of loading only the module's imports. Add lemma lists, per-step timing and JSON output.

Every condition runs the same steps in the same order until one succeeds:

1. `intros; simp`
2. `intros; omega`
3. `intros; grind`
4. For each lemma: `intros; apply <lemma> <;> assumption`
5. `intros; simp [<lemmas>]`
6. `intros; grind [<lemmas>]`

Condition N stops after step 3.

- **Limit:** 10 CPU seconds in total per attempt, across all steps. Also set a fixed Lean heartbeat limit per step, chosen on development targets, so results repeat across machines. Kill the worker after 60 seconds of wall time.
- **Unusable lemmas:** one bad lemma makes `simp [...]` or `grind [...]` fail completely. Test lemmas one at a time and drop those the tactic rejects. Count the drops and charge the time. Treat M, R and O alike.
- **Missing tactic support:** before any attempt, record which tactics work with the target's imports. You may add the tactic's support module only if it does not import the target's module. Otherwise turn that tactic off for that target in every condition.
- **Success:** the proof has no `sorry` or unfinished part, Lean's kernel accepts it against the exact stored statement, and it uses only `propext`, `Quot.sound` and `Classical.choice`.
- **Second check:** confirm every counted success in a fresh process. For targets outside the toolchain, use `aleph-blind-replay replay ... --proof term-file:P --oracle O.json`.

These scripts are fixed and ours. If a model ever writes proofs, use `lake comparator` in its Linux sandbox instead: a model can redefine notation or turn off the kernel check.

**Record for every attempt:** target, module, family, condition, lemma names, step that worked, CPU seconds per step, retrieval seconds, peak RAM, outcome (`proved`, `failed`, `timeout`, `setup-failure`, `kernel-rejected`), and the axioms used.

## 8. Gates, in order

| Gate | Pass condition | If it fails |
|---|---|---|
| G1 Controls | `sorry` is never counted. 20 false statements (include `False` and `2 < 1`) are never proved. The target's own name is unknown in its environment | Stop; the harness is wrong |
| G2 Repeat | 40 development targets run twice give the same outcomes and lemma lists | Fix nondeterminism |
| G3 Ceiling | On development targets, O proves at least 5 percentage points more than R100 | Stop; the tactics cannot use lemmas, so a test result would mean nothing. Improve section 7 first |
| G4 Setup | Under 5% of attempts are `setup-failure` | Fix imports or tactic support |
| G5 Freeze | `frozen.json` is committed before any test attempt | Do not run test |

## 9. How to judge the result

**Measures:**

- Percentage of targets proved.
- Mean cost: CPU seconds including retrieval, counting each unproved target as 20 seconds (twice the limit).
- One-time cost of building the index, reported separately and per target.

Compare conditions target by target. Get 95% intervals from 10,000 bootstrap samples that resample whole modules, because theorems in one module are alike.

| Result | Requirement |
|---|---|
| **Supported** | M100 proves at least 5 points more than R100, with an interval above zero; M100 costs less than both N and R100, with intervals below zero; and M100 proves more than M25, with an interval above zero |
| **Reuse without growth** | The first two hold, but M100 does not beat M25 |
| **Not supported** | M100 does not beat R100 |
| **Unclear** | Anything else. Report the intervals; do not add targets until it passes |

Also report results by family, every target M100 lost that N or R100 proved, and results without targets solved by a single lemma.

A "supported" result covers these libraries, tactics and limits only. It does not show that all learning is cheap or that the method discovers new mathematics.

## 10. Time, machine and deliverables

At most 500 targets × 8 conditions × 10 seconds = 40,000 CPU seconds. That excludes start-up, the second check and development runs.

| Workers | Upper limit for the test run |
|---|---|
| 4 | 2 h 47 min |
| 8 | 1 h 23 min |
| 12 | 56 min |

- Start with 4 workers and allow 2 GB of RAM each. Add workers only while free RAM stays above 4 GB. Set `LEAN_NUM_THREADS=1`.
- Group targets by module so each worker loads its imports once.
- Close other programs for the timed run. Record the CPU, RAM and operating system.
- On Windows, use WSL2. Everything in section 3 was checked on Linux only.
- If the machine is too busy, use GitHub Actions. This repository is public, so its standard 4-core, 16 GB runners are free. Keep all conditions for a target on the same runner type.

Put the work in `omega_engine/alephir/experiments/lemma_reuse/`:

- `frozen.json`, the runner, the retriever and the analysis script
- `results/attempts.jsonl.gz`, one row per attempt
- `RESULTS.md`: the verdict first, then the table, intervals, failures, limits and exact commands
- Tests for the G1 controls, the leak rules and nested memories

Build order: (1) check inputs, (2) runner and G1, (3) retriever and leak tests, (4) development run with G2 to G4, (5) freeze, (6) test run, (7) second check and `RESULTS.md`, (8) open a pull request for review.

## 11. What comes after

- **Supported:** repeat on a Mathlib slice with a new frozen file. Then add one small untrained model as another condition, with the same targets, limits and checks. Train only if the untrained model or its failures show a specific gap.
- **Reuse without growth:** improve retrieval on development targets, then freeze new test families.
- **Not supported:** compare M100 with O. If O is much better, retrieval is the problem. If not, the tactics are.

| Old phase | Decision |
|---|---|
| 11 Dataset | Rework. Export from the existing database, after fixing F11b and F15 |
| 12 Verifier | Replace with `lake comparator` and the existing AlephIR replay |
| 13 Baselines | Rework around theorems proved and cost |
| 14 Training | Hold until this experiment is supported |
| 15 Closed loop | Hold. Drop the LightGBM router; try the cheapest method first |

F11b and F15 are described in `reviews/alephir-phases-07-10/acceptance-1876.md`. They block training data, not this experiment.

## Appendix A: tested starting point

Save as `Probe.lean`. Example: `lean --run Probe.lean Init.Data.Nat.Lemmas 6 "intros; omega"` should report 68 tried and 28 proved. The script `sorry` should report 0 proved.

It is a probe, not the finished runner: it has no lemma lists, timing, CPU limit or fresh-process check.

```lean
import Lean
/-! Feasibility probe for the lemma-reuse experiment. Lean 4.35.0 only.
For one module M: import only M's own imports, read theorem statements from M's stored
file, try one tactic script per theorem, then have the kernel check the resulting proof.
  lean --run Probe.lean <Module> <stride> "<tactic script>"   -- every stride-th theorem
It never puts M itself in the environment, so a target cannot be proved by its own name. -/
open Lean Meta Elab Term Tactic

unsafe def probe (mod : Name) (stride : Nat) (script : String) : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let f ← findOLean mod
  let mut data := (← readModuleData f).1
  let priv := f.addExtension "private"
  if ← priv.pathExists then
    let parts ← readModuleDataParts #[f, f.addExtension "server", priv]
    data := (parts.back?.map (·.1)).getD data
  let env ← importModules (data.imports.map fun i => { module := i.module, importAll := true }) {} (loadExts := true)
  let mut thms := 0; let mut usable := 0; let mut tried := 0
  let mut proved := 0; let mut unknownConst := 0; let mut kernelBad := 0
  for c in data.constants do
    let .thmInfo t := c | continue
    if t.name.isInternal then continue
    thms := thms + 1
    if env.contains t.name || t.type.getUsedConstants.any (!env.contains ·) then continue
    usable := usable + 1
    if usable % stride != 0 then continue
    tried := tried + 1
    let act : MetaM (Bool × String) := do
      let .ok stx := Parser.runParserCategory (← getEnv) `tactic ("(" ++ script ++ ")") | return (false, "parse error")
      try
        let g ← mkFreshExprMVar t.type
        let rest ← (Tactic.run g.mvarId! (evalTactic stx)).run' {}
        let v ← instantiateMVars g
        if !rest.isEmpty || v.hasExprMVar || v.hasSorry then return (false, "incomplete")
        -- kernel check of the exact stored statement, then the axiom list
        let n := `probe_target
        addDecl (.thmDecl { name := n, levelParams := t.levelParams, type := t.type, value := v })
        let ax ← collectAxioms n
        let bad := ax.filter fun a => !#[``propext, ``Quot.sound, ``Classical.choice].contains a
        return (bad.isEmpty, if bad.isEmpty then "" else s!"axioms {bad}")
      catch e => return (false, (← e.toMessageData.toString))
    let ctx : Core.Context := { fileName := "probe", fileMap := default, maxHeartbeats := 20000 * 1000 }
    let (ok, why) ← try let (r, _) ← (act.run').toIO ctx { env := env }; pure r catch e => pure (false, toString e)
    if ok then proved := proved + 1
    else if (why.splitOn "Unknown constant").length > 1 then unknownConst := unknownConst + 1
    else if (why.splitOn "(kernel)").length > 1 then kernelBad := kernelBad + 1
  IO.println s!"{mod}: theorems {thms}, usable {usable}, tried {tried}, proved {proved}, tactic-support-missing {unknownConst}, kernel-rejected {kernelBad}"

unsafe def main : List String → IO Unit
  | [m, s, t] => probe m.toName s.toNat! t
  | _ => IO.eprintln "usage: lean --run Probe.lean <Module> <stride> \"<script>\""
```
