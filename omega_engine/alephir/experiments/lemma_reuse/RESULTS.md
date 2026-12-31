# Lemma reuse: test result is **Unclear**

AuthorityEffect: None.

**Verdict: Unclear** (the frozen rule in `frozen.json`). Retrieved lemmas beat random lemmas
and cost less, but by 2.4 points, under the 5 the plan requires. Growth with more memory is
not shown.

## Test run (500 targets, 101 modules, 4000 attempts)

| Condition | N | M25 | M50 | M100 | R25 | R50 | R100 | O |
|---|---|---|---|---|---|---|---|---|
| Proved % | 13.4 | 15.0 | 15.8 | 16.2 | 13.6 | 13.6 | 13.8 | 15.0 |
| Mean cost, CPU s | 17.32 | 17.02 | 16.86 | 16.78 | 17.28 | 17.28 | 17.24 | 17.01 |

| Difference | Value | 95% interval (module bootstrap, 10,000) |
|---|---|---|
| M100 - R100 proved, points | +2.4 | +1.0 to +4.0 |
| M100 - N proved, points | +2.8 | +1.1 to +4.9 |
| M100 - M25 proved, points | +1.2 | -0.2 to +3.0 |
| M100 - N cost, s | -0.54 | -0.95 to -0.22 |
| M100 - R100 cost, s | -0.46 | -0.78 to -0.20 |
| O - R100 proved, points | +1.2 | +0.2 to +2.4 |

## Rerun with the corrected random baseline (after the result was seen)

A review found that the published run matched R to M's statement-size quarters before the
leak filter, not after it. The filter changed M100's list on 69 targets and R100's on none,
and 25 targets ended with different quarters. R now draws in the runner, one lemma per
surviving M lemma from the same quarter. Same 500 targets, `frozen_rerun.json`, post hoc.

| Condition | N | M25 | M50 | M100 | R25 | R50 | R100 | O |
|---|---|---|---|---|---|---|---|---|
| Original, proved % | 13.4 | 15.0 | 15.8 | 16.2 | 13.6 | 13.6 | 13.8 | 15.0 |
| Rerun, proved % | 13.4 | 15.0 | 15.8 | 16.2 | 13.6 | 13.8 | 13.8 | 15.0 |

- Verdict unchanged: **Unclear**. M100 - R100 is +2.4 points (+1.0 to +4.0), M100 - M25 +1.2
  (-0.2 to +3.0), as before. Quarter mismatches: 0.
- 96 of 96 successes confirmed in a fresh process.
- 3 non-R attempts that were `failed` before were `timeout` this time (near the 10 s CPU
  limit). No proved count moved outside R.
- The same review found that a restarted run could skip conditions and that `--wall` could
  override the frozen limit. Both are fixed with tests. The published run was not affected:
  all 500 targets have eight rows and it used the default 60 s.

To reproduce the original run, check out commit `1bccd0e065`; the current code refuses
`frozen.json` because the code hashes differ.

## What limits how far to read it

- **O is not a ceiling.** M100 proved more than O. O takes the real proof's lemmas in name
  order and keeps 8, with no ranking, so it can drop the ones that matter.
- **The gain is mostly one-lemma reuse.** 17 targets were solved by a single lemma in some
  condition. Without them M100 - R100 is +0.6 points (0.0 to +1.4).
- **The gain is in a few families:** `Nat` (48% against 36%), `String`, `BitVec`, `Int`,
  `SInt`. The `Std` map and set families show almost none.
- M100 lost no target that N or R100 proved.
- Index build: 19 CPU s for 303 memories, 0.04 s per target. Per-query retrieval is in each cost.

## Checks

| Gate | Result |
|---|---|
| G1 controls | pass: 21 false statements never proved, `sorry` and `native_decide` refused, on 3 modules |
| G2 repeat | pass: 800 development attempts twice, same outcome, lemma list and winning step |
| G3 ceiling | first recipe **failed** (O 5, R100 1 of 100). Tuned recipe: O 21, R100 13. On 100 other development targets: O 20, R100 15 |
| G4 setup | pass: 0% on development, 4 of 4000 test attempts |
| G5 freeze | `frozen.json` committed and pushed before the test run; the runner refuses a test run without a matching committed copy |
| Second check | 95 of 95 distinct (target, winning script) pairs confirmed, each in a fresh process |

Test tactic support: `grind` off for 124 targets, `omega` and `grind` for 19, in every condition.

## Tuning, on development targets only

The first step list (section 7 of the plan) failed G3. The frozen list (`v2` in
`lemma_reuse.py`) adds `simp_all`, case or extensionality splitting, `rw` in both directions,
and adding the lemma as a hypothesis. Each new closer used with lemmas also has a lemma-free
step in condition N. 16 lemmas did no better than 8, so 8 stayed. The tuning aimed at the gate,
so the development gap overstates the ceiling, as the test O row shows.

## Harness check

On every sixth usable theorem of `Init.Data.Nat.Lemmas` the runner's condition N proves 30
of 68; Appendix A with `intros; omega` alone proves 28. So N proving 0 under the first recipe came from the targets,
not the runner.

## Departures from the plan and limits

- Heartbeats per step: 20000 (Lean's option unit). A first development run used 200 by mistake, which is
  1000 times below Lean's default; those numbers were discarded and are not in the results file.
- Support imports: `Init.Grind`, `Init.Omega` and everything they import, each added only if
  it does not import the target's module. This is wider than "the tactic's support module".
- Targets include some generated theorems (for example `*.congr_simp`).
- Outcome `kernel-rejected` (6 to 10 test targets per condition) is `grind` output that needs a
  constant the imports lack.
- The second check re-runs the winning script in a fresh process. `aleph-blind-replay` does not
  apply: every target is in the toolchain.
- "Beat" in the verdict means the whole interval is above zero (below for cost); this was fixed
  in `frozen.json` before the test.
- A CPU limit is checked between steps, so one attempt reached 13.3 s; it counts as a timeout.

## Machine

4 cores (Intel Xeon 2.10 GHz), 15 GB RAM, Linux 6.18, Lean 4.35.0, 3 workers.
Peak worker memory 1.9 GB. Nothing else was built during the test run.

## Commands

From `omega_engine/alephir`, with Lean 4.35.0 on `PATH`, `$X` = a scratch folder:

```bash
# corpus: every module in the import closure of Init.Data.* and Std.Data.* (833)
(cd ../../fm/lean && lake build aleph-export-ir)
(cd ../../src/alephir && cargo build --release)
#   per module M:  aleph-export-ir --pairs --structured-names M <olean> > $X/out/M.jsonl 2> $X/out/M.receipt
cat $X/out/*.jsonl > $X/all.jsonl
aleph-ir ingest --db $X/fresh.sqlite --input $X/all.jsonl
aleph-ir normal-forms --db $X/fresh.sqlite --limit 100000 --member-limit 100000 > $X/nf.json
M="python3 -m experiments.lemma_reuse.lemma_reuse"
$M corpus --exports $X/out --out $X/corpus.json
$M census --modules $X/data_modules.txt --out $X/census      # the 681 Init.Data.* / Std.Data.* modules
$M select --corpus $X/corpus.json --census $X/census --out $X/selection.json
$M controls --corpus $X/corpus.json --out $X/controls
$M jobs --corpus $X/corpus.json --selection $X/selection.json --normal-forms $X/nf.json --splits dev --out $X/jobs
$M run --jobs $X/jobs --out $X/dev1 --split dev     # add --recipe v2 to controls and jobs
$M jobs ... --splits test --recipe v2 --out $X/jobs_test
$M freeze --corpus $X/corpus.json --selection $X/selection.json --jobs $X/jobs_test \
          --commit <code commit> --out experiments/lemma_reuse/frozen.json   # then commit it
$M run --jobs $X/jobs_test --out $X/test --split test
$M verify $X/test/*.jsonl --jobs $X/jobs_test --split test --out $X/verify
$M analyze $X/test/*.jsonl
python3 -m pytest -q experiments/lemma_reuse/tests
```

Results: `results/attempts.jsonl.gz` (test), `results/analysis.json`, `results/second_check.json`,
`results/dev_attempts.jsonl.gz` (first-recipe development run), `results/dev_selection.json`.
