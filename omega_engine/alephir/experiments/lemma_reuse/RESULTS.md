# Lemma reuse: stopped at gate G3

AuthorityEffect: None.

**Verdict: no result.** The experiment stopped before the test run. On 100 development targets
the ceiling condition O proved 5 and random lemmas R100 proved 1. G3 asks for a gap of at
least 5 points; the gap is 4. No test target was run and nothing was frozen.

This says nothing yet about whether retrieved lemmas help. It says these fixed tactics can
barely use lemmas, even the ones taken from the real proof.

## Development run (100 targets, 800 attempts)

| Condition | N | M25 | M50 | M100 | R25 | R50 | R100 | O |
|---|---|---|---|---|---|---|---|---|
| Proved | 0 | 2 | 1 | 1 | 0 | 0 | 1 | 5 |

| Gate | Result |
|---|---|
| G1 controls | pass: 21 false statements never proved, `sorry` and `native_decide` refused, on 3 modules; own name absent |
| G2 repeat | pass: all 800 attempts run twice, same outcome, lemma list and winning step |
| G3 ceiling | **fail**: O 5%, R100 1% |
| G4 setup | 0% `setup-failure`; 11 targets had `grind` off and 1 had `omega` and `grind` off, in every condition |
| G5 freeze | not reached |

## Why the ceiling is low (observations, not tested fixes)

- 17 of 100 targets gave O no lemma at all.
- The real proofs of 38 targets use a lemma from the target's own module, which the design excludes.
- Most `apply` steps fail to unify. Real proofs mostly rewrite with lemmas; the step list has no `rw`.
- The dev families drawn by hash are mostly `UInt`, `DTreeMap` and `DHashMap`.
  N proving 0 of 100 matches section 3 of the plan for the `Std` maps.

## Harness check

On every sixth usable theorem of `Init.Data.Nat.Lemmas` the runner's condition N proves 30
of 68; Appendix A with `intros; omega` alone proves 28. So the zero above is the targets,
not the runner.

## Departures from the plan and limits

- Heartbeats per step: 20000 (Lean's option unit). A first run used 200 by mistake, which is
  1000 times below Lean's default; those numbers were discarded and are not in the results file.
- Support imports: `Init.Grind`, `Init.Omega` and everything they import, each added only if
  it does not import the target's module. This is wider than "the tactic's support module".
- Targets include some generated theorems (for example `*.congr_simp`).
- Outcome `kernel-rejected` (3 targets in most conditions) is `grind` output that needs a
  constant the imports lack.
- The second check in a fresh process was not run; it belongs to the test run.
- `analyze` does not yet report results by family or without one-lemma solves.

## Machine

4 cores (Intel Xeon 2.10 GHz), 15 GB RAM, Linux 6.18, Lean 4.35.0, 3 workers.
Peak worker memory 1.9 GB. Largest attempt 4.1 CPU seconds. Dev run about 2 minutes.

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
$M run --jobs $X/jobs --out $X/dev1 --split dev
$M analyze $X/dev1/*.jsonl
python3 -m pytest -q experiments/lemma_reuse/tests
```

Attempts: `results/dev_attempts.jsonl.gz`. Targets: `results/dev_selection.json`.
