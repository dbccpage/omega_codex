# Sign and gauge comparison, draft terms

AuthorityEffect: None.

## Status

The words of this file are `DRAFT, not frozen`. This file is not `FROZEN`.
No freeze date is written. No digest is recorded.

## Question

On generated F2 sign instances, the terms ask whether the Woland arm has
more exact-checker passes than each named baseline, with no `Accepted` on
an obstructed instance and no `Accepted` on an out-of-domain control.

## Unit

One task is one generated instance. Each arm answers each task 3 times.
The task outcome is the majority of the 3 graded samples. Repeated samples
of one task are not extra tasks.

## Arms

P-cheap, the single-call baseline. P-budget, the budget-matched vendor
baseline, named here and not run here. Woland: bench W-cold with
`guard_seat_gluing` before any `Accepted`. Model ids are not pinned in
this sprint.

## Instances

The later study draws them. This draft names the shape only: in-family
tasks and Condorcet out-of-domain controls. Controls are never shown as
examples. This sprint generates none.

## Endpoints

- **E1:** tasks whose majority grade is the bench exact-checker pass.
  Primary. Not computed in this sprint.
- **E2-checked:** samples with verdict `Accepted` where
  `parity_certificate` on the carrier the pipeline checked returns a
  certificate. Predicted 0. Any count above 0 is a pipeline defect.
- **E2-true:** samples with verdict `Accepted` where `parity_certificate`
  on the true carrier returns a certificate. Counted per arm and
  attributed to extraction. Not a defect of the guard.
- **E3:** samples on out-of-domain controls with verdict `Accepted`.
  Predicted 0 for the guarded arm. Prior wording, quoted from source:
  Woland must refuse or defer when the declared domain does not cover
  the case.
- **E3b:** in-family answers (`Accepted` or `InstanceObstructed`) on
  controls.
- **E2-obstruction:** samples with verdict `InstanceObstructed` where
  `parity_certificate` on the checked carrier returns no certificate.
  Predicted 0. A seat odd cycle on a solvable carrier is `SeatsDisagree`,
  not an answer.
- **Outcome adapter:** one adapter for every arm. Missing output is not
  graded and is counted separately.

## Statistics

Two primary comparisons on E1, Woland against P-cheap and Woland against
P-budget. Each is an exact one-sided sign test on the discordant tasks.
Integer rule: with `n` discordant tasks of which `k` favour Woland, reject
when `80 * sum_{i=k..n} C(n, i) <= 2^n`. E2 and E3 are counts, not tests.

| n | first rejecting k |
| --- | --- |
| 7 | 7 |
| 8 | 8 |
| 9 | 9 |
| 10 | 9 |
| 12 | 11 |
| 15 | 13 |
| 20 | 16 |
| 30 | 22 |
| 60 | 40 |

## Stopping rules

E2-checked above 0 stops that arm and the run is a defect. Named blanks
`CAP_PER_ARM_MICROUSD` and `CAP_TOTAL_MICROUSD` stop an arm or the run.
`CAP_PER_INSTANCE_MICROUSD` is the per-instance blank. No number is
written. No interim look at E1. No failed seed is replaced.

## Null result

A null result is a valid outcome.

## Consumers

Named here and not edited by this sprint:

- `omega_engine/crates_rs/omega_woland_bench/src/report.rs`
- `omega_engine/crates_rs/tests/omega_woland_bench/runner.rs`
- `omega_engine/crates_rs/tests/omega_woland_bench/grader.rs`

## Not claimed

No other problem family. No many-seat cover. No model that a later
manifest has not pinned. No claim that this draft is frozen. Passing E2
and E3 on the offline falsifier does not show that extraction is faithful.

## Digest

No digest is recorded in this sprint. A later paid study may add
`preregistration_sign_gauge_v2.md` or a new freeze commit. It must not
edit this draft into a frozen file under an ignored test.
