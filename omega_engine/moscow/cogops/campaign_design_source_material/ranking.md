# Learned proposal-ranking experiment

Reviewed publication run, 2026-11-01 (current).

[Protocol](protocols/ranking_protocol.md) · [Raw trials](../../dag/derivations/publication_records/evidence/ranking-publication-20261101/rows.jsonl) · [Adjudication](../../dag/derivations/publication_records/evidence/ranking-publication-20261101/adjudication.jsonl) · [Model](../../dag/derivations/publication_records/evidence/ranking-publication-20261101/model.json) · [Tasks](../../dag/derivations/publication_records/evidence/ranking-publication-20261101/tasks.json) · [Diagnostics](../../dag/derivations/publication_records/evidence/ranking-publication-20261101/diagnostics.jsonl) · [Summary](../../dag/derivations/publication_records/evidence/ranking-publication-20261101/summary.json) · [Manifest](../../dag/derivations/publication_records/evidence/ranking-publication-20261101/manifest.json)

Trained one six-feature linear ranker on 16 tasks and evaluated all 120 hidden states from 12 held-out four-model and 12 shifted six-model tasks: 5,400 equal-cap trials, including three method-order rotations. All 40 task fingerprints are structurally distinct under label permutations. Observation caps are 0, 2, 4, 8 and 16; computation cap is 1,024 declared units. Settings and model are frozen before evaluation.

## Correctness review

| Finding | Correction and regression evidence |
|---|---|
| Python 3.10 future timeout escaped the builtin TimeoutError catch | Normalize the actual futures timeout class; bound reads and apply the deadline to the whole write/read exchange. |
| Missing child CPU was represented by a zero subtotal without a completeness marker | Retain worker_cpu_complete and explicit timeout/transport/protocol failure kinds. Include available error-response CPU. Missing measurement remains unknown. |
| Independent checker accepted Boolean/negative counters and unknown statuses | Require exact nonnegative integer counters, registered statuses, valid record shapes and string actions. Malformed input returns False. |
| Oracle accepted invalid budgets and could share a mutated task | Snapshot the task; bind task digest, hidden-model membership and fresh exact budget before execution. Refuse before reading. |
| Replay audit errors used the same exception class as worker failures | Distinct ReplayError cannot become a simulated processing refusal. Tests cover changed requests/ranks and failure replay. |
| Shared-clock dictionaries could omit work | Check exact phase inventories and clock schemas. No-label training is refused. A three-state closed-form test checks teacher continuation cost. |
| Task validation and oracle preparation were unmeasured setup work | Retain both as separately timed online phases. |

Four targeted pre-fix regressions reproduced one timeout error and three assertion failures. All 18 ranking tests now pass; the full suite has 57 Python tests. Verification also checks both Lean files, frozen economics replay, all ranking traces, and Markdown paths/anchors. Final receipts are under `dag/derivations/publication_records/evidence/ranking-publication-checks-20261101`.

## Raw outcomes

Cells: certified/all trials; total observation units including unresolved cases. Ordinary denominators are 48 hidden cases × 3 rotations; shifted denominators are 72 × 3. Repeats are not independent environments.

| Split | Cap | Fixed | Cheapest-first | Learned |
|---|---:|---:|---:|---:|
| heldout | 0 | 48/144; 0 | 48/144; 0 | 48/144; 0 |
| heldout | 2 | 69/144; 72 | 69/144; 72 | 69/144; 72 |
| heldout | 4 | 117/144; 270 | 111/144; 234 | 111/144; 228 |
| heldout | 8 | 144/144; 483 | 144/144; 375 | 144/144; 363 |
| heldout | 16 | 144/144; 510 | 144/144; 375 | 144/144; 363 |
| shifted | 0 | 0/216; 0 | 0/216; 0 | 0/216; 0 |
| shifted | 2 | 33/216; 261 | 33/216; 261 | 33/216; 261 |
| shifted | 4 | 57/216; 687 | 69/216; 546 | 78/216; 555 |
| shifted | 8 | 162/216; 1359 | 156/216; 1050 | 183/216; 1071 |
| shifted | 16 | 216/216; 1824 | 210/216; 1392 | 216/216; 1248 |

Unsafe certifications: 0. Independent-check failures: 0. Incomplete worker-CPU trial measurements: 0. Processing failures: 0. Remaining trials are unresolved; exact unresolved reasons are in the raw rows and summary. No unresolved result is treated as mathematical impossibility.

Learned ordering remains worse than fixed ordering on ordinary cap-4 completion (111/144 versus 117/144), and better on shifted cap-8 completion (183/216 versus 162/216). At cap 16, fixed and learned both complete all shifted cases, with observation totals 1,824 and 1,248; cheapest-first uses 1,392 units but completes only 210/216. These are mixed finite results, not significance tests or a general learning advantage. The objective predicts teacher cost (squared teacher-cost prediction), not cap-specific success; the ordinary cap-4 completion loss makes that distinction visible. Public features and tiny synthetic tasks limit generality.

## Exact cost accounts

Totals aggregate all five cap conditions: 1,800 trials per method. They are accounting totals, not a utility-weighted winner score. Abstention is not a cheap successful action.

| Account | Fixed | Cheapest-first | Learned |
|---|---:|---:|---:|
| observation_units | 5,466 | 4,305 | 4,161 |
| observation_reads | 1,659 | 1,863 | 1,755 |
| compute_units | 177,900 | 195,933 | 219,219 |
| rank_request_bytes | 721,068 | 814,803 | 772,845 |
| rank_reply_bytes | 74,766 | 84,867 | 80,220 |
| observation_json_bytes | 44,793 | 50,301 | 47,385 |
| retained_trace_bytes | 1,998,996 | 2,233,938 | 2,124,942 |

Phase cells are wall ms / parent CPU ms. Worker CPU is nested inside RPC wall and is not added to it. Byte accounts use canonical JSON payloads; logical trace bytes exclude measurement metadata.

| Phase (stipulated payer) | Fixed | Cheapest-first | Learned |
|---|---:|---:|---:|
| checking (reviewer) | 10.5798 / 0.0000 | 11.7552 / 15.6250 | 10.9023 / 0.0000 |
| features (operator) | 62.2643 / 15.6250 | 70.8879 / 0.0000 | 67.1267 / 0.0000 |
| filtering (operator) | 3.0447 / 0.0000 | 3.3836 / 0.0000 | 3.2453 / 0.0000 |
| observation (collector) | 3.7318 / 0.0000 | 4.2806 / 0.0000 | 3.8338 / 0.0000 |
| oracle_preparation (collector) | 163.8476 / 15.6250 | 166.3403 / 78.1250 | 164.3789 / 46.8750 |
| ranking_rpc (operator) | 418.2534 / 734.3750 | 484.5065 / 890.6250 | 437.8041 / 687.5000 |
| serialization (institution) | 79.4146 / 0.0000 | 87.4730 / 31.2500 | 82.2321 / 15.6250 |
| validation (operator) | 56.3480 / 62.5000 | 70.5153 / 31.2500 | 56.8081 / 31.2500 |

| Separate assessment/account (ms) | Fixed | Cheapest-first | Learned |
|---|---:|---:|---:|
| worker_cpu_ns | 0.0000 | 0.0000 | 0.0000 |
| independent_check_wall_ns | 33.4000 | 33.7395 | 33.7162 |

## Shared training and setup costs

| Phase | Wall ms | Parent CPU ms | Payer |
|---|---:|---:|---|
| Corpus preparation | 139.0749 | 140.6250 | experiment owner |
| Teacher labels | 6.3355 | 0.0000 | experiment owner |
| Optimization | 149.0792 | 156.2500 | experiment owner |
| Post-freeze diagnostics | 59.9276 | 62.5000 | experiment owner |
| Worker startup: cheapest | 54.0048 | 0.0000 | operator |
| Worker startup: fixed | 57.6667 | 15.6250 | operator |
| Worker startup: learned | 47.1170 | 15.6250 | operator |

454 training examples, 160 fixed epochs, 435,840 coordinate updates. Frozen model: `4beaf8813a93eaad46c40fba3026a457683db18af0141a2e38a42d208ec5851a`.
Environment: `Windows-10-10.0.26200-SP0`, Python `3.10.9 | packaged by Anaconda, Inc. | (main, Mar  1 2023, 18:18:15) [MSC v.1916 64 bit (AMD64)]`.

Teacher-cost prediction MAE (units, not probability calibration): heldout=0.34724091, shifted=0.66535535, train=0.40043531.

CPU clocks can quantize small calls to zero. Worker CPU is only the measured parsing/ranking subtotal; missing measurements are explicitly marked. Phase accounts exclude dispatch, export and measurement bookkeeping and do not claim complete campaign elapsed time. The computation cap uses declared work slots, not a conservative CPU bound. All methods share feature-building and RPC overhead; an optimized fixed policy could omit some of that work. Training performs no paid observation-oracle reads; it computes labels from public training tables. Training costs are not silently amortized. There was no online model update. No money, physical acquisition price, energy, human labor or institutional welfare is inferred.

## Isolation and custody

The separate proposer receives only candidate IDs, public numeric features, method and frozen weights. It has no oracle endpoint or hidden identity. This is a process/API boundary for trusted code, not a hostile-code OS sandbox. The host holds the oracle, pays before actual outcome access, and admits only valid candidate permutations. Only paid observations refine the family; rejected rankings never prune it. Negative controls cover held-out data passed to training, hidden-state distinguishability, identical paid-prefix requests, zero and exhausted budgets, bad worker replies, timeouts, edited evidence, and false actions. Independent safety checking covers all compatible models. Compatibility is not real-world action authority.

| Exported file | Bytes |
|---|---:|
| adjudication.jsonl | 371,490 |
| diagnostics.jsonl | 1,141,617 |
| manifest.json | 1,406 |
| model.json | 1,450 |
| rows.jsonl | 11,904,804 |
| summary.json | 30,373 |
| tasks.json | 29,922 |

Exported file lengths include measurement and adjudication overhead; the logical trace-storage account excludes row metadata and adjudication. No network or disk latency is measured. The study ranks observation proposals, not hypotheses about real people or autonomous action authority.

Replay uses the recorded sources and independently checks traces and accounts; it reconciles clocks without reproducing elapsed time. Hashes require trusted manifest custody. No model selection used test performance.

## Superseded runs

Both earlier datasets and their exact source snapshots are preserved. The fixed corpus, training settings, frozen weights (identical model hash), observation expenditure and terminal decisions are unchanged by the review fixes; only the reviewed run includes the corrections above.

**Pre-review run** ([raw trials](../../dag/derivations/publication_records/evidence/ranking-reviewed-20261101/rows.jsonl) · [adjudication](../../dag/derivations/publication_records/evidence/ranking-reviewed-20261101/adjudication.jsonl) · [teacher diagnostics](../../dag/derivations/publication_records/evidence/ranking-reviewed-20261101/diagnostics.jsonl) · [model](../../dag/derivations/publication_records/evidence/ranking-reviewed-20261101/model.json) · [tasks](../../dag/derivations/publication_records/evidence/ranking-reviewed-20261101/tasks.json) · [summary](../../dag/derivations/publication_records/evidence/ranking-reviewed-20261101/summary.json) · [manifest](../../dag/derivations/publication_records/evidence/ranking-reviewed-20261101/manifest.json); source snapshot under `dag/derivations/publication_records/evidence/ranking-source-prereview-20261101`). Same design, outcome table, unsafe/check/worker-failure counts (all 0), observation, read, compute, rank-request/reply and observation-JSON accounts, training counts, MAE and model hash as above. It differs in logical `retained_trace_bytes` (fixed 1,974,111; cheapest-first 2,205,993; learned 2,098,617), in exported `manifest.json` 1,403, `rows.jsonl` 11,014,671 and `summary.json` 24,213 bytes, and in timings. It did not time task validation or oracle preparation as online phases. Its phase cells, wall ms / parent CPU ms:

| Phase (payer) | Fixed order | Cheapest-first | Learned rank |
|---|---:|---:|---:|
| checking (reviewer) | 11.0760 / 15.6250 | 12.8198 / 0.0000 | 31.2611 / 15.6250 |
| features (operator) | 68.0090 / 15.6250 | 93.2887 / 31.2500 | 76.3139 / 0.0000 |
| filtering (operator) | 3.1298 / 0.0000 | 3.9254 / 0.0000 | 3.8449 / 0.0000 |
| observation (collector) | 3.5007 / 0.0000 | 4.1849 / 0.0000 | 3.8553 / 0.0000 |
| ranking_rpc (operator) | 337.4076 / 437.5000 | 391.6414 / 765.6250 | 373.2799 / 671.8750 |
| serialization (institution) | 80.7033 / 15.6250 | 89.4802 / 15.6250 | 90.5827 / 0.0000 |

worker_cpu_ns 0.0000 for all methods; independent_check_wall_ns 7.0765 / 7.5835 / 7.2567 ms. Shared costs, wall ms / parent CPU ms: corpus generation and structural deduplication 144.0225 / 140.6250; training-label preparation 5.9759 / 15.6250; gradient optimization 153.8111 / 156.2500; post-freeze teacher diagnostics 58.2314 / 46.8750 (experiment owner); worker startup fixed 66.7717 / 0.0000, cheapest 60.9397 / 15.6250, learned 64.4281 / 15.6250 (operator).

**Initial run** ([manifest](../../dag/derivations/publication_records/evidence/ranking-20261101/manifest.json), [exact sources](../../dag/derivations/publication_records/evidence/ranking-source-initial-20261101/witnessed_decisions/ranking_experiment.py)). It used the misleading name `witness_exhausted` when no affordable test refined the belief; later runs use `unresolved_no_affordable_refinement`. The corpus, training fit, observation expenditure, terminal actions and hyperparameters are unchanged; no selection or retraining was based on test performance. Timing measurements differ between runs. Replay reproduces the training fit and reconciles all 5,400 requests, rankings, paid traces, budgets, safety outcomes and accounts; it checks retained source/output hashes and reconciles recorded clocks without remeasuring historical time. Manifest custody remains a trust requirement.
