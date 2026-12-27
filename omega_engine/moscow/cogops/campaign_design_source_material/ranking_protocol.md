# Learned observation-proposal ranking protocol — 2026-11-01

This protocol precedes the recorded run. It studies learned ordering of observation
proposals in a finite synthetic system. It does not model biological intuition.
The original `intuition.py` cached-order illustration remains historical and unchanged.
The experiment uses only local standard-library Python. No model provider or cloud
service is used; no engine build is required.

## Frozen design

Corpus seed 811 generates 16 training tasks, 12 held-out tasks from the same generator,
and 12 shifted tasks. Training and ordinary held-out tasks have four models and
overlapping action menus. Shifted tasks have six models and singleton action menus.
Every model has a private permitted action. Each task has four random deterministic
tests and one price-six identity test; all prices are positive integers from one to
six. Instrument labels are assigned after shuffling tables. Some ordinary tasks
have a common zero-observation action; these cases remain in the results.

Deduplication canonicalizes tasks under permutations of model, action, instrument
and outcome labels, including prices. Canonical fingerprints must be unique across
all splits. This excludes renamed copies but does not establish broad distributional
independence. Both ordinary and shifted test tasks remain synthetic and small.

The teacher enumerates nonterminal beliefs in training tasks. For each refining test,
its target is test price plus the size-weighted optimal continuation cost, divided
by 24. The uniform weighting is a specified synthetic design measure, not an inferred
prior about reality. The teacher uses public outcome tables, not realized hidden
states or physical observations. Label preparation is measured and charged separately.

The learner fits six linear weights by 160 full-batch gradient steps, learning rate
0.2 and L2 gradient term 0.002, initialized at zero. These settings and the features
are fixed before evaluation. Features are bias, price/6, outcome-collision fraction,
fraction of model mass in action-terminal fibers, number of fibers/model count,
and largest-fiber/model count. Lower predicted teacher cost ranks first. Scores
are uncalibrated cost estimates, not probabilities. No hyperparameter selection,
early stopping, or test-set refitting is performed.

The training API refuses nontraining records. Frozen model weights and training
fingerprints are retained; replay reproduces them from the training split. Post-freeze
teacher diagnostics retain every feature, label and prediction on all three splits.
Their preparation costs are reported as shared assessment work and never feed updates.

## Observation-access boundary

The ranker runs in a persistent separate Python process with `-I`. Each request
contains exactly method, frozen weights, and candidate IDs with six numeric features.
It receives no hidden identity, fixture ID, action/outcome table, oracle object,
filesystem path to data, expected answer, or adjudication record. The trusted worker
imports only JSON, system-stream and clock modules; it reads stdin and writes stdout.
There is no observation-request endpoint. This is API/process isolation for this
trusted program, not an OS security sandbox against malicious replacement code.

The host alone holds the hidden model in an observation oracle. It checks affordability
before looking up any realized outcome. Only acquired observations can remove models
from the compatible family. Features may describe the remaining family after paid
observations; rejected guesses and ranks do not eliminate models. Candidate tests
are filtered for affordability and refinement equally for all methods.

A proposed permutation must contain exactly the available candidates. Invalid replies
and processing failures refuse without acquiring an observation or authorizing an
action. Attempts, including failures, retain their requests, replies and costs. There
is no retry or budget reset. A worker error/timeout terminates that worker rather than
opening a new session. Wall timeouts are operational boundaries, never impossibility.

## Equal-budget comparisons

Methods are fixed instrument-name ordering, fixed cheapest-first ordering (price then
name), and learned ordering. All receive the same public task, frozen weights payload,
feature construction, compatible family and admission rules. Baselines ignore weights;
fixed ordering also ignores the feature scores. Cheapest-first is a competent fixed
baseline in addition to arbitrary fixed order.

Enumerate every held-out hidden state: 48 ordinary and 72 shifted cases. For each case,
test observation caps 0, 2, 4, 8 and 16 with computation cap 1,024. Three cyclic method
orders place each method in every order position once. Thus 5,400 trials are recorded.
These are repeat measurements, not 5,400 independent environments or learned samples.

Observation expenditure and computation are separate ledgers. Declared computation
charges are remaining-model count for each terminal check, affordable-test count ×
remaining-model count × six for feature preparation, and candidate count × six for
learned ranking versus candidate count for fixed/cheapest ordering. Test availability
scans, sorting, hashing, dispatch, Python bookkeeping, serialization and independent
assessment are outside these abstract admission units. The units are not machine
instruction counts or a conservative CPU bound. They are fixed contract units;
measured clocks expose actual additional work. Budgets are equal caps, not forced
equal expenditure. Extra learned-ranking work consumes the same computation cap.

Terminal actions must be permitted by every remaining model. A separate host checker
replays paid evidence and tests the final action against all compatible models; it
does not call the policy or ranker. Its timing is recorded as assessment work outside
the policy's admission budget. This checker does not grant a real-world mandate.
Budget exhaustion remains unresolved; no finite-family impossibility follows.
If affordable unused tests exist but none refines the belief, the status is
`unresolved_no_affordable_refinement`; higher-priced tests may still resolve it.

## Separate cost accounts and artifacts

Training records label-preparation and optimization wall/CPU time, sample count and
gradient-coordinate updates. Corpus generation/deduplication, post-freeze diagnostics
and each persistent worker's startup are separate shared charges. Training, corpus
and diagnostics belong to the experiment owner; worker startup belongs to the operator.
These are never silently amortized or deducted from one comparison method's budget.

Each trial records oracle-preparation and task-validation clocks, observation prices/reads and observation payload bytes; computation
units; feature, ranking RPC, observation, filtering, checking and serialization clocks;
worker CPU time; independent assessment wall time; rank request/reply bytes; and
retained logical-trace bytes. Phase payers are collector (observations), operator
(features, ranking, filtering), reviewer (checking and assessment), and institution
(serialization/storage). Message direction is host to worker and worker to host.
Payload byte counts exclude framing newlines and startup handshake. Absent replies
have zero reply bytes. Trace storage excludes measurement metadata and adjudication;
actual exported file lengths are separately reported in the results. No disk/network
latency, monetary price, human labor or welfare conversion is assumed.

RPC wall time includes IPC and worker latency. Worker CPU is a nested measurement of
request parsing/ranking before reply serialization; do not add RPC wall and child CPU.
Parent CPU excludes child CPU. Worker CPU is a measured subtotal;
`worker_cpu_complete` is false if a timeout or missing/invalid reply prevents
measurement. Missing CPU is not interpreted as zero total CPU. Failure attempts
retain timeout/transport/protocol classifications; available error-response CPU
is still charged. Oracle preparation belongs to the collector, and validation to
the operator. Shared-cost phase inventories and clock schemas are checked.
Parent CPU excludes child CPU. Windows process clocks can quantize small calls to zero.
Timer overhead and local load affect times. Failures consume measured work too.

Raw rows retain every rank request's feature view, rank response, paid observation and
compatible-state update. Hidden identities and independent-check outcomes are retained
in a separate adjudication file and never passed to the worker. A completion manifest
binds source and output hashes; failed runs retain partial data without a manifest.
Replay checks inventories, design coverage, the model fit, diagnostics, requests,
ranks, traces, safety, budgets, accounts and aggregate totals. It reconciles retained
clocks without pretending to reproduce them. Hashes require trusted manifest custody.

```powershell
cargo run --locked --manifest-path code/rust/Cargo.toml --bin ranking_experiment -- --output ranking-new-run
cargo run --locked --manifest-path code/rust/Cargo.toml --bin verify_repository -- --replay-publication ranking_publication
```

Report success and unresolved counts at each cap alongside cost. A method that abstains
more must not be declared cheaper on expenditure alone. Compare ordinary and shifted
tasks separately. Raw results take precedence over a presumed learning advantage.

The prior economics run pins its exact package source inventory. Its source snapshot
is preserved under `dag/derivations/publication_records/evidence/economics-v3-source-20261101`, and
`cargo run --locked --manifest-path code/rust/Cargo.toml --bin verify_repository -- --replay-publication economics_v3` replays it with those original bytes.

The initial ranking run under `dag/derivations/publication_records/evidence/ranking-20261101` used the misleading label
`witness_exhausted` when its affordable menu had no refining test. Its exact sources
are retained under `dag/derivations/publication_records/evidence/ranking-source-initial-20261101`. The reviewed run
changes that label without changing the corpus, learner, hyperparameters, budgets,
or order design. Both runs remain available; none is selectively replaced or scored
as a model-selection candidate.

## Publication correctness review

Schema `learned-ranking/2` normalizes Python 3.10 future timeouts into the runtime
timeout refusal, bounds reply reads, applies the deadline to write/read exchange,
and rejects duplicate/nonfinite JSON. Oracle tasks are snapshotted and bound to
fresh exact-integer budgets. Independent checking rejects malformed counters,
unknown statuses and malformed records. Replay audit disagreements raise a separate
error that cannot be swallowed as a simulated ranker failure. No-label training is
refused. The earlier reviewed run and its exact sources remain historical under
`dag/derivations/publication_records/evidence/ranking-reviewed-20261101` and `dag/derivations/publication_records/evidence/ranking-source-prereview-20261101`.
The fresh publication run changes failure/cost instrumentation, not training settings
or the corpus; source hashes and a complete replay bind the new results.
