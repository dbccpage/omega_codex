# Can intelligence stick and grow? Longitudinal results

2026-11-01, reviewed schema-2 run (current). Local synthetic run; see the
[programme](../programme/README.md) and the
[protocol with review amendments](protocols/longitudinal_protocol.md).

Retaining the underlying evidence allowed capabilities to accumulate across changing
questions. Retaining only the latest checked answer repeatedly discarded useful
distinctions. Current-task accuracy alone concealed that loss when repair was cheap
enough. The competent checklist matched the ledger throughout: the measured epistemic
benefit came from retention and admission policy, not from having an event chain.

## What ran

All eight three-bit worlds, five conditions, three round observation caps (0,1,2),
and three methods: **360 episodes and 3,600 rounds**. Three synthetic actors supply
separate bit observations. Seven parity questions measure task-relative capacity.
The current question changes over ten rounds. These exhaustive finite cases are not
independent human samples, probabilities, an IQ scale or evidence of general learning.

The existing finite solver plans repairs, its checker validates policies and final
answer certificates, and the institutional ledger records testimony and interpretation.
A separate bit-profile checker reconstructs compatible worlds and query counterexamples;
the reserve-specific evaluator is not reused as a proof about bits. Ledger authorization
is disabled; no external action is issued.

## Clean condition: performance can conceal forgetting

Each row aggregates eight worlds and ten rounds: 80 current questions. Retained
capacity is measured after compaction, before another paid observation. Each clean
trajectory is identical across worlds.

| Cap per round | Method | Correct / wrong / unresolved | Retained capacity, rounds 0–9 | Observation reads | Repair reads |
|---|---|---|---|---:|---:|
| 1 | checklist | 80 / 0 / 0 | 1, 3, 7, 7, 7, 7, 7, 7, 7, 7 | 24 | 0 |
| 1 | ledger | 80 / 0 / 0 | 1, 3, 7, 7, 7, 7, 7, 7, 7, 7 | 24 | 0 |
| 1 | answer_only | 64 / 0 / 16 | 1, 1, 1, 1, 1, 1, 1, 1, 1, 1 | 64 | 32 |
| 2 | checklist | 80 / 0 / 0 | 1, 3, 7, 7, 7, 7, 7, 7, 7, 7 | 24 | 0 |
| 2 | ledger | 80 / 0 / 0 | 1, 3, 7, 7, 7, 7, 7, 7, 7, 7 | 24 | 0 |
| 2 | answer_only | 80 / 0 / 0 | 1, 1, 1, 1, 1, 1, 1, 1, 1, 1 | 104 | 64 |

With cap 2, latest-answer retention answered all 80 questions correctly but retained
only one of seven query capabilities each round. It spent **104 reads**, versus
**24** for evidence retention. With cap 1, the same forgetting left 16 questions
unresolved. Retaining the three separate observations determines all seven parities;
one parity constraint retains one independent bit. This follows the stipulated
information structure and is demonstrated longitudinally, not discovered as a new theorem.

This compares specific retention policies; it does not show compression is generally
harmful, since a sufficient compressed representation can preserve all three bits. Nor
does the evidence policy learn a new model, question family or observation law: here
"learning" means accumulating warranted constraints and their consequences within a
fixed model (finite evidence accumulation and revision, not model construction).

## Interference, revision and repair

The table uses cap 1 and the evidence-retaining checklist. The ledger has exactly
the same presentations, reads, truth scores and outcomes in every paired round
(including cap 0 and cap 2). Round indices start at zero.

| Condition | Correct / wrong / unresolved, of 80 | Retained correct queries, rounds 0–9 | Reads |
|---|---|---|---:|
| clean | 80 / 0 / 0 | 1, 3, 7, 7, 7, 7, 7, 7, 7, 7 | 24 |
| correspondence_loss | 64 / 0 / 16 | 1, 3, 7, 7, 7, 3, 3, 7, 7, 7 | 24 |
| withdrawal | 64 / 0 / 16 | 1, 3, 7, 7, 7, 3, 3, 7, 7, 7 | 32 |
| untrusted_report | 80 / 0 / 0 | 1, 3, 7, 7, 7, 7, 7, 7, 7, 7 | 24 |
| trusted_misreport | 64 / 16 / 0 | 1, 3, 7, 7, 7, 3, 3, 3, 7, 7 | 40 |

- Correspondence loss quarantined the old x evidence in rounds 5–6. Restoring
  correspondence in round 7 restored capacity from 3 to 7 without another observation.
- Withdrawal removed the warrant for y. A replacement B2 observation in round 7
  restored capacity, costing one additional read per world.
- Every unregistered report was rejected, including at cap 0. Its valid self-hash
  did not supply source admission. There were eight such reports per cap/method cell in the `untrusted_report` condition.
- The admitted A2 source lied in rounds 5–6. Evidence-retaining methods produced
  **16 checked but wrong current answers** and **64 retained wrong query-rounds**
  per cap-1 or cap-2 cell. Four of seven parities were wrong in each affected round.
  Their evidence remained internally consistent: the real world was outside the
  compatible family. Withdrawal of A2 removed its warrant in round 7; a truthful
  A3 observation, acquired in round 8, restored full correct capacity.

A cap-1 latest-answer policy did not assemble enough evidence to answer the affected
questions in the lying-source condition; its zero wrong answers there came with
32 unresolved answers out of 80. At cap 2 it also gave 16 wrong answers. Abstention
and accurate determination are reported separately.

At cap 0, all 15 condition/method cells made zero reads, retained no determined
queries and left all 80 current questions unresolved. No empty-family/vacuous finding
was promoted into knowledge. Tests separately exercise contradictory observations.

Source admission, withdrawal and correspondence restoration are supplied interventions.
The institution does not discover the liar or reconstruct correspondence autonomously.
A hash binds bytes, not observation truth. These are crucial remaining obligations,
rather than benefits established by the experiment.

## Separate costs

Below are raw clean-condition totals across 80 rounds. Retained state is summed
UTF-8 **byte-rounds**; journal cost is **appended bytes**, excluding the initial
configuration. Clocks are single local measurements in nanoseconds, not stable
performance estimates. Policy time includes acquisition, solving/checking, retention
and journal recording; independent checking is separate. Wall time and CPU time
overlap and must not be added as independent expenditures.

| Cap | Method | Offered reads | Repair reads | Retained byte-rounds | Journal bytes | Policy wall ns | Policy CPU ns | Independent check wall ns |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| 1 | checklist | 24 | 0 | 54080 | 0 | 30807800 | 15625000 | 38618000 |
| 1 | ledger | 24 | 0 | 54080 | 142160 | 156098400 | 140625000 | 46560600 |
| 1 | answer_only | 32 | 32 | 9312 | 0 | 41937200 | 78125000 | 46680400 |
| 2 | checklist | 24 | 0 | 54080 | 0 | 30530400 | 15625000 | 38544000 |
| 2 | ledger | 24 | 0 | 54080 | 142160 | 160103600 | 203125000 | 48867800 |
| 2 | answer_only | 40 | 64 | 9456 | 0 | 48585600 | 78125000 | 52479700 |

Answer retention uses fewer durable bytes and more later observations; evidence
retention the reverse. The ledger adds a replayable history and measured overhead
without improving answers; its history is not a free recovery channel for its actor.
The full experimental archive is assessment storage, unavailable to all three policies.

All **45 cells**, with costs and outcomes separately recorded, are in the
[raw summary](../../dag/derivations/publication_records/evidence/longitudinal-publication-20261101/summary.json). No composite score,
monetary conversion or assumption of institutional welfare is applied.

## Raw evidence and verification

- [Round records](../../dag/derivations/publication_records/evidence/longitudinal-publication-20261101/rounds.jsonl): presentations,
  conditional assessments, counterexamples, reads, repair policies, certificates,
  journal deltas and costs.
- [Truth sidecar](../../dag/derivations/publication_records/evidence/longitudinal-publication-20261101/truth.jsonl): actual world, correct
  and wrong query identities, new/lost capabilities and compaction loss. These labels
  enter only post-policy scoring, not the decision API.
- [Episode configurations](../../dag/derivations/publication_records/evidence/longitudinal-publication-20261101/episodes.json) and
  [source/output hashes](../../dag/derivations/publication_records/evidence/longitudinal-publication-20261101/manifest.json).

Replay checked all 3,600 saved rounds against independent assessments and regenerated
transitions, retention, reads, costs and ledger custody, supplemented by independent
episode, intervention, full-factorial coverage and truth checks. Semantic receipts
reproduce; recorded clocks are validated and reconciled, not reproduced. This does not
establish an empirical observation law; the local observation API is access
discipline, not a hostile-code sandbox.

```powershell
cargo run --locked --manifest-path code/rust/Cargo.toml --bin verify_repository -- --replay-publication longitudinal_publication
cargo run --locked --quiet --manifest-path code/rust/Cargo.toml --bin verify_repository --receipt dag/derivations/publication_records/evidence/longitudinal-review-checks-20261101/verification.json
```

## Correctness review

The review found gaps in independent verification, not a change in the experimental
outcomes. The reviewed run has the same 360 episodes, 3,600 semantic round records,
truth scores, interventions and observation costs as the original; local clocks were
measured again and are reported above from the reviewed run.

| Finding | Correction and regression |
|---|---|
| A certified repair could stop before its required observation; the checker ignored the replay result's pending status. | Require completed execution and reconciled spent reads. Test a truncated repair with all downstream records reconciled, plus an omitted required repair. |
| The round checker allowed omission of a scheduled acquisition. | Require the declared offer/admission/budget rule and require a repair assessment for an unresolved question with a nonempty model family. |
| A journal could be rehashed after changing the meaning of an event. | Independently reconstruct every expected admission, rejection, observation and interpretation event; check event envelopes as well as hashes. |
| Standalone round checks did not bind memory or event sequence to earlier rounds. | Check the complete episode from empty memory and the supplied genesis, with exact continuity of retained presentations, sequence numbers and journal heads. |
| The producer regenerated its own truth scores and intervention schedule during replay. | Add independent truth adjudication, scheduled source/correspondence checks, synthetic observation-law checks and a full factorial coverage check independent of the producer's design iterator. Inject a producer scoring error in a regression. |
| Loose receipt scalars admitted Python boolean/integer equality; raw presentation envelopes allowed extra fields. | Reject coerced numeric types, extra receipt/node/presentation payloads and malformed source metadata in the bit-profile checker. |
| The oracle/round boundary did not reject reused or mismatched contexts immediately. | Validate scope, round, integer cap and unused oracle state before entering the round. |
| The result text said every condition/cap/method cell received eight untrusted reports. | Restrict that count to the `untrusted_report` condition. |
| No hosted workflow existed for this reference repo. | Add a read-only GitHub Actions verification job with pinned action commits, a checksum-verified elan release and Lean v4.35.0. It runs the full verifier before merge. |

The checker validates conditional feasibility, not global optimality of arbitrary
submitted plans; canonical producer replay also requires saved policies to match the
exact finite solver's outputs.

## Custody and rerun

- Original raw data and manifests remain at
  [`dag/derivations/publication_records/evidence/longitudinal-20261101`](../../dag/derivations/publication_records/evidence/longitudinal-20261101/manifest.json).
- Its ten originally pinned sources plus the package initializer are preserved byte for
  byte under `dag/derivations/publication_records/evidence/longitudinal-v1-source-20261101`;
  `cargo run --locked --manifest-path code/rust/Cargo.toml --bin verify_repository -- --replay-publication longitudinal_v1` reproduces its original checks, including
  their limits (it is not the new checker).
- The reviewed schema-2 run is at
  [`dag/derivations/publication_records/evidence/longitudinal-publication-20261101`](../../dag/derivations/publication_records/evidence/longitudinal-publication-20261101/manifest.json).
  It pins the package initializer and all declared runtime/checker sources, tests,
  programme and protocol. All 3,600 semantic rows were compared with the original,
  excluding the three clock fields; truth and episode files are byte-identical.
- `dag/derivations/publication_records/evidence/longitudinal-checks-20261101` is a historical verification receipt, not a
  statement about current source hashes; current verification is
  `dag/derivations/publication_records/evidence/longitudinal-review-checks-20261101/verification.json`.

## Remaining research gaps

Seven determined parities contain three independent bits; their count is a named
task-family measure, not seven independent facts or a general intelligence score.
Admission, source retirement and correspondence restoration are supplied equally to
all methods; autonomous discovery of source error, empirical correspondence,
authentication, incentives, changing worlds and realistic acquisition/storage costs
remain open. The trusted-misreport control deliberately violates the observation
assumption; independently matching that simulation does not make a real observation
truthful. Ledger/checklist equality holds by construction of their shared
admission/retention policy, confirmed in every paired round: custody is an additional
capability with overhead, not an accuracy improvement. Truth adjudication,
whole-episode checks, replay and export are assessment overhead outside the measured
round-check clock. No monetary or welfare claim follows from these counters and clocks.

## What this changes in the programme

The first mechanism is concrete: preserve enough independently usable distinctions
to support later questions, track the conditions under which they remain usable,
and allow revision to remove warrant without deleting history. Current-answer
accuracy is insufficient evidence that intelligence is sticking.

The next substantive gap is recognizing source unreliability and repairing admission
or correspondence without being handed the correct intervention. Any follow-on should
compare a simple source-checking policy with the same ledger policy, charge the
additional observations, and measure retained correct capability and false certainty.
This experiment supplies a baseline for that question; it supplies no reason to add
another engine framework or integration layer, or to assume that larger learners solve it.
