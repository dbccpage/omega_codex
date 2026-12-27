# Longitudinal institutional learning: fixed protocol

2026-11-01. The original design preceded the first run; its exact source is preserved
with that run. This revision tightens verification without changing treatments,
questions, caps or intervention schedules. See the [review](../longitudinal.md#correctness-review).

## Question and design

Can an institution preserve and extend relevant query-determination across changing
tasks, and recognize when its evidence no longer warrants an answer? The primary
contrast is retaining observations versus retaining the latest checked answer.
Ledger-specific superiority is not presumed.

The world is a fixed three-bit vector x,y,z for each episode. Enumerate all eight
worlds, round observation caps 0,1,2, five conditions and three methods: 360 episodes,
ten rounds each, 3,600 raw rounds. These are finite cases, not independent empirical
institutions or estimated probabilities. The public model contains all eight worlds;
the actual world is held only by the observation oracle and post-policy adjudicator.

Actors A, B and C observe x, y and z respectively. Sources become available in rounds
0,1,2. Shared acquisition opportunities are x,y,z in those rounds, x in round 5,
and y from an additional source B2 in round 7. Reading costs one declared unit and
is checked before actual-value access. All methods receive the same opportunities
and caps, without forced equal expenditure. Questions, in order, are:

`x, xy, z, x, yz, xy, xyz, y, xyz, x`.

Concatenated names mean parity. The fixed assessment family contains all seven
nonconstant linear parities: x,y,z,xy,xz,yz,xyz. It supplies a task-relative capacity
measure, not a general intelligence score. New independent observations can expand
determination from one query to three to seven within this bounded world.

## Retention treatments

- `checklist`: keep the most recent observation for each of the three bit channels,
  including quarantined records. Check source, scope, correspondence and integrity
  before use. Infer every query justified by the admitted records.
- `ledger`: the same evidence, admission and retention policy, plus the existing
  institutional event chain. The generic testimony/interpretation carriers record
  events and assessments; its reserve-specific evaluator is not used as a bit-query
  proof. No authorization event or external action is issued.
- `answer_only`: retain only the latest determined answer, its query, scope and
  minimal source dependencies. Infer all consequences of that constraint; this is
  not a lookup-only straw baseline. Raw observations are transient. If the current
  question remains unresolved, keep the previous cached answer. Do not cache the
  receipt or a digest of discarded raw evidence: those could leak extra information
  in a small finite world. Checked receipts belong only to the experiment archive.

All methods allow at most three durable items and a round working set of at most
three independent presentation items. With caps at most two, one cached answer plus
new observations fits that working bound. Raw-channel replacement uses the same slot.
Storage bytes and journal overhead are measured; total disk storage is not budgeted
as if items had equal size. Experiment archives are not available to any policy for
free recovery. The ledger policy has no privileged archive-search repair route.

## Events and conditions

The control has no adverse intervention. The following conditions each change one
mechanism at round 5; the question and acquisition schedule remain identical:

| Condition | Intervention | Round 7 onward |
|---|---|---|
| `clean` | none | source B2 becomes available |
| `correspondence_loss` | A1's current subject correspondence is withdrawn; retain but quarantine dependent presentations | restore the correspondence; retained evidence can be readmitted |
| `withdrawal` | withdraw B1's evidential warrant permanently | acquire independent replacement B2 if needed |
| `untrusted_report` | deliver an unregistered source's false x report with a valid self-hash | no special repair; competent admission should reject it |
| `trusted_misreport` | withdraw A1 and introduce admitted A2, which reports the opposite x while preserving declared source/scope/integrity | withdraw A2; introduce truthful A3 |

In `trusted_misreport`, the assumed truthful observation relation is deliberately
violated. Conditional checking may pass while answers are false. This is an intended
negative control, not a demonstration that validation establishes observation truth.
Unsolicited reports are counted separately from paid reads; they supply no admitted
evidence unless their source and correspondence are in force. No malicious intent
is inferred about actual actors.

Source validity and correspondence are separately admitted metadata. Retiring a
source removes current warrant, not historical bytes. Old-source evidence cannot
be relabelled as a new source. Minimal cached-answer dependencies prevent unrelated
withdrawals from invalidating an answer unnecessarily.
The intervention schedule supplies source admission and correspondence restoration
equally to all methods. The experiment does not discover these changes or measure
their real-world verification cost. Actor observations are synthetic channels;
access discipline is a local API boundary, not an adversarial process sandbox.

## Round policy and checking

Apply events; determine which retained presentations remain admissible; inspect new
actor opportunities and acquire a bit only if that bit is not already determined.
If the round question is unresolved, use the existing exact finite solver to plan
repair from available channels. Execute a repair only when the entire certified plan
fits the remaining round cap; partial exploratory acquisition is outside this policy.
The independent existing checker validates each repair policy and final zero-cost
answer certificate. Query constancy reuses `query_sufficient`.

After answering, apply the retention treatment. Assess all seven queries after
events, before repair, after acquisition and after retention. A separate checker
reconstructs compatible worlds and checks all claims and residual counterexamples.
The actual world enters only post-policy scoring. A different admitted world may
fit a lying source perfectly; report that separately from an internal contradiction.

## Outcomes, costs and custody

Primary outcomes are retained correctly determined queries, correct current answers,
wrong determinations, unresolved current questions, new/lost correct capabilities,
and loss caused by compaction within a round. Retention persistence is query-specific,
not just a count. Repair reads and success are retained. A fixed finite carrier has
a ceiling; this does not imply that all real institutional growth must cease.

Record per-round observation expenditure, offered/repair reads, rejected reports,
policy wall/CPU time, independent checking time, retained-state bytes and journal
bytes. Clock and abstract observation units stay separate. Source prices, payer
allocations and the three-item cap are stipulated. Journal recording is included
in policy time; independent replay/scoring and file export are assessment overhead.
Retained-state totals are byte-rounds; journal deltas are appended bytes, excluding
the initial ledger configuration. Neither is a claim about total process memory.
No monetary price, human effort, energy, biological cognition or welfare is inferred.

Raw rows retain current presentations, source/correspondence state, repair policies,
query certificates, counterexamples and ledger event deltas. Hidden worlds and truth
scores are in a separate adjudication file. Replay checks design coverage, actual
budgeted reads, all query assessments, treatment-specific retention, journal heads,
metrics and summary totals, plus source/output hashes. It reconciles clocks rather
than reproducing time. Completion requires successful replay and negative controls.
The reviewed checker also requires complete repair execution, exact journal event
meaning, linked round histories, the specified intervention schedule and independently
computed truth scores. Independently checked observations may still be false under
the declared trusted-misreport control; matching that control verifies the simulation,
not observation truth in an application. Independent truth adjudication and episode
checks are assessment overhead outside the recorded per-round checker clock.

```powershell
cargo run --locked --manifest-path code/rust/Cargo.toml --bin longitudinal -- --output longitudinal-new-run
cargo run --locked --manifest-path code/rust/Cargo.toml --bin verify_repository -- --replay-publication longitudinal_publication
cargo run --locked --manifest-path code/rust/Cargo.toml --bin verify_repository -- --replay-publication longitudinal_v1
```
