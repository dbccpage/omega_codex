# Institution kernel and forces, `institution-forces/v1`

Status: implemented and tested locally, 2026-11-06. AuthorityEffect: None.
Rust owner: `omega_engine/crates_rs/omega_wdp/src/institution.rs`, exported as
`omega_wdp::institution`. Work package WP4 of the governance and council plan
(`reports/governance_councils_2026-11-06/plan.md`, sections 2, 3.1 to 3.3, 4.1).

This is an additive sibling of the `institution-witness-decision/v2` contract in
`ACTION_SETS_V2.md`. The v2 request, certificate and `action_observation.rs` are
unchanged, byte for byte, so the hashes the native host embeds at compilation still
hold. The two meet in one function, `institution_from_witness_request`, which reads the
instruments of a v2 request as the members of an institution (carrier points are the
state positions, members follow instrument name order, declared instrument costs are
returned beside it and not reinterpreted).

## What is mirrored, and what is not

The definitions follow the 19L57G1 Lean sources read-only: `SigEq` and `pQ`
(`Derivation/Compression.lean`), `Knows`, `knows_iff_determined`, `knows_mono`,
`information` (`two_theorems`), `Exceeds`, `exceeds_iff` (`actor_institution`).

| Lean | Rust |
|---|---|
| `SigEq Q x y` | `Institution::sig_eq` |
| `pQ D Q x` (first element of `D` with the same signature) | `pq`, `pq_index`, `pq_table` (least carrier point, because the carrier is sorted and unique) |
| `Knows D Q q` | `knows`; also `member_knows`, `unresolved_pair` (a witness pair) |
| `classCount`, `information` | `class_count` |
| `Exceeds` | `exceeds` |
| `r_Q(x, y)` of L1 | `redundancy` |
| L1 | `robustness` returning `Robustness` |
| L2(c) | `knows_after_carrier_extension` |
| L3 | `ballot_compress` |

Differences from Lean, stated so nobody reads them as equalities:

- A presentation is a table aligned to the carrier, not a function on `Nat`. Lean's
  `pQ` returns `0` for an off-carrier point with no match; here an off-carrier point is
  refused (`point_not_on_carrier`).
- The carrier is strictly increasing. Lean's carrier is any list. Knowledge, class
  counts and redundancy do not depend on the order; only the representative chosen by
  `pq` does (the least point here, the first listed point there).
- Multiset semantics. `knows`, `exceeds`, `pq`, `class_count` depend on the set of member
  tables, as in Lean. `redundancy` and `robustness` count member positions, so a
  duplicated table counts twice. That is the right count when members are replaced one
  position at a time. It does not measure independence of sources.
- The empty institution exceeds exactly on constant questions (`exceeds_nil_iff`).

## Bounds

| Quantity | Bound | Reason |
|---|---|---|
| carrier points | 4096 | `2^12`, twelve binary facts, the v2 limit `n <= 12` |
| members | 256 | 23 agencies with several instruments each, with room to spare |
| `pairs * max(members, 1)` for all-pairs scans | `2^28` | keeps `robustness` and `knows_after_removal` bounded; at 4096 points it admits 31 members, at 1024 points 512 |
| declared cost of one force | 1 to 1,000,000,000 | the v2 instrument cost bound; zero is refused |
| steps per request | 1024 | |
| named tables (targets, decisions) | 64 | |

Above a bound the answer is a typed refusal, never a truncated or approximate result.
`knows`, `class_count`, `pq` and `exceeds` are `O(n log n * members)` and run at the
largest carrier.

## `Robustness` (L1)

`robustness(q)` is the minimum redundancy over `q`-distinct pairs, minus one.

- `Unbounded`: `q` is constant on the carrier. There is no `q`-relevant pair, L1 holds
  for every `k`. This is a statement about the empty set of pairs.
- `NotKnown {pair}`: some `q`-distinct pair has redundancy 0, so `q` is not known and L1
  fails at `k = 0`. The pair is the first such pair in carrier order.
- `Bounded {k, min_redundancy, pair}`: `k = min_redundancy - 1`, with the first pair that
  attains the minimum.

## Forces

Each force is a pure function `(state, args, cost) -> Result<(state', ForceReceipt),
Refusal>`. Costs are declared by the caller and charged to a ledger with checked
arithmetic (`cost_overflow`, `ledger_limit_exceeded`). The state holds the institution,
admitted truth targets, decision questions, retention, rule, probe budget and ledger.

| Force | Function | Effect on `Knows` of the live institution |
|---|---|---|
| F1 withdrawal | `f1_withdraw_member` | `may_lose` |
| F2 recruitment | `f2_recruit_member` | `never_loses` (`knows_mono`) |
| F3 correspondence loss | `f3_correspondence_loss` (relabel by `sigma`) | `may_lose` |
| F4 aggregation | `f4_aggregate_members` (aggregate must be a function of the replaced members) | `may_lose` |
| F5 retention truncation | `f5_retention_truncation` | `unchanged`; the retained record shrinks |
| F6 trusted false source | `f6_trusted_false_source` (appends; receipt lists disagreement points with an admitted target) | `never_loses` |
| F7 carrier change | `f7_carrier_change` (`ForceExtension` supplies the new point's value in every aligned table) | `may_lose` |
| F8 rule change | `f8_rule_change` | `unchanged` |
| F9 budget cut | `f9_budget_cut` (must be a strict cut; receipt compares with `n(n-1)/2`) | `unchanged` |
| F10 member manipulation | `f10_manipulate_member` | `may_lose` |
| target admission | `admit_target` (the operation behind L2(d); not one of F1 to F10) | `never_loses` |

The truth target `t` is an explicitly admitted table, recorded in the state at a
declared price. It is never an oracle. With `as_member` it is also appended to the
institution, which is the price of truth (`truth_from_admitted_target`).

`run(ForcesRequest) -> ForcesResponse` applies a list of steps from an initial state and
returns one `StepOutcome` per step: the receipt, the static `knows_effect`, the status of
every decision before and after, and `reopened`, the decisions known before and not
known after. Receipts chain by SHA-256 over the JSON serialization of the state. The same
request returns the same bytes. A refused step stops the run and the refusal names the
step index.

Schema ids: request and response carry `institution-forces/v1`. The base contract id
`institution-witness-decision/v2` is rejected by `run`.

## Evidence

Claim statuses use the plan's vocabulary. The Rust checks are VERIFIED_FINITE over a
declared finite space. They do not prove L1 to L3 for all carriers; the paper proofs are
in the plan and the Lean statements belong to a separate package.

| Claim | Status | Check |
|---|---|---|
| definitions agree with Lean `pQ`, `Knows`, `pQ_exact`, `exceeds_iff`, `classCount` | VERIFIED_FINITE | all 4369 institutions of 0 to 3 boolean members on `[0,1,2,3]` times all 16 boolean questions |
| L1, `k = 0, 1, 2` | VERIFIED_FINITE | same space, replacement of at most `k` members by every partition of four points |
| L2(a) recruitment | VERIFIED_FINITE | same space times 16 recruited tables |
| L2(b) withdrawal | VERIFIED_FINITE, exact iff | every nonempty set of affected members |
| L2(b) correspondence loss | VERIFIED_FINITE, refined (below) | every relabelling map `D -> D` of every member |
| L2(c) carrier change | VERIFIED_FINITE | three extension positions, every new-point signature and question value |
| L2(d) target admission | VERIFIED_FINITE, with the wording note below | 16 targets times the space |
| L3 ballot compression | VERIFIED_FINITE | all 9 ballot maps per member, every assignment |

Exact case counts are asserted by the tests and listed in the work package report.

Two statements of the plan are narrowed here, in the way this repository narrows an
overclaim:

- L2(b) for F3. The plan says F1 or F3 preserve a held decision iff the L1 condition
  holds for the affected members. For F1 (removal) that is an exact iff. For F3 it is an
  iff when the relabelling may be any map of the carrier to itself, because a constant map
  turns the member into a constant. For bijective relabellings the condition is
  sufficient and not necessary: one injective member (identity on four points) with the
  identity question fails the condition, and all 24 bijections preserve knowledge. In the
  boolean space no member is injective on four points, so there the iff also holds for
  bijections.
- L2(d). Admitting a truth target as a reference table changes no `Knows`. Admitting it as
  a member can only add knowledge (`knows_mono`), and then any claim that agrees with it
  is known. The plan's sentence "admitting a truth target never changes `Knows`" is true
  of the first reading only.

## Not claimed

- No claim that these quantities describe a human institution. They are finite table
  facts about the supplied tables.
- `authorizes` is the Lean `ScopedSound` knowledge test or a rule that authorizes
  everything. A rule's verdict is relative to the certificate, not to a target
  (`authorization_not_correctness`). `ScopedSound` stays an unpriced admission here, as in
  the plan; the force F8 prices the change of rule, not the soundness admission.
- The native action host (`action_host`) does not compile this module. A Python caller
  needs a separate host, which is not part of this change.
- No hosted CI result is claimed; the gates are local receipts.
