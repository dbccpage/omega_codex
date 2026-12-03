# U1 work queue

The [fixed-cue choice test](#fixed-cue-choice-test) records the latest result. The [Genesis source map](#where-the-five-genesis-sources-live) locates the five historical modules and their maintained counterparts.

**Checked at the two grips.** At one supplied sample, each of us can establish that both contacts are closed if my grip reads my contact accurately and distinguishes “we are both closed” from “only my contact is closed.” One extra bit at each grip can do that. Whether either of us made a fresh movement, and whether it answered the other person, are further questions.

| Claim field | Current contacts | What the parties can send |
| --- | --- | --- |
| Statement | For each grip, its extra reading warrants both closed at live exactly when it separates live from the history with only its own contact closed. | Each party sends a deterministic value of its own contact. Both parties warrant both closed at live exactly when each sender uses different values for open and closed. |
| Holds on | Two designated ports, one common sample, all four contact states, accurate local contact bits and the specified extra reading available at each grip. | The receiving grip obtains the opposite port’s message for this sample. Each side may use its own alphabet. Both sends refer to the same sample and require no turn order. |
| Discharges or extends | Extends the three-history replay result to a four-state experiment. The general refinement theorem also works for arbitrary histories and propositional peer claims. | Gives one way to supply the comparison between the parties. Each sends its own bit; each can compute whether the two bits agree. |
| Counterexample and excluded scope | Give a grip the live lamp reading when only that grip is closed. Its whole live record repeats. At two closed contacts a held contact and a newly closed contact also give the same current reading. | A constant sender defeats the opposite grip. Sending a copy of the recipient’s own bit also fails. An inverted code distinguishes both states but requires the corresponding decoding rule. |
| Lean and receipt | Eight theorems in [LocalContactWarrant.lean](LocalContactWarrant.lean). | Four theorems in [ContactHandoff.lean](ContactHandoff.lean). Both exact-source reviews, kernel types and axiom outputs are in the [verification receipt](contact_verification.json). |

## Where the five Genesis sources live

The originals are in `19L57G1/lean4/Derivation`. Omega Codex keeps all five under `atlas/archive/000_genesis/003_u1_genesis/lean4/Derivation` with their original filenames. Each of the five Git blobs in that mirror matched its linked original. The maintained modules sit one directory above this queue in `fm/lean`. [Original collection at f7bc4af9](https://github.com/dbccpage/19L57G1/tree/f7bc4af97ed616c9f03c791dc038ae65146bd9ff/lean4/Derivation) · [Numbered Omega archive](../../../atlas/archive/000_genesis/003_u1_genesis/lean4/Derivation)

| Historical file | Maintained module | Idea to look for |
| --- | --- | --- |
| [Apartness.lean](https://github.com/dbccpage/19L57G1/blob/f7bc4af97ed616c9f03c791dc038ae65146bd9ff/lean4/Derivation/Apartness.lean) | [Apartness.lean](../Apartness.lean) | `indist_equivalence` proves that the negation of apartness is an equivalence under the three apartness laws. |
| [Basic.lean](https://github.com/dbccpage/19L57G1/blob/f7bc4af97ed616c9f03c791dc038ae65146bd9ff/lean4/Derivation/Basic.lean) | [DerivationBasic.lean](../DerivationBasic.lean) | `separable` asks for a well-formed context in which the two derivability propositions fail to be equivalent. |
| [PrimDiff.lean](https://github.com/dbccpage/19L57G1/blob/f7bc4af97ed616c9f03c791dc038ae65146bd9ff/lean4/Derivation/PrimDiff.lean) | [PrimDiff.lean](../PrimDiff.lean) | `irrefl_witness_ne` derives unequal endpoints from a witnessed edge and irreflexivity. |
| [ObsDescent.lean](https://github.com/dbccpage/19L57G1/blob/f7bc4af97ed616c9f03c791dc038ae65146bd9ff/lean4/Derivation/ObsDescent.lean) | [ObsDescent.lean](../ObsDescent.lean) | `descend_exists_iff` tells when a given readout can be recovered from the observable class. |
| [PrimitiveCore.lean](https://github.com/dbccpage/19L57G1/blob/f7bc4af97ed616c9f03c791dc038ae65146bd9ff/lean4/Derivation/PrimitiveCore.lean) | [PrimitiveCore.lean](../PrimitiveCore.lean) | `Setting` supplies a carrier, relation and endpoints. `W` asserts the edge and `A` couples that edge to irreflexivity. |

The five filenames also exist in `C:\Users\a343o\source\repos\_genesis_lean\_genesis_lean_files\0_genesis_initial`. That working archive carries retirement notes in place of two `PrimDiff` proofs and one `ObsDescent` proof. The proofs live in the maintained modules linked above. The U1 entry point directly imports `PrimDiff`, `PrimitiveCore` and `DerivationBasic`. [U1 entry point](Eschaton.lean) · [Consumer of the descent proof](../ReaderCorpusReuse.lean)

The U1 proofs, both checkpoint receipts and this queue live together in `fm/lean/u1`.

## The extra bit

Consider a lamp that lights if the contact states agree. It can light when both are open. Each party also feels its own contact, so at a closed grip a faithful lit lamp singles out both closed. The comparison is available between the parties when each grip receives the opposite port’s contact bit and compares it to its own. This gives an executable reading of the peer’s contact on all four states.

For the smaller task of warranting **both closed at live**, the cost is the number of distinct supplementary values realized by a deterministic reading. The party already has its own contact bit. One supplementary value fails and two suffice. For a single common Boolean lamp, exactly four of the sixteen truth tables work for both parties. In input order `00, 01, 10, 11` they are `0001`, `0110`, `1001` and `1110`. The last input represents both closed. The AND lamp `0001` works for this task and leaves the peer’s state undecided when the party’s own contact is open.

| Copies permitted in the allowed histories | Left warrants at live | Right warrants at live | Both full records supplied to one reader |
| --- | --- | --- | --- |
| Neither grip | Yes | Yes | Yes |
| At Left | No | Yes | Yes |
| At Right | Yes | No | Yes |
| At either grip | No | No | Yes |

A row describes which alternatives the parties must consider while evaluating the genuine live sample. In a copy at Left, only Left’s contact is closed and its lamp displays the live reading. Right still feels its actual contact. The pooled reader has been given both accurate own-contact bits. Access to that pair at either grip is a separate term.

In the general theorem the additional reading must make the peer claim hold throughout the remaining same-view histories. This formulation works for an arbitrary proposition. Excluding every history where the proposition is false gives double negation in general. The Boolean contact example supports case analysis.

## Sources and verification

The local PostgreSQL packet for `OWE-05 DER-9143` used 2,810 of 3,000 estimated tokens at `e8330182365631e8a07b30cfba5463dbd46d8bcb`. OWE-05 records the open occurrence licence. DER-9143 starts with a supplied carrier and a covering partner orbit. The frozen Genesis proofs locate the earlier distinction: a relation can hold at the single point of `Unit`; a witnessed edge and refusal at its own starting endpoint suffice for unequal endpoints. The prototype supplies the latter rule. [OWE-05 ledger](../../../dag/derivations/owe_05_occurrence_license/CLAIM_LEDGER.md) · [Genesis prototype](GenesisPrototype.lean)

`WarrantsAt` gives the party-local same-view criterion. The first module also imports the existing partial-observation decoder theorem. Sources from the frozen archive and their declaration lines are recorded in the receipt. The historical backbone places `B_RECIPROCAL` before F2 on encounter alignment, act binding, each party’s verdict and exchange of voices. Both the occurrence licence and this interpretation remain open. [Warrant criterion](../EncounterPerformance.lean) · [Partial observation](PartialObservation.lean) · [Historical backbone](../../../dag/derivations/01_pregenesis/owe_05/reciprocal_witness_review/backbone_v2.json)

Cosmos 2 approved both source hashes after checking twelve additional Lean controls. The two new modules give twelve theorems in Lean 4.33.0. Four have empty axiom lists and eight list only `propext`. The review also tested all 36 sender pairs with message alphabets of sizes two and three. Both grips warranted the claim in 12 cases, only Left in 12, only Right in six and neither in six. The receipt includes the reviewer’s two Lean inputs verbatim.

Build the two checkpoints and their Genesis foundations from the repository root.

```sh
lake -d fm/lean build GenesisFoundations GenesisPrototype U1ContactChecks
```

## Fixed-cue choice test

**Can I tell from my grip that you answered my changed choice here?** I can tell which correction I felt. Even when that correction tracks my new choice, a responsive servo can deliver it while you move honestly. The same obstruction holds for you looking at me.

| Claim field | Result |
| --- | --- |
| Statement | At the genuine run each grip warrants its own movement and the force comparison it recorded. If one stable law takes the tester’s tab as its only varying input, different returns establish that the law distinguishes the two tabs. |
| Holds on | Two ports, an agreed baseline and switch, one fixed public cue, an accurate own-motion reading, delivery of the other tab for the same sample, and the force bit felt at each grip. Only the tester changes tab. |
| Discharges or extends | Extends the [contact handoff](ContactHandoff.lean) to a controlled change of choice. Either person can be the tester. For one switch, only the tester gives its own incoming law both input values. |
| Counterexample and excluded inference | Replace the force source opposite either speaker at the selected sample with a servo that follows the tab. Both people move, both complete grip records agree with the manual run, and the other sample stays genuinely manual. Even pooling the records fails to establish that this speaker’s partner delivered the correction. |
| Lean and receipt | [FixedCueResponse.lean](FixedCueResponse.lean) and [fixed-cue verification](fixed_cue_verification.json). Pinned Lean 4.33.0 checked all eleven module theorems and nine independent controls. Ten module theorems have empty axiom reports. Only `stable_at_grip_iff` uses `propext`. |

### What each grip actually reads

Take the cue to be `0`. Both start on tab `0`. Left switches to tab `1` and Right stays on tab `0`. A manual correction returns the opposite of the incoming tab. Each arrow shows the baseline and the switched sample.

| Reading | Left’s grip | Right’s grip |
| --- | --- | --- |
| Own tab | 0 → 1 | 0 → 0 |
| Arriving tab from the other grip | 0 → 0 | 0 → 1 |
| Own movement indicated | yes → yes | yes → yes |
| Incoming correction | 1 → 0 | 1 → 1 |

Left can say, “I changed my tab and felt the correction change.” Right can say, “I felt your tab change and my incoming correction stayed the same.” Exchanging who switches exchanges those roles. To test either speaker’s claim about its partner in this **same** run, replace the source opposite that speaker. Lean reproduced this table for the genuinely manual run, for replacement on the right at the switch, and for replacement on the left at the switch.

Two different, labeled returns rule out any single fixed response to this cue. A single return can fit an unknown constant rule. If the only allowed rules are already specified as “oppose the cue” and “oppose the chosen tab,” one return separates them when the tab differs from the cue. If the force can also depend on the slot, a tape can match the whole ordered pair. The responsive servo goes further: even holding the slot fixed, changing the tab would change its force. The force source still differs from the one in the genuine history. [Earlier pencil and servo model](../CorrectionOrigins.lean)

## What remains open

To credit **this person** with answering **this choice here**, each grip needs an observation that distinguishes the genuine history from the opposite-side servo history, together with terms linking that observation to the person, choice, and occasion. Both contact samples can establish an endpoint change. The tab switch shows how the delivered correction varies under the stated stable rule. The named person’s authorship and intentional answer remain open under these terms. [OWE-05 ledger](../../../dag/derivations/owe_05_occurrence_license/CLAIM_LEDGER.md)
