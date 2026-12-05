# Omega Codex Eschaton

The [Lean source ownership guide](SourceTaxonomy.md) traces the 3,587-source `lean4/` cohort to its purpose, DAG and Atlas links, existing copies and current home.

The [sciences index](Sciences/README.md) follows the Rust disciplines. [Quantum physics](Sciences/Physics/Quantum/README.md) is the Lean home for TFQM and Gleason work on physical measurements.

The [third-party licenses and attributions](licenses/README.md) identify the upstream sources used in this Lean collection.

The [twelve-slice warrant-to-quantum derivation](../../dag/derivations/owe_05_occurrence_license/warrant_to_quantum.md) follows the local verdict through its acceptance law, binary channels and rational matrix readouts. The [bridge comparison](../../dag/derivations/owe_05_occurrence_license/warrant_to_quantum_bridges.json) records the checked instances under their original edge IDs.

The [dependency spine](SPINE.md) explains the alternative roots, proved
consequences, counterexamples, and open application bridges. The FM checkpoint indexes 580 Lean sources. Of these, 28 live in
[U1](U1/README.md), including its four relation and observation foundations
and the seven forwarding modules for earlier clients. The
package also builds 13 modules from `Math/` and four from
`WitnessedDifference/`. The other 535 modules live in this directory. Import a shared math module by
its qualified name, for example `import Computation.CircuitCounting`.
The original declaration namespaces are preserved.
The [Dyadic schedules proof](WitnessedDifference/DyadicSchedules.lean) is the source for `WitnessedDifference.DyadicSchedules`. The shared [compatibility import](Compatibility/WitnessedDifference/F2/DyadicSchedules.lean) preserves the published `WitnessedDifference.F2.DyadicSchedules` name.

Run this command from the repository root.

```sh
lake -d fm/lean build CosmosCheckpoint SpineReplays
```

Both libraries use the pinned Lean 4.33.0 toolchain. Use `lake -d fm/lean build +ModuleName` for one module. The
[verification receipt](checkpoint_verification.json) records the larger scoped
build and links its exact source paths to the [Lake transcript](verification/source_walk_build.log.gz).
The source audit hashes the 13 shared Math modules at their current paths.
The [Lean axiom output](verification/checkpoint_axioms.txt) lists the dependencies
of all 195 checkpoint theorems. Some of the wider graph requires an external
Mathlib host. The [OWE-05 partner-name slice](../../dag/derivations/owe_05_occurrence_license/partner_name_warrant.md)
tests what either party can warrant once the two-end orbit is covered.
[Tracking the person on this occasion](../../dag/derivations/owe_05_occurrence_license/occasion_name_binding.md)
tests whether a copied name tag can pass the local reader. The [warrant-to-quantum run](../../dag/derivations/owe_05_occurrence_license/warrant_to_quantum.md) starts with both warrants on that same view.

## Three-pass review at B_RECIPROCAL

| Open this file | What to challenge |
| --- | --- |
| [AttestationControls.lean](AttestationControls.lean) | Keep both tags and the truth of the content fixed. Change who performed the requested act here. Which voice can still warrant it? |
| [FixedReader.lean](FixedReader.lean) and [ReportReader.lean](ReportReader.lean) | Keep the party’s actual reader fixed across histories. A report can preserve its verdict for all claims and histories exactly when the verdict agrees everywhere that report takes the same value. |
| [ReaderCorpusReuse.lean](ReaderCorpusReuse.lean) | Packing preserves every bit-dependent verdict. A quotient readout exists uniquely for a Boolean verdict constant on the observer’s zero-classes. Dropping the second bit defeats the verdict that reads it. |
| [TwoSidedCorrection.lean](TwoSidedCorrection.lean) and [CorrectionCensus.lean](CorrectionCensus.lean) | Among 144 restricted sessions each reader accepts the four intended cases. Over all 576 sessions each accepts those four plus four lucky tapes and four responsive substitutes. |
| [TwoSidedCorrectionControls.lean](TwoSidedCorrectionControls.lean) and [CorrectionOrigins.lean](CorrectionOrigins.lean) | Pooling settles the two-driver claim in the stated table. Splice two occasions, exchange the named occupants, or let both people move while a servo supplies one return. Even the pooled record can agree while the stronger claim fails. |

The parties still supply the encounter, the binding from person to delivered correction, and what counts for them as recognizing one another. The 24 original bridge IDs retain their recorded dispositions. [Reciprocal terms](../../dag/derivations/01_pregenesis/owe_05/reciprocal_witness_review/B_RECIPROCAL.md) · [Spine v2](../../dag/derivations/01_pregenesis/owe_05/reciprocal_witness_review/backbone_v2.json)

The [source map](flat_sources.json) links each node and bridge to its source
files and gives the imports, current hashes, and source revisions. Start at a
node’s `cited_lean_files` and follow `local_imports` to its supporting
definitions. Every retained file is reachable from a citation, an active
comparison, a bridge replay, the checkpoint, a verified source-walk root, or a
reviewed interface. For the original flat edition, recover the prior source at
the filename recorded for commit `71bfd31da1fc5502cee350fd7ea3906e099fddbd` .
The later walk records its own revisions under `source_walk` . The three
historical files called `Basic.lean` are
[DerivationBasic](U1/DerivationBasic.lean) , [SingularBasic](SingularBasic.lean)
, and [EntangledGamesBasic](EntangledGamesBasic.lean) .

| Earlier filename | Current module and subject |
| --- | --- |
| `WdpBatch9.lean` | [RungRegimesAndSectorWeights](RungRegimesAndSectorWeights.lean) covers regime transitions, their census and sector weights. |
| `WdpBatch10.lean` | [ComplexDimensionAndRungSymmetry](ComplexDimensionAndRungSymmetry.lean) covers the dimension count and relabeling symmetries. |
| `WdpBatch11.lean` | [RungSuccessionAndReachability](RungSuccessionAndReachability.lean) covers succession, adjacency and reachability. |
| `WTFATA.lean` | [CarrierDependentInterpretation](CarrierDependentInterpretation.lean) gives a finite example of carrier-dependent interpretation. |

Run `python fm/audit_lean_sources.py --verify-upstream` from the repository
root to check file hashes, imports, graph reachability and duplicate sources.
Add `--json` for matching passages with both filenames and line numbers. A
shared passage identifies code to review. Two theorem statements may use that
passage under different hypotheses. Run the audit regression tests with
`python -m unittest discover -s fm -p "test_*.py"`. They include altered proof
dependencies, omitted terms and substituted axiom sets. [Audit command](../audit_lean_sources.py)
· [Verification receipt](checkpoint_verification.json)

## §1 · Ten working definitions

At a supplied pair `x, y`, the parties can ask whether `D x y` counts as zero. They supply the input type, result type, operation, and predicate. Where those terms come from stays open. [Vocabulary and proofs](PrimitiveVocabulary.lean)

| Idea | Reading in this module |
| --- | --- |
| Difference | `D : X → X → R` takes two inputs in order. The same entry can occupy both places. |
| Zero Relation | `Z : R → Prop` is a predicate on results. A distinguished zero value or an executable test would require further terms. |
| Sameness | `Z (D x y)` holds. The frozen observer supplies diagonal zero, symmetry, and transitivity to make this an equivalence. |
| No Sameness | `¬ Z (D x y)` refutes that verdict. Diagonal zero then proves `x ≠ y`. |
| Somethingness | For this `x`, there is an allowed `y` with a proof that `D x y` fails the zero predicate. With diagonal zero, that same `y` is unequal to `x`. |
| Nothingness | At least one alternative is offered and every allowed comparison **from this fixed `x`** counts as zero. |
| Witness | The party supplies what counts as its attestation of this claim here. It can warrant the act and the claim when both hold throughout the allowed histories with its view. |
| Apartness | A supplied relation is irreflexive, symmetric, and cotransitive. Any third point is apart from at least one end of a separated pair. A particular separated pair still needs evidence. The constantly false relation satisfies all three laws. |
| Togetherness | Both supplied matching predicates hold on these local entries. Unique recognition under the rule, checking the match from each side’s tokens, and performance each have their own terms. |
| Sides | Jeremy’s father’s four names are **inside, outside, upside, downside**. Our example supplies a rim comparison, an up direction, and an agreed reference level. A point can be inside and upside. A tie on both comparisons gives none of the four labels. |

### What collapses with what?

Jeremy described nonbeing as what happens “when these things collapse to one another” in the idea history, `chat:25:prompt`. The current definition checks each alternative against one fixed input. Let the input be 2 and offer 0 and 1. Count a pair as zero if its entries coincide or either entry is 2. Both comparisons from 2 count as zero. The pair 0 and 1 still separates, even though the zero relation is reflexive and symmetric. If Jeremy means the alternatives must also count as zero **with each other**, symmetry reverses the comparison from 2 to 0 and transitivity carries 0 through 2 to 1. This is a separate theorem on those terms. [Three-point example and pairwise theorem](PrimitiveVocabulary.lean) · [Frozen example](ContactKernel.lean)

Refuting Somethingness proves exactly that, for each offered comparison from `x`, a refutation of zero leads to contradiction. To infer Nothingness we also need an offered alternative and stability, meaning that double negation of each such zero verdict suffices to establish it. With only `x` offered, the zero verdict can still be an arbitrary proposition `P`. Refuting a witness then gives `¬¬P`. A search that stopped supplies no such proof. An empty range refutes both readings. An always-false zero predicate even lets a one-point carrier exhibit Somethingness at its self-pair. [Constructive proofs](PrimitiveVocabulary.lean)

The frozen `PrimitiveCore.W` supplies a proof of the relation at its designated pair. One explicit connection to a zero verdict uses `ContactKernel.ofSetting`, which takes `D := r` and `Z := Not`. Nonzero then means `¬¬r a b`. Reading positive `r a b` back from that verdict takes stability there. The archive gives decidability as a sufficient term. The later `raisedPair` example also shows how changing the rule can change a nothing verdict on a fixed state. [Frozen relation](U1/PrimitiveCore.lean) · [Frozen encoding](ContactKernel.lean) · [Later example](../../atlas/archive/000_genesis/004_genesis_ongoing/lean4_core/Twentythird/Nothing.lean)

### What can a party say from a displayed label?

- **Statement.** Fix the named occurrence, content, roles, and local entries while varying the allowed history. The matching predicates and the nonzero comparison read those same entries. In `EntryTerms.Claim` the meaning function sees the content and the candidate history. The occurrence names the act in `Party.performed q`. If truth itself depends on the requested occurrence, the generic `reading q k` can also use that field. A party can warrant the requested act when its own view supplies a signal, that signal entails its performance of this request in every compatible history, and the party can warrant the claim.
- **Holds on (terms).** The participants supply the possible histories, their own accessible views and tokens, the meaning of each request, and what counts as each voice’s performance. To use the rule, a participant needs access to the signal, a way to recognize it, and grounds for the binding across the alternatives it allows. Excluding a replay needs a reason on those terms.
- **Extends.** A warrant pulls back when the view, act, claim, and current history all follow the same map. Add histories while preserving the old inputs and a warrant survives exactly when every new history with the same view supports both clauses. If a view identifies this history, truth of both clauses here suffices. An injective view is one instance. With a constant view they must hold throughout the domain. For a reciprocal reading, each party must be able to warrant the shared act through its own view, and the act must entail both performances and the fixed claim.
- **Counterexamples and open meaning.** A unique pair can be unreadable to Left if Right sends the same token for both of its entries. Even a unique, checkable match can be replayed. The table fixes the requested occurrence and content. The comparison and both matching rules keep the same verdict in every row. The physical reason a real signal binds to a performance, the origin of the parties, and whether “up” refers to a direction in the drawing or a face of its plane remain open.
- **Lean evidence.** The general history laws, the conditional connection to a named request, and the controls can be checked separately. [History laws](WarrantHistories.lean) · [Attestation terms](EncounterAttestation.lean) · [Checked examples](AttestationControls.lean)

| Model and change | What each can warrant about the fixed request |
| --- | --- |
| Original histories, live | Each party reads the requested tag through its own view. The issuing act in these histories binds to both performances. Either can warrant the whole claim. |
| Other occurrence, same content | Left can warrant its act at the other occurrence. Its act at the requested occurrence remains unwarranted. |
| Same occurrence, other true content | Left can warrant the other content. Even combining that attestation with the true requested claim fails to establish that Left attested to the requested content. |
| Add a copy with the correct occurrence and content | At live both parties still warrant that the tag is present. Left never acted in the copy and sees the same thing there. Right still warrants its own act. Neither can warrant that both acted. |

From `fm/lean`, run `lake build +AttestationControls` to check all four §1 modules through their imports. The four modules contain 37 named public theorems. Lean 4.33.0 reported no axiom dependencies for 34. Only `fixed_input_zero_can_separate_alternatives`, `transcript_cannot_witness_both`, and `bystander_blocks_apartness` list `propext` (propositional extensionality). The frozen source comparison used revision `b22e001fd996014edbd541f32450516130f83bb3`. PostgreSQL’s `eschaton_lean.decl` indexes the frozen declarations and atlas card `DER-01` records the three-point obstruction. [Zero laws](U1/DiffInterface.lean) · [All-zero observer](ObsDescent.lean) · [Apartness laws](Apartness.lean)

## §1 · I witness you, and you witness me

**Question.** Suppose you hear my answer here. In one possible history I gave it here. In another you heard an earlier answer of mine replayed. You heard the same words, and both of our records agree down to the last bit. What in those records lets either of us say I answered here?

**Terms.** We hold the parties and the encounter under discussion fixed. We supply the possible histories, the claim about what each party did, and what is available to each. A party warrants a claim at a particular history when a reading of its view accepts there and is sound everywhere the agreed terms allow. The reading may withhold a verdict elsewhere. Lean represents this reading as a predicate. An executable test would require additional terms.

**Result.** A party can warrant a claim at this view exactly when the claim holds in every allowed history that gives the party this view. For the reverse direction, take the reading that accepts this particular view. Its soundness is exactly the stated condition. Either party can use the result with their own view. [Lean proof](EncounterPerformance.lean)

**Counterexample.** In the three histories below the transcript contains the same affirmative response from each party. The last two columns specify the possible histories being compared. They become available to a party only if the terms grant it that information.

| History | Answers on record | Left answered here | Right answered here |
| --- | --- | --- | --- |
| Live exchange | yes, yes | yes | yes |
| Left answer replayed | yes, yes | no | yes |
| Right answer replayed | yes, yes | yes | no |

Even a reader holding the whole transcript cannot warrant that both answered here. Giving Left an accurate indication of its own act lets Left warrant its own answer. The last row still fits what Left can tell. Right faces the corresponding problem in the middle row. In this model a party's view warrants the whole claim exactly when its live value differs from its value in **each** replay case.

**Open question.** Could one shared act warrant the whole sentence for either voice? The Lean theorem gives a conditional answer. If each party can recognize the shared act from its own view, and their terms link that act to both performances, either can warrant the whole sentence in its own order. The parties still owe an account of what that act is, how each recognizes it here, and why the link to both performances holds. Merely giving a shared record the label “live” would assume the point at issue.

### Discussion record · November 30, 2026

Jeremy chose `fm/lean` as the common home for this reconstruction. We opened with the v2 spine’s `B_PERFORMANCE` question. Its live/replay comparison holds alignment fixed so that the difference under examination is what was done. This leaves the origin of the parties, the identification of the encounter, and F2's formal orbit as separate questions. The source is the review draft `backbone_v2.json`, SHA-256 `e86898be5294b3c314da932b65dfecf62a8384a7dd450927d543ecbd48e9ea1e`, which identifies frozen source revision `b22e001fd996014edbd541f32450516130f83bb3`.

The earlier Genesis modules `ReciprocalHandoff.lean` and `EncounterAlignment.lean` examine reproducibility of answers and alignment of local entries. This file asks the narrower question of soundly affirming a claim **here**, even if the reader can decline to answer elsewhere.

The original `EncounterPerformance.lean` module contains five theorems checked by Lean 4.33.0. `#print axioms` reported no axiom dependencies for `warrantsAt_iff` or `shared_act_suffices`. For `Replay.warrants_live_iff`, `Replay.transcript_cannot_warrant`, and `Replay.own_indicators`, it reported only `propext` (propositional extensionality).


## Reviewing the v2 spine

Open the [v2 graph](../../dag/derivations/01_pregenesis/owe_05/reciprocal_witness_review/backbone_v2.json) for its 106 nodes and 24 original bridge IDs. The [reconciliation](../../dag/derivations/01_pregenesis/owe_05/reciprocal_witness_review/bridge_reconciliation.json) records the two reviews edge by edge. The [source map](flat_sources.json) gives the present filenames for the graph’s historical citations and identifies the replay for each applicable bridge.

From this directory, `lake build SpineReplays` rechecks the six bridge examples. The [current verification receipt](checkpoint_verification.json) records compilation and duplication checks. The [original replay receipt](https://github.com/dbccpage/omega_codex/blob/95b0e7495808cd3ae8844a1908a3ac361a0d98f2/fm/lean/spine/verification.json) preserves the historical paths, input hashes and axiom reports.

### Opening question for the debate

Start at `B_PERFORMANCE`. Give each party the same view in a live exchange and in an exchange with one replayed answer. [EncounterPerformance](EncounterPerformance.lean) characterizes exactly which claims each can warrant from that view. [EncounterAlignment](U1/EncounterAlignment.lean) asks what identifies the encounter the local entries refer to. At `B_RECIPROCAL`, the parties still have to say what binds an act they can both recognize to what each did here. `F2` supplies the separate mathematical comparison with a free, single-orbit partner.

The [opening argument at B_RECIPROCAL](../../dag/derivations/01_pregenesis/owe_05/reciprocal_witness_review/B_RECIPROCAL.md) gives the shared-pencil example, the separate test for each voice, and the two one-sided replays.
