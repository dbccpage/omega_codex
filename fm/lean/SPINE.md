# The supported dependency spine

**Start with the question you want to answer.** If someone asserts that two
designated things differ, what would let you conclude that they are unequal?
If a comparison returns a number, what would let you count it as zero? These
questions can be asked independently. Each has a short Lean answer once its
terms are supplied. Which, if either, belongs at the beginning remains open.

## Where to enter

| Starting terms | What follows | What to inspect |
| --- | --- | --- |
| A carrier, a positive relation, two endpoints, a witness on that pair, and irreflexivity | Identifying the endpoints would produce a forbidden self-witness. The endpoints are unequal. Remove irreflexivity and even a one-element carrier can have a positive self-witness. | [Primitive difference](PrimitiveDifference.lean) · [Witness controls](../../lean4/OmegaCodexEschaton/PrimitiveWitness.lean) |
| Two input places, a value for each comparison, and a predicate on the values | The parties can state which results count as zero. To infer unequal inputs from a nonzero comparison they must also supply diagonal zero. Symmetry and transitivity enter when the argument needs them. | [Difference vocabulary](DifferenceVocabulary.lean) |
| Two presentation carriers and scoped translations | A missing image can prevent totalization. Given total maps with both round trips, the parties can construct an explicit bijection. This branch needs no observer or contact record. | [Descent](PresentationDescent.lean) · [Inverse maps](InverseMaps.lean) |
| Choose an anchor. Applying the partner operation twice returns to that anchor, and iteration from it reaches every position. A Boolean report distinguishes the anchor from its partner. | Every position is one of those two, and the report tells them apart. A three-position cycle shows why the two-step return matters. Identifying the pair with a particular encounter is a further question. | [Partner orbit](PartnerOrbitCoverage.lean) · [Existing bridge review](../../dag/derivations/01_pregenesis/owe_05/reciprocal_witness_review/B_RECIPROCAL.md) |

A proposition that some witness exists can discard which witness was given.
Likewise, taking the complement twice gives a double negation
constructively. Turning that into a positive relation requires another law.
Those distinctions matter before any quotient is formed. Equality of two
participants’ readouts leaves the identity and felt quality of their
encounters open.

## When does a witnessed difference count as nonzero?

**Statement** — If a zero verdict for the ordered pair `(a, b)` would imply
`a = b`, a witnessed irreflexive difference on that pair counts as nonzero.
Here “nonzero” means that the comparison result fails its supplied zero test.

**Holds On (Terms)** — The relation `r` and comparison `D` use the same two
inputs in the same order. We have a witness of `r a b`, a rule excluding
`r x x`, and a predicate `Z` saying which results count as zero. The extra
term for this proof is `Z (D a b) → a = b`. Try assuming the comparison
counts as zero. The extra term identifies the endpoints, so the witness
would give a forbidden self-witness. This proves `¬ Z (D a b)`.

**Discharges / Extends** — This supplies one conditional bridge between the
relation and comparison entries above. A fixed comparison detects every
`r` witness exactly when no witnessed pair counts as zero. One way to
prove this is to identify a feature the witness distinguishes and show
that a zero verdict forces agreement on that feature.
The comparison can forget other features. Which pair and comparison the
parties can supply remains open.

**Counterexamples / Excluded Scope** — Think of two panels, each with a left
and a right switch. Panel A is (off, off). Panel B is (off, on). The witness
says their right switches differ. Both comparisons return a bit, with
`false` counting as zero.

| What the comparison reads | Panel A | Panel B | Result |
| --- | --- | --- | --- |
| Right switch | off | on | `true` (nonzero) |
| Left switch | off | off | `false` (zero) |

Checking the four possible pairs of bit readings proves that a zero verdict
means the selected bits agree. That supplies the feature-agreement term
independently of the example. Even the successful right-switch comparison
can give zero for panels that differ only on the left.

countermodel: The left-switch comparison gives zero on every diagonal pair and on A and B, even though the witnessed relation is irreflexive.

obstructs: Endpoint inequality and diagonal zero alone cannot establish a nonzero comparison on the witnessed pair.

**Lean / Rust / Receipt Pointers** — `witnessed_nonzero_of_zero_reflects_eq`
checks the equality argument. `detects_iff_no_zero_witness` gives the exact
test. `right_switch_detects` proves detection for every right-switch witness,
and `missed_right_switch` checks both readings on the same panels.
[Lean source](WitnessedComparison.lean) · [Lean axiom output](verification/checkpoint_axioms.txt).

## What the repaired proofs give you

1. **Choosing a classifier.** The matrix compares nine readings on a supplied
   setting. In its classical reading the 72 ordered cells consist of 21
   implications and 51 countermodels. Four implications to locatedness use
   classical decidability. Giving a Boolean classifier together with a
   correctness proof permits evaluation when its implementation computes.
   Proving that one exists in `Prop` supplies a different result. A uniform
   constructive implication from A to Bl would decide excluded middle in
   `Prop` for arbitrary propositions. [PrimitiveCore](PrimitiveCore.lean)
2. **Changing coordinates.** One section equation suffices for the left
   inverse on the pullback quotient. For example, let equality of bits count
   as zero difference. Project a pair onto its first bit, then pair that bit
   with false. This sends (true, true) back to (true, false). The two pairs
   agree under the comparison, so they represent the same quotient class.
   There are two classes, one for each value of the first bit. The older two-law theorem
   remains callable. [ZeroEquivalence](ZeroEquivalence.lean)
3. **Testing equality of behavior.** Give two finite presentations, their
   starting states, a list of contexts and decidable readout equality.
   `distinguishingWord?` returns either no word or a word over those contexts
   whose two readouts differ. A returned word has length strictly below
   `n * m`. On the test pair the word was one tick, `some [()]`. The matching
   pair returned `none`. The original Boolean lookup budget describes the
   decision procedure. Certificate reconstruction does additional work.
   [Finite presentation procedure](Presentation.lean)
4. **Executing a response.** From a replay starting at `genesisP`, protection
   implies retention, assertion, distinct endpoints and in-range positions.
   An active obstruction has an offered extension. When the state is live
   and licensed, the block that sets the budget to one and adds the separating
   column resolves it. In the halted control the funded block is offered and
   leaves the state untouched. A second, live control offers a same-level
   repair with no budget and also stays put. The simulator supplies its store,
   event meanings and clock. [Passage](PrimitivePassage.lean)

Additional controls separate invariance under a swap from equivariance when
the output also swaps, and show how an active observer can leave freedom off
the image. Cross-object transport can detect a reversed target. The
initiality obstruction for `bigObj n` applies to that family. The
unrestricted terminal-object question in `Pres2` has a negative theorem.
The automorphism and quotient results use their specified equalities and
isomorphisms. [Swap control](PrimitiveDifference.lean) ·
[Off-image control](PresentationIdentity.lean) ·
[Transport](PresentationNaturality.lean) · [Endpoint models](PrimitiveCats.lean)

The [compressed declaration view](spine_declarations.json.gz) contains all
5,637 kernel declarations owned by the 55 selected modules, including
generated and private declarations. It records 7,353 named endpoints,
direct type and body dependencies, ordered binders, and transitive axioms.
Very large types have a bounded text display. An owner, fully qualified
name, and source and compiled-object hashes identify the exact type.
The [exporter](../export_spine_declarations.py) regenerates this view after
the scoped build in the [verification receipt](checkpoint_verification.json).

## Where the physical interpretation is still owed

Take rational coordinates satisfying `x² + y² + z² = 1`. Expanding the
square of that sum expresses the sum of the three fourth powers in terms
of the mixed products. Lean checks the polynomial identity and its
unit-sphere specialization. Calling those coordinates a prepared quantum
state would require a preparation, an interpretation of each coordinate
and a comparison with measurements. The algebra supplies none of those
identifications. [FiniteQM](FiniteQM.lean)

One theorem with “Gleason” and “tomography” in its name takes integer
arguments. Among its conclusions, equality of four specified linear
readouts forces equality of four integer entries. Its other conjuncts
are explicit arithmetic identities and obstructions. Its type supports
those claims. A theorem selecting Hilbert space and a probability law
from a primitive relation would need different terms and a different
conclusion. Eschaton remains a proof of concept.
[Exact closure statement](DerivationDagQMClosure.lean)

## Audit trail and next repairs

The [source map](flat_sources.json) keeps three views. `local_imports`
records compiler input dependencies, including the effective imports of
the four shared-source modules. `kernel_spine` records selected elaborated
types, constants used in their types and bodies, and transitive axioms.
`research_spine` labels the terms, conditional bridges, counterexamples
and open interpretation questions. The [existing v2 claim graph](../../dag/derivations/01_pregenesis/owe_05/reciprocal_witness_review/backbone_v2.json)
retains its 106 nodes and 24 bridge records. A source citation or import
does not promote a research edge.

The walk covers the seven modules under `lean4/OmegaCodex` and the 29
under `lean4/OmegaCodexEschaton` at main revision
`a295bb3d22a709dad391843f05fa8f059b03f6b7`. The 23 newcomers required
35 additional supporting modules. Across the 36 roots, 31 retain all
non-import text, four share existing physical sources, and Presentation
adds the executable certificate. The ordered import translations are
checked against the pinned originals. Four dependencies use archived blobs from
`b22e001fd996014edbd541f32450516130f83bb3`: Ignition,
AutonomousStepping, FClassDistinctness and LocalReuse. The source map names
the revision, path and SHA-256 for each input. The older Lake package,
source-mutation tests and receipts still use four original proof bodies.
FM imports those bodies through single-line modules. For integral stagings,
use `StagingCore`; the flat name `Core` already belongs to another theory.

The raw comparison interface is universe-polymorphic. The extracted
inverse-map interface retains the two `Type` carriers of the original API.
The local import closure of presentation
descent fell from 13 modules to two, including descent itself. Each new
interface has zero local imports. There is no corresponding claim that
every proof became shorter. The formal `Presentation.Compression` is a
surjection preserving actions and readouts. Its identity map qualifies.
File counts, source bytes and import closure measure separate changes.
The next work follows this order.

1. For a proposed comparison, identify the feature it reads and prove that
   its zero verdict preserves that feature. The [witnessed difference bridge](WitnessedComparison.lean)
   checks the right-switch example. Other choices of readout need their own evidence.
2. If developing the simulator independently of the matrix, move
   `inducedSetting` and its transport theorem into a downstream adapter,
   preserving callers. The minimal comparison and inverse-map interfaces
   already have independent import closures.
3. Give each proposed physical identification its own interpretation and
   comparison with evidence. Preserve the finite countermodels as tests.

For the full local corpus dispositions, open
`_genesis_lean/dags/lean_corpus_dispositions.json` in the sibling checkout.
It distinguishes physical files, hash-equivalence groups, historical source
locators and PostgreSQL declaration headers. Its retrieval probe found 851
sample vectors, including 181 in the five searchable collections. The Lean
search lane returns lexical header hits. The checked proof bodies and
dependency edges here came from source and Lean elaboration.

A bounded retrieval repair would join a small, source-pinned declaration
sample to the vector lane and let a hit fetch its exact proof span. Compare
a paraphrased query with the lexical result, verify the cosine distance
and rehash the returned source. Expanding that sample is a separate
decision after the query and source-span checks pass.
