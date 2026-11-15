# C2

The unnamed structure is a nonempty single orbit of a fixed-point-free involution.
Its partner map uses one operation and has no selected end.
Maps between such objects are unique modulo the target swap when source equality is decidable.
Extracting ordered data from a proposition-valued single pair is equivalent to binary selection.

| Statement | Lean name (namespace `Unnamed`) | Axioms | Status |
|---|---|---|---|
| Swapped presentations give equal occurrence classes | `occurrence_forgets_labels` | Quot.sound | FORCED |
| A quotient of covering presentations is inhabited iff the partner structure exists, given decidable equality | `occurrence_iff_ends` | none | PRICED |
| A supported single-pair relation is a partner graph and conversely, given decidable equality | `relation_iff_ends` | propext, Quot.sound | PRICED |
| The quotient of ends by lying in the same orbit has exactly one element | `unique_occurrence` | Quot.sound | FORCED |
| Raw equivariant maps between two such objects never form a singleton | `raw_maps_not_unique` | none | FORCED |
| Equivariant maps modulo the target swap form a singleton, given source decidable equality | `unique_map_class` | Quot.sound | PRICED |
| A selector invariant under self-swap is impossible | `no_invariant_selection` | none | FORCED |
| A chosen end and decidable equality give pointed initiality | `orient_initial` | Quot.sound | PRICED |
| The result is isomorphic to the repository's one-occurrence object | `oriented_iso_oneOcc` | Quot.sound | PRICED |
| Uniform ordered extraction and binary selection imply each other | `extraction_iff_binary_selection` | none | PRICED |
| Selecting in exact two-element fibres entails unique choice | `binary_selection_implies_unique_choice` | none | PRICED |
| Every end is supported and a one-point carrier is excluded | `partner_supported` | none | FORCED |
| Injective re-housing preserves and reflects the partner relation on the image | `rehouse_partner` | none | FORCED |
| A decidable presentation is equivariantly isomorphic to the Boolean model | `iso_bool` | none | PRICED |
| Binary selection supplies both a chosen end and decidable equality for the pointed rebuild | `selection_orients` | Quot.sound | PRICED |
| The Boolean graph is the symmetric relation of DER-102 | `Presentations.bool_graph_iff_s2` | none | FORCED |
| Freeness on a covered single orbit implies the involution law | `Presentations.free_single_orbit_is_involutive` | none | FORCED |
| The occurrence class is independent of the representative end | `Presentations.occurrence_independent` | Quot.sound | FORCED |
| With decidable equality, the quotient presentation and partner data round-trip for any given end | `Presentations.occurrence_roundtrips` | propext, Quot.sound | PRICED |
| A map class into the Boolean object exists exactly when source equality is decidable | `Presentations.maps_to_bool_iff_decidable` | Quot.sound | PRICED |

## What is owed

- `Ends` locally defines the partner form from DER-331. Its `oneOrbit` is a propositional coverage condition. With freeness and coverage the involution law follows. The bundled field is retained for compatibility. An involution alone can fix a point. Even a free involution can swap several disjoint pairs or live on an empty carrier.
- The relation form requires full support. A symmetric single pair on a bigger carrier is also possible. DER-102's `s2` supplies the graph fixture. The quotient form records one occurrence as a class of covering pairs modulo exchange. In `occurrence_iff_ends` the conversion from that class is propositional. The round trips add an actual map out of the quotient. Its inverse is defined at a supplied end, and the class is independent of this end. A uniform end selector is a separate task.
- OWE-202 gets a price in the fixed-carrier relation signature of DER-402. The two permissible outputs are `(a,b)` and `(b,a)`. The implication to unique choice is checked. OPEN (OWE-200) is the converse `UniqueChoice → BinarySelection` or a suitable independence proof. The swap obstruction concerns invariant selection, so it does not separate the bare logical principles.
- For a partner map supplied as data, an already chosen end gives the oriented relation directly. To obtain the unique pointed map into arbitrary targets, the proof uses decidable equality. `selection_orients` gets that data from the same uniform selection principle, using its consequence for unique labels. C6 shows that existence of a pointed-initial orientation for each given object is equivalent to unique choice into Bool. That result concerns existence in Prop. OWE-202 concerns a uniform function that returns ordered data from proposition-valued single pairs.
- The universal property is uniqueness **of classes of equivariant maps**. Among the declared single-orbit objects, a class identifies two maps when one is the other after the target swap. The theorem proves existence and uniqueness of these classes with source equality decisions. The Boolean target also shows that the decisions are necessary for such a property over a class containing that target. Raw maps have the swap ambiguity. A wider category or an initiality theorem for arbitrary symmetric relation carriers is OPEN.
- For OWE-350, a point of `BAut(Bool)` may be expressed as a two-element type with merely an equivalence to `Bool` in a univalent host. The untruncated statement would identify paths of presented pairs with equivariant isomorphisms, retaining the self-swap as a distinct path. The quotient here records classes. See the [Cubical Agda plan](../../../dag/derivations/08_finite_to_continuum/cubical_agda_track.md).

## Six criteria

The comparison classes are the existing pointed witnessed relations and the supported single-orbit objects with equality decisions. Atom claims across bills need a grammar and a comparison of interpretations.

| Criterion | Unnamed structure | `oneOcc` |
|---|---|---|
| Non-trivial | FORCED. A nonempty singleton fails freeness. | FORCED. `Beginning.oneOcc_ne`. |
| Atom | OPEN in a common grammar. The quotient-map result compares objects satisfying the bill. | OPEN in a common grammar. DER-401 rules out production in three specific classes. |
| No container | FORCED in the operational sense of support, nonemptiness and injective re-housing on the image. The ambient Lean carrier is admitted. | FORCED for unglued supported ends and re-housing as in DER-333. The sorts are admitted. |
| Local | FORCED in the stated class. The graph and orbit bill is internal to the object, and those objects have the unique-map-class property with equality decisions. A converse over a larger class is OPEN. | PRICED by restricting the local bill to an exhaustive pair and its one-way relation. The irreflexivity bill alone allows wider models. |
| No order | FORCED in the sense of exchange of presentations, with no invariant end selection. | Fails unpointed exchange. The pointed morphisms fix both ends separately in DER-102. |
| Reflective | The Boolean presentation is admitted. `iso_bool` works with equality decisions. Other doors are C5. | The Boolean presentation is admitted and its order is selected. `Beginning.oneOcc_iso_d2`. |

## Existing results and direction audit

Source is Omega Codex main at `0fe1da579f0bb67baf650fe6ee79447f995c61bc`.
DER-331 already gives the partner relation, the deck swap and the comparison to reversal.
The involution study's `no_initial_unordered` rules out initiality for raw unordered
pointings in classes containing `s2`. This slice changes the comparison to equivariant
maps and then quotients those maps. `PointedInitiality.d2_initial` and
`Beginning.oneOcc_initial` remain the ordered comparisons. The archived Genesis
`PrimDiff` and `PrimitiveCats` supply the older relational fixtures and morphism comparison.
The integration registry used for cross-checking is under `dag/derivations/integration`.

| R1/R2 use of direction at the pinned revision | Proposed treatment |
|---|---|
| R1 floor text | Restate around a single free orbit. State selection before citing the ordered comparison. |
| DER-102, DER-333, DER-335 | Keep for ordered pointings, unshared directed ends and their morphism classes respectively. |
| DER-331 | Keep the quiver and independence blocks as ordered comparisons. Reuse the directionless half-occurrence block. |
| OWE-05 and DER-56 | Restate the floor cross-reference. Keep directed root-cut normalization as a separately supplied condition. The same census already has the symmetric alternative. |
| DER-01, DER-03, DER-87 | Keep the symmetric counterpart, the swap-equivariant census and the obstruction for merging a related pair. Their directional or indexed cases retain their own assumptions. |
| DER-02, DER-45, DER-86, DER-103, TFQ-0537, TFQ-0630 | Keep the designated pair and ordered witness, readout or step comparisons where used. Their symmetry and noncollapse subresults stand on their stated hypotheses. |
| DER-90, DER-183, DER-403, OWE-44 | Keep the ordered counterexample, selected Boolean basepoint, or pointed predicate in each respective statement. |
| DER-330 | Keep the exchange and relative-label result. It already prices a basepoint for absolute labels. |
| DER-337 | Keep the externally licensed, oriented trial as its own comparison. |
| DER-400, DER-402 | Keep the ordered relation prices in their declared signatures. DER-402 is the unique-choice comparison for OWE-202. |
| DER-401 | Keep the supply equivalence and the three negative comparison classes. Its quiver and pointed-map clauses retain their scope. |
| OWE-02, OWE-03, OWE-202 | Restate the floor's supplied witness as a single free orbit, separate the existing symmetry extension from later admissions, and propose registering the binary-selection price. |
| DER-500 | Keep succession and its admitted step order downstream. |

The audit scanned the registered R1 assignments and references to the floor signatures in the 538-node DAG at `3a321bc8ac73828e20c49252af9baa6d4dfae227`. Here direction means a selected order of the two ends or dependence on the oriented floor comparison. Independently supplied orders on geometry, computations or histories remain downstream.

Checked with Lean 4.33.0, file by file. The axiom output and the false-statement audit
are in this folder.

The [review statement mutations](../C6/REVIEW_MUTANTS.md) cover the additional theorems in this slice.
