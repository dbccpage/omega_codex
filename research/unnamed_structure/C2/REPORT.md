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

## What is owed

- `Ends` locally defines the partner form from DER-331. Its `oneOrbit` is a propositional coverage condition. An involution alone can fix a point. Even a free involution can swap several disjoint pairs or live on an empty carrier.
- The relation form requires full support. A symmetric single pair on a bigger carrier is also possible. DER-102's `s2` supplies the graph fixture. The quotient form records one occurrence as a class of covering pairs modulo exchange. In `occurrence_iff_ends` the conversion from that class is propositional. It does not choose a representative in `Type`.
- OWE-202 gets a price in the fixed-carrier relation signature of DER-402. The two permissible outputs are `(a,b)` and `(b,a)`. The implication to unique choice is checked. OPEN (OWE-200) is the converse `UniqueChoice → BinarySelection` or a suitable independence proof. The swap obstruction concerns invariant selection, so it does not separate the bare logical principles.
- For a partner map supplied as data, an already chosen end gives the oriented relation directly. To obtain the unique pointed map into arbitrary targets, the proof uses decidable equality. `selection_orients` gets that data from the same uniform selection principle, using its consequence for unique labels. The bare statement that every such oriented presentation is initial from only a specified end, with no further principle, stays OPEN here.
- The universal property is uniqueness **of classes of equivariant maps**. Among the declared single-orbit objects, a class identifies two maps when one is the other after the target swap. The theorem proves existence and uniqueness of these classes with source equality decisions. Raw maps have the swap ambiguity. A wider category or an initiality theorem for arbitrary symmetric relation carriers is OPEN.
- For OWE-350, a point of `BAut(Bool)` may be expressed as a two-element type with merely an equivalence to `Bool` in a univalent host. The untruncated statement would identify paths of presented pairs with equivariant isomorphisms, retaining the self-swap as a distinct path. The quotient here records classes. See the [Cubical Agda plan](../../../docs/cubical_agda_track.md).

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
| DER-02, DER-45, DER-103 | Keep their oriented reading or ordered input where used. The symmetric or unpointed subresults can stand separately. |
| DER-330 | Keep the exchange and relative-label result. It already prices a basepoint for absolute labels. |
| DER-337 | Keep the externally licensed, oriented trial as its own comparison. |
| DER-400, DER-402 | Keep the ordered relation prices in their declared signatures. DER-402 is the unique-choice comparison for OWE-202. |
| DER-401 | Keep the supply equivalence and the three negative comparison classes. Its quiver and pointed-map clauses retain their scope. |
| OWE-02, OWE-03, OWE-202 | Restate the floor's supplied witness as a single free orbit, separate the existing symmetry extension from later admissions, and propose registering the binary-selection price. |
| DER-500 | Keep succession and its admitted step order downstream. |

Checked with Lean 4.33.0, file by file. The axiom output and the false-statement audit
are in this folder.
