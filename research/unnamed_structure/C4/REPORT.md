# C4

The unnamed structure supplies a swap. It carries no criterion that selects a physical regime.
Classical probability, quantum dynamics and no-signalling models add different data to that pair.
Local differences can be given without a global state space. Gluing can fail, and dephasing can lose information.
Whether these constructions describe our world or a different one remains OPEN.

| Checked statement | Lean name under `Unnamed` | Axioms | Status |
|---|---|---|---|
| Every supplied single orbit embeds in a four-point carrier admitting a half exchange | `QuantumFork.half_exchange_on_four` | none | FORCED |
| The exchange has no square root on its own carrier | `QuantumFork.no_internal_half_exchange` | none | FORCED |
| A four-cycle extends the Boolean pair and supplies the half exchange | `QuantumFork.four_point_half_exchange` | none | FORCED |
| Any injective extension with a half exchange needs four distinct points | `QuantumFork.half_exchange_needs_four` | none | FORCED |
| The antisymmetric coordinate squares to −1 in the symmetric scalar case | `QuantumFork.antisymmetric_square` | propext, Quot.sound | FORCED |
| An arbitrary two-by-two scalar square root yields a scalar square root of −1 | `QuantumFork.scalar_half_exchange_requires_root` | propext, Quot.sound | FORCED |
| A root of −1 gives symmetric matrix entries over a field where 2 is invertible | `QuantumFork.scalar_half_exchange_of_root` | propext, Quot.sound | PRICED |
| The scalar half exchange over those fields exists iff a root of −1 exists | `QuantumFork.field_half_exchange_iff` | propext, Quot.sound | PRICED |
| The cleared-denominator Gaussian half step squares to four times the swap | `QuantumFork.gaussian_half_exchange` | none | FORCED |
| Diagonal inclusion followed by dephasing gives the identity | `QuantumFork.diagonal_retract` | propext | FORCED |
| The four independent sign conjugations sum to four times the included shadow | `QuantumFork.sign_average_gives_retraction` | propext, Quot.sound | FORCED |
| Opposite coherences give the same diagonal | `QuantumFork.phase_lost` | none | FORCED |
| Every retraction onto this included diagonal lacks a full recovery map | `QuantumFork.no_full_recovery_from_retraction` | propext | FORCED |
| Any retraction onto the included diagonal identifies states with distinct imaginary coherence | `QuantumFork.retraction_loses_imaginary_coherence` | propext | FORCED |
| Support-level classical compatibility is equivalent to a section | `LocalDifference.classical_iff_glues` | none | FORCED |
| Sections on one context recover the original pair with its swap | `LocalDifference.one_context_recovers` | Quot.sound | FORCED |
| Two inhabited matching supports over one shared interface glue | `LocalDifference.two_contexts_glue` | none | FORCED |
| Two copies of the unnamed structure mapping to one overlap glue | `LocalDifference.two_pair_presheaf_glues` | none | FORCED |
| Nonnegative integer tables for two binary contexts glue at the same scale when overlap marginals agree | `LocalDifference.two_binary_tables_glue` | propext, Quot.sound | FORCED |
| The PR table has the stated parity support and unit one-bit marginals | `LocalDifference.pr_table_support`, `pr_table_matching_overlap` | none | FORCED |
| Each PR overlap reads the party whose setting is shared | `LocalDifference.pr_overlap_is_shared` | none | FORCED |
| The PR incidence presheaf has no section | `LocalDifference.pr_no_section` | none | FORCED |
| A triangle of identity restrictions does have a section | `LocalDifference.triangle_can_glue` | none | FORCED |
| The supported Specker triangle has no section | `LocalDifference.specker_no_section` | none | FORCED |
| The weighted Specker table has no nonnegative extension | `LocalDifference.specker_no_nonnegative_extension` | propext, Quot.sound | FORCED |

## What is owed

- The discrete cost is the number of points in a carrier into which the given pair embeds injectively and on which the square of the supplied map restricts to the exchange. Four is attained for every C2 object by using its carrier times a two-position cycle index. The construction needs neither decidable source equality nor a selected end. The scalar comparison instead fixes two coordinates and admits ring or field operations. Over fields of characteristic different from two the price is an element squaring to −1. DER-262 proves the separate Gaussian-rational classification and rational no-go. OPEN is a construction of a scalar field, dynamics and measurements from the C2 bill alone.
- `Cover` supplies context and overlap types and incidence maps. Each local fibre has its own swap. L3 moves into the index and fibre universes. One context here has no overlaps. Two contexts are compared over one combined overlap with matching supports. For binary contexts with shared outcome B, the weighted theorem constructs a nonnegative Int table on (A,B,C) at the original scale. It couples the two marginal rows independently for each value of B. The theorem neither requires division nor imposes conditional independence. OPEN is a Lean extension of this coupling to arbitrary finite outcome sets in the declared scale. Two separately modelled overlaps can impose conflicting equations. See M15 and M16. Three contexts are the first possible support failure in the stated comparison with at most one combined overlap per pair. The identity-restriction triangle glues. DER-200’s PR table gives a second checked model, with four contexts and matching weighted marginals.
- `IsClassical` means supported deterministic gluing in the declared incidence diagram. Classicality for empirical probabilities needs a **nonnegative global distribution with the prescribed marginals**. One supported tuple alone is insufficient. The Specker model identifies each local antialigned pair with its first bit and restricts to the shared bit. Its uniform two-cell tables agree on each overlap. The table theorem and the support theorem are separate checks. OPEN is a general translation from the Codex's weighted empirical models into a distribution-valued presheaf with positivity-preserving gluing.
- The retraction uses trace-two, positive semidefinite two-by-two Hermitian numerators over Gaussian integers and their nonnegative diagonal masses. Every retraction of that same diagonal inclusion identifies a coherent state with the included diagonal of its image. Therefore it loses at least one imaginary coherence distinction. Retractions with additional side information or target spaces have a different comparison class. OPEN is a theorem that relates the norm of the Bell-positive-extension residual to the information lost by this dephasing.
- OWE-15 supplies capacity conservation. DER-84's `chsh_sq_le_eight_of_law` bounds the declared readout and separates the PR fixture. DER-79's `ceiling_table_violates_capacity` and DER-85's `countCapacity_violates_law` refute the bare counting proposal for that law. OWE-14 separately prices reciprocity. OPEN is necessary and sufficient quantum realizability derived from the unnamed structure for a specified family of empirical tables. Finite operator models on main add their own state and measurement hypotheses. The capacity bound supplies a test in one setting and leaves the physical selection question open.

## Carrier table at the pinned main revision

| Carrier | Data and scalars | Admitted data | Checked result and boundary |
|---|---|---|---|
| Classical probabilities and updates | `ClassicalCorner.Vec2Q`, `Mat2Q` have integer entries. `ChshRepairFloor.Assign` has four Boolean measurements. Mixtures carry nonnegative Nat weights, with Int table entries on a common scale. | Nonnegative normalized masses, column-stochastic kernels, and one hidden-variable distribution or stochastic representation for the Bell-local class. | `preservesStates_iff_stochastic`, `ClassicalPackage.mixture_of_functions`, `ChshRepairFloor.local_iff_stochastic`, `repair_floor`. `reversible_iff_permutation` in `ClassicalCorner` verifies the stated permutation family. That declaration verifies the two named permutation matrices. TFQ-0595’s compact prose mentions the general stochastic inverse statement, while its registered Lean module verifies indicators, scores and factorization. |
| Quantum calculations | `ClassicalCorner.GaussInt`, `AmplitudeBridge.GaussRat`, and `DropOneImports.M2` over Gaussian integers with a cleared denominator for the half step. Other modules admit operators and state functionals. | Scalar completion, inner product or state data, normalization, compatible measurement operators and probability interpretation. | `QuantumImports.import7_unforced`, DER-262 `rational_swap_no_square_root`, `gaussian_swap_square_roots`, DER-263 `phase_average_dephases`, and `TsirelsonOperatorSOS.tsirelson_state_square` in its operator/state class. IMG-03 and IMG-04 are imagined bridges from the floor. Exact Born and operator fixtures elsewhere do not discharge these bridges. |
| No-signalling tables | Int numerators for finite context/outcome tables, including `ChshRepairFloor.prBox`, the two-cell Specker supports and `ContextParityCertificates.MargAB`, `MargBC`, `MargCA`. | Common normalization and consistent overlap marginals. | `prBox_not_local`, `EmpiricalModel.chsh_prBox`, `specker_no_global_table`, `specker_needs_nonneg` and DER-164/201's signed-mass and contextual-fraction certificates. `ProjectionObstruction.Presheaf.SheafContextuality` already treats PR marginalization and the classical bound. Scoped support or positivity failures do not classify all these tables as quantum. |

## Source comparisons

Omega Codex main was `0fe1da579f0bb67baf650fe6ee79447f995c61bc`.
The cognitive warfare repository at `d469ec21e919b4e06d5ec557f60e6e20920d65` holds
papers 001 and 003 in `atlas/archive`. Paper 003 measures a residual after minimizing
distance to the convex class of Bell-local tables. Its `Bell.Observer.same_fiber_error_limit`
quantifies a different loss when two inputs share a readout. Paper 001 treats contextual
prediction and restricted recovery from observation fibres. TFQ-0607 proves idempotence and
annihilation in a cochain projection. TFQ-0673 transports a repair through commuting
retractions. The Projection Obstruction archive's two packages supply additional
restriction and geometric context. This slice uses DER-263's sign average to identify
the finite dephasing, and exhibits loss in its fibre.

- Bell (1964) assumes a local hidden-variable account for separated spin measurements. The measurement choices and correlators are additional to the unnamed structure. [Bell 1964](https://doi.org/10.1103/physicsphysiquefizika.1.195)
- Bell (1966) compares hidden-variable assignments for quantum observables and the hypotheses of impossibility proofs. Observable contexts are additional. [Bell 1966](https://doi.org/10.1103/RevModPhys.38.447)
- Kochen and Specker use compatible quantum observables and context-independent valuations. Projector constraints add structure to the pair. [Kochen–Specker](https://doi.org/10.1007/978-94-010-1795-4_17)
- Abramsky and Brandenburger supply measurements, a cover, outcomes and an empirical model. Their global distribution problem extends beyond the support-level incidence diagram here. [Sheaf-theoretic structure](https://arxiv.org/abs/1102.0264)
- Döring and Isham use a spectral presheaf over commutative contexts of an operator algebra. Those algebras and restrictions are supplied. [Daseinisation and the spectral presheaf](https://arxiv.org/abs/quant-ph/0703062)
- Spekkens starts from operational procedures and equivalences and tests ontological representations. The pair supplies no procedures or operational equivalence. [Generalized contextuality](https://arxiv.org/abs/quant-ph/0406166)
- Birkhoff and von Neumann start with experimental propositions and their projective or subspace calculus. The lattice structure is additional. [The Logic of Quantum Mechanics](https://doi.org/10.2307/1968621)

The [review statement mutations](../C6/REVIEW_MUTANTS.md) cover the additional theorems in this slice.
