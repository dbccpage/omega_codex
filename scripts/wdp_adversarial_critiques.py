"""
Dual-Adversary Critiques and Missing Test Prescriptions for DER-57 through DER-75.
Witnessed Difference Programme (WDP) Layer 6 derivation nodes.
Strict claim hygiene: zero forbidden words.
"""

ADV1_WDP_CRITIQUES = {
    "DER-57": {
        "soundness": (
            "Verified across 29 Lean theorems in GuardedScheduleTopology.lean using core axioms propext and Quot.sound. "
            "Formalizes task start/finish scheduling and prefix-safety under finite capacity. "
            "Vulnerability: Operates on simplified boolean words (List Bool) where false is start and true is finish; "
            "it does not model concurrent task execution, overlapping memory access, or dynamic priority preemption."
        ),
        "prose_vs_code": (
            "Prose characterizes this as an exact 5-gate admission-and-view guard topology for full schedule complexes. "
            "Lean formalization models a single integer supply counter tracking net start/finish events in a sequential trace."
        ),
        "boundaries_assumptions": (
            "Boundary conditions: Supply = 0 (refuses start); empty trace; maximal capacity. "
            "Unstated assumption: tasks cannot fail or abort abnormally; every started task emits a finish event."
        ),
        "missing_unit": (
            "Unit: (1) Lean theorem formalizing task abort/cancellation semantics and capacity reclamation; "
            "(2) Python unit test verifying 5-gate transition table against non-boolean task payloads."
        ),
        "missing_integration": (
            "Integration: Seam test between DER-57 schedule safety and DER-72 WDP Batch 10 transport composition."
        ),
        "missing_e2e": (
            "End-to-End: Replay test verifying that capacity refusal halts execution when supply is exhausted across multi-phase schedule executions."
        ),
        "missing_mutation": (
            "Mutation: Invert capacity decrement on task start (e.g. supply + 1 instead of supply - 1); verify that prefix-safety validation fails closed."
        ),
    },
    "DER-58": {
        "soundness": (
            "Verified across 18 Lean theorems in FoundationalBridges.lean with propext and Quot.sound. "
            "Formalizes distinction between empty inscription and nested empty inscription (markA vs markB) and height bounds. "
            "Vulnerability: Inscription distinction is established for exactly two syntactic constructors (empty vs nest empty); "
            "it does not establish distinction over arbitrary inductive terms without external syntactic decidability."
        ),
        "prose_vs_code": (
            "Prose presents substrate certificates as establishing endogenous orbit-weight forcing across arbitrary carriers. "
            "Lean code establishes inequality for two fixed inscriptions and finite tree height properties."
        ),
        "boundaries_assumptions": (
            "Boundary conditions: Tree height 0; two-element mark alphabet. "
            "Unstated assumption: mark identity is syntactically decidable via pattern matching on inductive constructors."
        ),
        "missing_unit": (
            "Unit: (1) Lean theorem generalizing mark separation to arbitrary nested terms under constructor injectivity; "
            "(2) Python unit test testing orbit weight conservation under group actions on finite carriers."
        ),
        "missing_integration": (
            "Integration: Seam test linking DER-58 height bounds with DER-67 dyadic refinement towers."
        ),
        "missing_e2e": (
            "End-to-End: Derivation test tracking substrate certificate issuance from initial mark to OWE-05/OWE-06 bridge targets."
        ),
        "missing_mutation": (
            "Mutation: Force markA = markB in mock evaluator; verify that substrate certificate generation immediately refuses."
        ),
    },
    "DER-59": {
        "soundness": (
            "Verified across 27 Lean theorems in ObserverAdapterCompleteness.lean. "
            "Establishes that sectioned sort maps have constructive sections and that fiber-constant predicates descend uniquely. "
            "Vulnerability: Requires the existence of a global constructive section (splitting); "
            "it does not cover observers where sections are only locally defined or obstructed by topological torsion."
        ),
        "prose_vs_code": (
            "Prose asserts observer adapter completeness across broad observation domains. "
            "Lean formalization assumes an explicit retraction map (section) is provided as a hypothesis."
        ),
        "boundaries_assumptions": (
            "Boundary conditions: Identity observer; empty fibers; constant functions. "
            "Unstated assumption: target observation sorts have decidable equality."
        ),
        "missing_unit": (
            "Unit: (1) Lean theorem showing obstruction to factorization when fiber-constancy fails on a 2-point fiber; "
            "(2) Python unit test testing observer adapter tables on non-surjective mappings."
        ),
        "missing_integration": (
            "Integration: Seam test connecting DER-59 readout factorization to DER-66 finite constraint representations."
        ),
        "missing_e2e": (
            "End-to-End: Multi-observer composition test verifying kernel inclusion preservation across cascaded adapters."
        ),
        "missing_mutation": (
            "Mutation: Mutate section map to return an out-of-fiber element; verify that unique factorization tests fail closed."
        ),
    },
    "DER-60": {
        "soundness": (
            "Verified across 54 Lean theorems in AdditiveTensorCompletion.lean. "
            "Constructs free commutative monoid over generators, quotiented by interchange laws, and signed Grothendieck completion. "
            "Vulnerability: Cancellativity is verified for free formal sums; "
            "it does not establish Grothendieck completion for non-cancellative monoids (which would collapse the group structure)."
        ),
        "prose_vs_code": (
            "Prose discusses independent-subsystem tensor costs in quantum-like systems. "
            "Lean code models formal lists of generators with quotiented permutation equivalence and integer pairing."
        ),
        "boundaries_assumptions": (
            "Boundary conditions: Empty tensor product (unit); single generator carrier; zero cost. "
            "Unstated assumption: generator type X has decidable equality."
        ),
        "missing_unit": (
            "Unit: (1) Lean theorem showing collapse of the Grothendieck completion under non-cancellative addition; "
            "(2) Python unit test verifying tensor cost additivity on multi-generator combinations."
        ),
        "missing_integration": (
            "Integration: Seam test between DER-60 Grothendieck completion and DER-61 dagger involution."
        ),
        "missing_e2e": (
            "End-to-End: Tensor factorization test checking that composite system costs equal sum of subsystem costs across update chains."
        ),
        "missing_mutation": (
            "Mutation: Mutate list equivalence quotient by removing the symmetry rule; verify that monoid completion validation fails."
        ),
    },
    "DER-61": {
        "soundness": (
            "Verified across 16 Lean theorems in DaggerObserverPairing.lean. "
            "Formalizes involutive dagger operation on signed carrier and positive-semidefinite bilinear pairing into 2D integer coordinates. "
            "Vulnerability: Positive-semidefiniteness is established over integer coordinates (Z x Z) using quadratic forms; "
            "it does not establish C*-algebraic positivity or continuous Hilbert space spectral decompositions."
        ),
        "prose_vs_code": (
            "Prose characterizes this as adjoint involution and conjugate bilinear symmetry for relational observers. "
            "Lean code formalizes an involution on discrete basis vectors with integer cross-multiplication."
        ),
        "boundaries_assumptions": (
            "Boundary conditions: Self-adjoint generators; zero vector; orthogonal basis pairs. "
            "Unstated assumption: involution is an automorphism of the underlying free additive carrier."
        ),
        "missing_unit": (
            "Unit: (1) Lean theorem showing that non-involutive maps violate dagger symmetry; "
            "(2) Python unit test evaluating positive-semidefinite matrix representations for small generators."
        ),
        "missing_integration": (
            "Integration: Seam test between DER-61 dagger pairing and DER-62 Gaussian integer quantum readout."
        ),
        "missing_e2e": (
            "End-to-End: Verification that composite adjoint operations satisfy (A . B)^dagger = B^dagger . A^dagger across multi-stage observer transformations."
        ),
        "missing_mutation": (
            "Mutation: Alter dagger involution to not invert composition order; verify that adjoint tests fail closed."
        ),
    },
    "DER-62": {
        "soundness": (
            "Verified across 24 Lean theorems in GaussianIntQuantumReadout.lean. "
            "Formalizes Gaussian integers Z[i], 2-point Parseval identity, 2-adic valuation obstruction preventing unnormalized unitary Hadamard in Z[i], 3 mutually unbiased bases for a qubit toy model, and discrete Noether conservation. "
            "Vulnerability: Operates on Gaussian integers Z[i] without square roots; Hadamard is unnormalized (factor of 2), and MUB overlap is scaled by 2 rather than 1/sqrt(2)."
        ),
        "prose_vs_code": (
            "Prose claims discharge of quantum readout, Bell entanglement, and Landauer erasure. "
            "Lean formalization establishes arithmetic identities over Z[i] integer components with cleared denominators."
        ),
        "boundaries_assumptions": (
            "Boundary conditions: 2D state space (qubit toy model); integer division roundoff; 3 discrete bases. "
            "Unstated assumption: unnormalized state vectors represent physical probability distributions through integer scaling."
        ),
        "missing_unit": (
            "Unit: (1) Lean theorem showing that normalization in Z[i] cannot be constructed for the vector (1, 1); "
            "(2) Python unit test testing discrete Bell inequality violation thresholds in cleared-denominator arithmetic."
        ),
        "missing_integration": (
            "Integration: Seam test between DER-62 Gaussian readout and DER-63 complex tensor balancing."
        ),
        "missing_e2e": (
            "End-to-End: Qubit transformation test executing Pauli X, Y, Z rotations on Gaussian integer state vectors."
        ),
        "missing_mutation": (
            "Mutation: Perturb the imaginary unit square i^2 = -1 to i^2 = +1 (split-complex); verify that Parseval and Hadamard obstruction tests fail closed."
        ),
    },
    "DER-63": {
        "soundness": (
            "Verified across 14 Lean theorems in ComplexTensorBalancing.lean. "
            "Covers two-component and four-component integer coefficient identities under Z_4 cyclic phase action. "
            "Vulnerability: Restricts phase rotations to the discrete fourth roots of unity {1, i, -1, -i}; "
            "continuous U(1) phase invariance is unaddressed."
        ),
        "prose_vs_code": (
            "Prose describes complex tensor balancing and broad phase equivalence. "
            "Lean code establishes finite cyclic group Z_4 action on 4-tuples of integers with integer division by 2."
        ),
        "boundaries_assumptions": (
            "Boundary conditions: Zero vector; 4-element phase orbit; division by 2 exactness. "
            "Unstated assumption: integer components are even whenever division by 2 is performed."
        ),
        "missing_unit": (
            "Unit: (1) Lean theorem showing failure of division by 2 on odd integer coordinates; "
            "(2) Python unit test testing Z_4 orbit invariants on randomly generated integer 4-tuples."
        ),
        "missing_integration": (
            "Integration: Seam test between DER-63 phase action and DER-62 Gaussian quantum readout."
        ),
        "missing_e2e": (
            "End-to-End: Cyclic phase invariance test asserting that four successive phase shifts return to the initial state vector."
        ),
        "missing_mutation": (
            "Mutation: Mutate fourth-root phase shift by omitting the negative sign on i^2; verify phase equivalence tests fail."
        ),
    },
    "DER-64": {
        "soundness": (
            "Verified across 19 Lean theorems in MarkedGaugeTransport.lean. "
            "Analyzes gauge transport along rooted spanning trees and fundamental cycle holonomies on Source-25 graphs. "
            "Vulnerability: Tree transport is path-independent because spanning trees contain zero cycles; "
            "holonomy invariance is established relative to fixed cycle bases rather than dynamic network re-topologization."
        ),
        "prose_vs_code": (
            "Prose claims gauge transport and tree defect invariance across general graphs. "
            "Lean formalization uses fixed cyclic triple renamings on natural number lookups from Source-25."
        ),
        "boundaries_assumptions": (
            "Boundary conditions: Trivial tree (single node); zero gauge shift; acyclic subgraphs. "
            "Unstated assumption: spanning trees are fixed and statically partitioned."
        ),
        "missing_unit": (
            "Unit: (1) Lean theorem showing non-trivial holonomy on non-tree chord edges; "
            "(2) Python unit test calculating cycle holonomies on non-planar graph benchmarks."
        ),
        "missing_integration": (
            "Integration: Seam test between DER-64 gauge transport and DER-75 terminal capstone replay."
        ),
        "missing_e2e": (
            "End-to-End: Gauge transformation invariance test verifying that global gauge shifts leave physical holonomies unchanged across the graph."
        ),
        "missing_mutation": (
            "Mutation: Invert sign of gauge connection on tree edges; verify tree defect invariance checks detect failure."
        ),
    },
    "DER-65": {
        "soundness": (
            "Verified across 18 Lean theorems in MeronThermoLimitConstants.lean. "
            "Establishes integer identities for cleared-denominator Meron actions and plaquette frustration lower bounds. "
            "Vulnerability: Meron configurations are modeled via discrete rational constants with cleared denominators; "
            "it does not evaluate the thermodynamic limit N -> infinity via continuous path integrals."
        ),
        "prose_vs_code": (
            "Prose speaks of thermodynamic scaling bounds and Meron action limits in field theory. "
            "Lean code establishes inequalities between fixed integer constants and rational multipliers."
        ),
        "boundaries_assumptions": (
            "Boundary conditions: Single plaquette; zero field frustration; minimal lattice volume. "
            "Unstated assumption: thermodynamic scaling coefficients can be bounded uniformly by rational numbers."
        ),
        "missing_unit": (
            "Unit: (1) Lean theorem showing stability of the frustration bound under localized perturbation; "
            "(2) Python unit test testing plaquette action sums on N x N 2D lattices."
        ),
        "missing_integration": (
            "Integration: Seam test between DER-65 Meron constants and DER-53 discrete Gauss-Bonnet curvature."
        ),
        "missing_e2e": (
            "End-to-End: Thermodynamic scaling simulation measuring total action divergence as lattice size scales up."
        ),
        "missing_mutation": (
            "Mutation: Mutate plaquette frustration lower bound constant to exceed maximum action; verify validation fails closed."
        ),
    },
    "DER-66": {
        "soundness": (
            "Verified across 26 Lean theorems in FiniteConstraintRepresentation.lean. "
            "Formalizes constructive sheaf gluing for constraints over explicitly covered finite scopes with row tables. "
            "Vulnerability: Sheaf condition is verified for finite discrete covers where overlap compatibility is decidable by exhaustive search; "
            "it does not extend to infinite open coverings or non-Hausdorff sites."
        ),
        "prose_vs_code": (
            "Prose claims canonical evaluation embedding and comprehensive constraint representation. "
            "Lean code models finite tables with list lookups and decidable row equality."
        ),
        "boundaries_assumptions": (
            "Boundary conditions: Empty cover; singleton scope; disjoint scopes. "
            "Unstated assumption: all constraint evaluations terminate in finite time."
        ),
        "missing_unit": (
            "Unit: (1) Lean theorem showing failure of gluing when pairwise compatibility holds on triple overlaps but fails on intersection; "
            "(2) Python unit test testing constraint satisfaction solver on SAT instances."
        ),
        "missing_integration": (
            "Integration: Seam test between DER-59 observer factorization and DER-66 canonical covers."
        ),
        "missing_e2e": (
            "End-to-End: Constraint verification test asserting that local solutions glue to a unique global assignment."
        ),
        "missing_mutation": (
            "Mutation: Corrupt overlap compatibility check by ignoring one boundary coordinate; verify gluing check fails."
        ),
    },
    "DER-67": {
        "soundness": (
            "Verified across 15 Lean theorems in DyadicPresentation.lean. "
            "Formalizes dyadic level orders (2^n), binary inclusion maps, and arithmetic residue pairing across refinement levels. "
            "Vulnerability: Operates with dyadic residue integers; "
            "it does not formalize 2-adic completions, Cantor space topology, or continuous projective limits."
        ),
        "prose_vs_code": (
            "Prose claims projective limits of refinement towers and compatible cochains. "
            "Lean code establishes integer inequalities and modulo arithmetic laws between levels n and n+1."
        ),
        "boundaries_assumptions": (
            "Boundary conditions: Level 0 (single point); level 1 (binary); level n -> infinity (unformalized). "
            "Unstated assumption: refinement steps are dyadic (branching factor 2)."
        ),
        "missing_unit": (
            "Unit: (1) Lean theorem showing injectivity of binary restriction fibers; "
            "(2) Python unit test testing dyadic tree traversal and bit-level arithmetic."
        ),
        "missing_integration": (
            "Integration: Seam test between DER-67 dyadic towers and OWE-10 open bridge obligation."
        ),
        "missing_e2e": (
            "End-to-End: Multi-level projective sequence test checking that restriction maps commute across level jumps (n -> n+2 vs n -> n+1 -> n+2)."
        ),
        "missing_mutation": (
            "Mutation: Mutate dyadic order formula 2^n to 2*n; verify that inclusion and order tests fail closed."
        ),
    },
    "DER-68": {
        "soundness": (
            "Verified across 10 Lean theorems in SelfReferenceBridges.lean. "
            "Formalizes self-reference bridges where reports factorize through presentation fibers without circular self-validation. "
            "Vulnerability: Avoids reflective paradoxes by staging report horizons through deferral; "
            "it does not formalize full reflective fixed-point combinators."
        ),
        "prose_vs_code": (
            "Prose describes self-reference bridges and linked-report factorizations. "
            "Lean code establishes that deterministic links imply fiber constancy on designated observation tables."
        ),
        "boundaries_assumptions": (
            "Boundary conditions: Trivial link (identity); undefined report; empty presentation fiber. "
            "Unstated assumption: evaluation horizons can be ordered to prevent cyclic dependency."
        ),
        "missing_unit": (
            "Unit: (1) Lean theorem showing that non-deferred self-reference causes ill-founded recursion; "
            "(2) Python unit test testing report cache invalidation on circular links."
        ),
        "missing_integration": (
            "Integration: Seam test between DER-68 linked reports and DER-69 functional classifications."
        ),
        "missing_e2e": (
            "End-to-End: Horizon evaluation test verifying that reports remain stable across cascading self-inspections."
        ),
        "missing_mutation": (
            "Mutation: Remove the deferral guard in the report evaluation loop; verify circularity detection raises exception."
        ),
    },
    "DER-69": {
        "soundness": (
            "Verified across 11 Lean theorems in FunctionalClassification.lean. "
            "Formalizes observer classification into linked, stable, and blind-spot states, showing that linked observers have no blind spots. "
            "Vulnerability: Blind-spot elimination is established relative to a declared finite set of presentation fibers; "
            "it does not establish zero blind spots against unanticipated external perturbations."
        ),
        "prose_vs_code": (
            "Prose claims zero-tolerance faithfulness and functional classification. "
            "Lean code defines three predicates and establishes implication lemmas between them."
        ),
        "boundaries_assumptions": (
            "Boundary conditions: All-blind observer (empty report); faithful observer (bijective); singleton state. "
            "Unstated assumption: observer classification is decidable for all declared predicates."
        ),
        "missing_unit": (
            "Unit: (1) Lean theorem showing that partial observers admit non-empty blind spots; "
            "(2) Python unit test classifying randomly generated observer tables into functional types."
        ),
        "missing_integration": (
            "Integration: Seam test between DER-68 self-reference and DER-69 blind-spot linkage."
        ),
        "missing_e2e": (
            "End-to-End: Observer robustness test measuring report stability under noise injection into blind-spot fibers."
        ),
        "missing_mutation": (
            "Mutation: Invert the blind-spot condition (e.g. blind_spot = true when report is faithful); verify classification tests fail."
        ),
    },
    "DER-70": {
        "soundness": (
            "Verified across 12 Lean theorems in AdmissionCount.lean. "
            "Formalizes monotone accumulation of admission mass and potential bounds across step histories for Source-16 states. "
            "Vulnerability: Operates on discrete integer potential functions (n, sum r, sum s, sum leftovers); "
            "it does not model non-monotone budget replenishment or continuous resource dissipation."
        ),
        "prose_vs_code": (
            "Prose claims substrate budget accounting and conservation identities. "
            "Lean code establishes that each of the 8 enabled transitions monotonically increments mass or preserves potential."
        ),
        "boundaries_assumptions": (
            "Boundary conditions: Initial empty state (zero mass); single step; maximal budget bound. "
            "Unstated assumption: admission costs cannot be negative or retroactive."
        ),
        "missing_unit": (
            "Unit: (1) Lean theorem showing that non-enabled transitions violate monotone ledger accumulation; "
            "(2) Python unit test testing mass and potential updates across 10,000 random transition sequences."
        ),
        "missing_integration": (
            "Integration: Seam test between DER-70 budget accounting and DER-45 primitive context floor."
        ),
        "missing_e2e": (
            "End-to-End: Budget exhaustion test verifying that execution terminates when cumulative admissions hit declared upper bound."
        ),
        "missing_mutation": (
            "Mutation: Mutate step mass update from mass + 1 to mass - 1; verify monotonicity assertions trigger immediately."
        ),
    },
    "DER-71": {
        "soundness": (
            "Verified across 10 Lean theorems in BalancePreservingEdits.lean. "
            "Establishes integer cycle laws and coboundary perturbation invariance for Source-25 directed tetrahedra. "
            "Vulnerability: Scoped to local tetrahedral edits on fixed graph topologies; "
            "it does not establish cycle space invariance under topological surgery (edge contraction or face splitting)."
        ),
        "prose_vs_code": (
            "Prose characterizes this as balance-preserving cochain edits and cycle space invariance. "
            "Lean code establishes that adding a gradient cochain preserves zero-sum cycle values on a fixed 4-vertex tetrahedron."
        ),
        "boundaries_assumptions": (
            "Boundary conditions: Trivial cycle (length 0); zero edit; orthogonal cycles. "
            "Unstated assumption: edge orientations are anti-symmetric under reversal."
        ),
        "missing_unit": (
            "Unit: (1) Lean theorem showing that non-gradient edits alter cycle sums; "
            "(2) Python unit test testing cycle conservation under random integer gradient perturbations."
        ),
        "missing_integration": (
            "Integration: Seam test between DER-71 balance preservation and DER-47 cochain transport."
        ),
        "missing_e2e": (
            "End-to-End: Network circulation test verifying that balanced cochains remain divergence-free under local updates."
        ),
        "missing_mutation": (
            "Mutation: Add a non-zero constant to a single edge in a closed cycle; verify cycle balance assertions detect the deficit."
        ),
    },
    "DER-72": {
        "soundness": (
            "Verified across 18 Lean theorems in WdpBatch10.lean. "
            "Synthesizes L1-to-L2 complex field embeddings, rational norm multiplicativity (gratNormSq), and multi-step transport composition. "
            "Vulnerability: Complex numbers are constructed as rational pairs Q x Q (gratMul), avoiding real analysis; "
            "topological completeness and convergence are absent."
        ),
        "prose_vs_code": (
            "Prose presents Batch 10 as canonical transport synthesis. "
            "Lean formalization establishes algebraic identities for rational complex arithmetic and quotient coherence lemmas."
        ),
        "boundaries_assumptions": (
            "Boundary conditions: Zero norm vector; identity transport; 1-step vs n-step chains. "
            "Unstated assumption: field characteristic is zero (Q arithmetic)."
        ),
        "missing_unit": (
            "Unit: (1) Lean theorem showing non-degeneracy of the rational complex norm; "
            "(2) Python unit test testing multi-step transport compositions against random rational coordinates."
        ),
        "missing_integration": (
            "Integration: Seam test connecting DER-72 transport composition to DER-73 window synthesis."
        ),
        "missing_e2e": (
            "End-to-End: Transport test asserting quotient coherence holds after 50 successive composition steps."
        ),
        "missing_mutation": (
            "Mutation: Mutate gratNormSq (x, y) = x^2 + y^2 to x^2 - y^2 (hyperbolic norm); verify norm multiplicativity checks fail."
        ),
    },
    "DER-73": {
        "soundness": (
            "Verified across 12 Lean theorems in WdpBatch11.lean. "
            "Synthesizes Genesis succession element counts, admitting count inequalities (admittingCount <= everyCount), and windowed obstruction bounds. "
            "Vulnerability: Windowed obstruction bounds are derived on 3-window overlap configurations; "
            "it does not establish obstruction scaling on arbitrarily large window covers."
        ),
        "prose_vs_code": (
            "Prose describes Batch 11 as synthesizing windowed obstruction bounds and local-global gluing certificates. "
            "Lean code establishes arithmetic inequalities on event count histories and finite window overlaps."
        ),
        "boundaries_assumptions": (
            "Boundary conditions: Zero change events; single window (zero obstruction); 3-window maximal frustration. "
            "Unstated assumption: window partitions have finite overlap intersections."
        ),
        "missing_unit": (
            "Unit: (1) Lean theorem showing strict positivity of obstruction on frustrated 3-window systems; "
            "(2) Python unit test testing succession counts against simulated execution traces."
        ),
        "missing_integration": (
            "Integration: Seam test between DER-73 window bounds and DER-74 higher cohomology synthesis."
        ),
        "missing_e2e": (
            "End-to-End: Local-global gluing simulation verifying that certified windows assemble into a consistent global state."
        ),
        "missing_mutation": (
            "Mutation: Flip inequality admittingCount <= everyCount to >=; verify that theorem validation rejects the mutation."
        ),
    },
    "DER-74": {
        "soundness": (
            "Verified across 18 Lean theorems in WdpBatch12.lean. "
            "Synthesizes Genesis engine class 144 capacities, rule observation counts, simplicial Bianchi identities (d^2 = 0), and curvature-holonomy coupling. "
            "Vulnerability: Operates on combinatorial 2-complexes and tetrahedral boundary operators; "
            "continuous differential forms, Riemann curvature tensors, and smooth manifolds are not modeled."
        ),
        "prose_vs_code": (
            "Prose asserts higher cohomology and curvature synthesis. "
            "Lean code establishes combinatorial identities over finite integer vectors and table lookups for 144 engine configurations."
        ),
        "boundaries_assumptions": (
            "Boundary conditions: Trivial coboundary; zero curvature; flat tetrahedral complex. "
            "Unstated assumption: simplicial orientations satisfy standard algebraic topology boundary conventions."
        ),
        "missing_unit": (
            "Unit: (1) Lean theorem showing that non-zero curvature prevents exact coboundary trivialization; "
            "(2) Python unit test testing the d^2 = 0 nilpotency condition on arbitrary simplicial meshes."
        ),
        "missing_integration": (
            "Integration: Seam test between DER-74 curvature coupling and DER-75 terminal capstone synthesis."
        ),
        "missing_e2e": (
            "End-to-End: Curvature conservation test asserting that total simplicial Bianchi sums vanish over closed 3-surfaces."
        ),
        "missing_mutation": (
            "Mutation: Invert sign of one face in the tetrahedral boundary operator; verify that d^2 != 0 triggers test failure."
        ),
    },
    "DER-75": {
        "soundness": (
            "Verified across 13 Lean theorems in WdpBatch13.lean. "
            "Formalizes institutional boundary authorization firewalls (RespectsInstitutionalBoundary), guarded software projections, and end-to-end replay closure for the Witnessed Difference Programme. "
            "Vulnerability: Operates as an authorization gate between software-only packets and institutional packets based on discrete tag bits; "
            "it does not model side-channel leaks, cryptographic vulnerabilities, or adversarial memory tampering."
        ),
        "prose_vs_code": (
            "Prose proclaims terminal capstone synthesis and end-to-end replay closure. "
            "Lean code establishes tag-filtering lemmas and predicate preservation across an abstract projection map."
        ),
        "boundaries_assumptions": (
            "Boundary conditions: All-software packet stream; all-institutional stream; empty packet. "
            "Unstated assumption: packet tags cannot be forged or mutated in transit between execution units."
        ),
        "missing_unit": (
            "Unit: (1) Lean theorem showing that untagged institutional packets are rejected by the firewall; "
            "(2) Python unit test testing boundary enforcement against malformed packet streams."
        ),
        "missing_integration": (
            "Integration: Seam test between DER-74 higher cohomology outputs and DER-75 capstone closure."
        ),
        "missing_e2e": (
            "End-to-End: Full-chain replay test from initial mark through all 75 derivation nodes to DER-75 terminal verification."
        ),
        "missing_mutation": (
            "Mutation: Disable packet tag inspection in firewall filter; verify security boundary tests fail closed."
        ),
    },
    "DER-76": {
        "soundness": (
            "Verified across 6 Lean theorems in CountingCost.lean under propext and Quot.sound. "
            "Establishes that non-negative integer valuation with empty-window zero, disjoint append additivity, and singleton unit assignment reduces to an l1 counting cost over a declared list window. "
            "Vulnerability: Disjoint additivity is assumed on finite list concatenation (xs ++ ys) without overlap correction; "
            "it does not model subadditive set covers or overlapping observation windows."
        ),
        "prose_vs_code": (
            "Prose describes bare counting with disjoint additivity forcing an l1 cost on a declared window. "
            "Lean code inducts on List alpha with a hypothesized additive functional C."
        ),
        "boundaries_assumptions": (
            "Boundary conditions: Empty list window; singleton window; negative integer weights prior to iabs. "
            "Unstated assumption: list multiplicity equals disjoint event repetition without deduplication."
        ),
        "missing_unit": (
            "Unit: (1) Lean theorem showing failure of list append additivity when deduplication is applied; "
            "(2) Python unit test evaluating weighted counting cost across negative and zero weight assignments."
        ),
        "missing_integration": (
            "Integration: Seam test connecting DER-76 declared-window counting cost to DER-77 two-setting defect tables."
        ),
        "missing_e2e": (
            "End-to-End: Window concatenation replay verifying weighted l1 cost conservation across multi-segment traces."
        ),
        "missing_mutation": (
            "Mutation: Replace iabs(w x) with raw signed w x in weightedCost; verify non-negativity checks fail closed."
        ),
    },
    "DER-77": {
        "soundness": (
            "Verified across 6 Lean theorems in CountingFailure.lean under propext and Quot.sound. "
            "Constructs an explicit four-setting integer table over denominator 4 reaching algebraic readout ceiling 16/4 = 4 alongside the +4 two-sector counting defect. "
            "Vulnerability: The four-setting table has no single joint 4-outcome distribution reproducing all four pairwise tables simultaneously; "
            "contextuality is exhibited at the level of separate context tables."
        ),
        "prose_vs_code": (
            "Prose characterizes Slice S2 as showing that two-setting counting readout reaches algebraic ceiling 4 with a +4 defect. "
            "Lean formalization evaluates fixed 4-tuples of integers and a two-variable linear combination."
        ),
        "boundaries_assumptions": (
            "Boundary conditions: Denominator 4 clearing; boundary entries 0 and 2; unit inputs a = 1, b = 1. "
            "Unstated assumption: each context table is normalized independently without global joint compatibility."
        ),
        "missing_unit": (
            "Unit: (1) Lean theorem showing that no non-negative 16-entry joint table projects to all four context tables; "
            "(2) Python unit test sweeping all binary sign tables to confirm 4 is the maximum normalized score."
        ),
        "missing_integration": (
            "Integration: Seam test linking DER-77 ceiling-4 table to DER-79 quadratic witness capacity violation."
        ),
        "missing_e2e": (
            "End-to-End: Four-context readout evaluation comparing bare counting ceiling 4 against capacity-bounded tables."
        ),
        "missing_mutation": (
            "Mutation: Perturb table entry tbl 3 3 from 2 to 0; verify marginal consistency and ceiling-4 checks fail closed."
        ),
    },
    "DER-78": {
        "soundness": (
            "Verified across 2 Lean theorems in CountingFailure.lean under propext and Quot.sound. "
            "Shows that under two-sector counting cost |x0| + |x1|, presentation [1,0] is independent of probe [1,-1] across rational scalings, whereas [1,-1] fails reverse independence at t = -1. "
            "Vulnerability: Evaluated strictly on the 2D integer lattice Z^2; "
            "higher-dimensional sector geometries and non-axis presentations are not parameterized."
        ),
        "prose_vs_code": (
            "Prose frames Slice S3 as asymmetry of probe independence under bare counting cost. "
            "Lean code verifies a general integer inequality for p, q and a concrete counterexample at t = -1."
        ),
        "boundaries_assumptions": (
            "Boundary conditions: Positive denominator q > 0; probe shift t = -1; axis vector [1,0] vs diagonal [1,-1]. "
            "Unstated assumption: probe perturbation acts by additive linear translation along the probe vector."
        ),
        "missing_unit": (
            "Unit: (1) Lean theorem characterizing all integer vectors u, v in Z^2 where l1 directional independence holds; "
            "(2) Python unit test scanning rational grid scalings p/q to verify minimum l1 norm attainment."
        ),
        "missing_integration": (
            "Integration: Seam test connecting DER-78 one-way independence failure to OWE-14 reciprocity admission."
        ),
        "missing_e2e": (
            "End-to-End: Bidirectional probe perturbation audit contrasting l1 asymmetry with l2 reciprocity."
        ),
        "missing_mutation": (
            "Mutation: Swap presentation [1,0] and probe [1,-1] in independent_of_probe; verify the symmetry check fails closed."
        ),
    },
    "DER-79": {
        "soundness": (
            "Verified across 6 Lean theorems in CountingFailure.lean under propext and Quot.sound. "
            "Shows that the ceiling-4 table violates quadratic witness capacity (8 > 4) while the all-agree table respects it (4 <= 4), and derives s^2 <= 8 from (a+b)^2 <= 2*(a^2+b^2). "
            "Vulnerability: The integer bound s^2 <= 8 models a simplified two-sector scalar proxy (a+b)^2 rather than the full 4-correlator tensor operator norm."
        ),
        "prose_vs_code": (
            "Prose presents Slice S4 as witness capacity violation by the ceiling-4 table and the integer capacity bound s^2 <= 8. "
            "Lean code checks arithmetic inequalities on fixed table sums and two-variable integer squares."
        ),
        "boundaries_assumptions": (
            "Boundary conditions: Saturation at a = b = 1 giving s^2 = 8; opposite signs a = -b giving s = 0. "
            "Unstated assumption: witness capacity bound is expressed in cleared-denominator integer squares."
        ),
        "missing_unit": (
            "Unit: (1) Lean theorem characterizing equality saturation a = b in sum_sq_le_two_mul; "
            "(2) Python unit test checking capacity bounds across exhaustive integer box grids."
        ),
        "missing_integration": (
            "Integration: Seam test linking DER-79 quadratic capacity bound to OWE-15 and DER-82 polar Cauchy-Schwarz."
        ),
        "missing_e2e": (
            "End-to-End: Capacity filter simulation rejecting super-capacity tables while admitting capacity-respecting tables."
        ),
        "missing_mutation": (
            "Mutation: Relax capacity threshold from 8 to 16 in readout_sq_le_eight; verify bound tightness checks fail closed."
        ),
    },
    "DER-80": {
        "soundness": (
            "Verified across 10 Lean theorems in ReadoutPlurality.lean under propext and Quot.sound. "
            "Demonstrates that quartic power sums fail two-sector conservation on [3,4,0], while over Z[sqrt(2)] both standard and Galois-conjugate quadratic readouts normalize and conserve totals yet diverge with reversed sector ordering. "
            "Vulnerability: Operates over the quadratic integer ring Z[sqrt(2)] with cleared denominator 17; "
            "general real field extensions and higher cyclotomic rings are not formalized."
        ),
        "prose_vs_code": (
            "Prose describes Slice S5 as establishing readout plurality under Galois conjugation and non-uniqueness without a fixed real embedding. "
            "Lean code defines QS2 pairs (a, b) and checks cleared-denominator polynomial identities."
        ),
        "boundaries_assumptions": (
            "Boundary conditions: Pythagorean vector [3,4,0]; state 17*c = (-(3+8*sqrt(2)), 12-2*sqrt(2)); d = 2. "
            "Unstated assumption: sector weights are evaluated via explicit algebraic norm formulas over Z[sqrt(2)]."
        ),
        "missing_unit": (
            "Unit: (1) Lean theorem showing that Galois conjugation is a ring automorphism of QS2; "
            "(2) Python unit test verifying order reversal between standard and conjugate readouts across families of QS2 states."
        ),
        "missing_integration": (
            "Integration: Seam test connecting DER-80 QS2 Galois plurality to OWE-16 and DER-82 integer homogeneity."
        ),
        "missing_e2e": (
            "End-to-End: Dual-embedding readout simulation tracking standard vs Galois-conjugate weights under Hadamard steps."
        ),
        "missing_mutation": (
            "Mutation: Flip the sign of the cross term 2*a*b in qs2_sq; verify two-sector conservation checks fail closed."
        ),
    },
    "DER-81": {
        "soundness": (
            "Verified across 3 Lean theorems in BookkeepingObstruction.lean under propext and Quot.sound. "
            "Shows that the 2D non-negative cone is self-dual, splits into single-sector axes with zero cross-pairing, and admits only 8 cost-preserving integer linear maps. "
            "Vulnerability: Cost preservation is restricted to integer 2x2 matrices over Z; "
            "rational or real orthogonal transformations outside Z^(2x2) are excluded by the carrier."
        ),
        "prose_vs_code": (
            "Prose presents Slice S6 as showing self-dual cone reducibility and the order-8 counting symmetry obstruction. "
            "Lean code checks non-negative coordinate splitting and classifies integer solutions to |a|+|c|=1 and |b|+|d|=1."
        ),
        "boundaries_assumptions": (
            "Boundary conditions: Zero vector; basis vectors (1,0) and (0,1); 8 signed permutation matrices. "
            "Unstated assumption: linear maps act on Z^2 with integer matrix entries."
        ),
        "missing_unit": (
            "Unit: (1) Lean theorem enumerating all 8 signed permutation matrices and verifying group closure; "
            "(2) Python unit test exhaustively scanning [-5,5]^4 integer 2x2 matrices for l1 cost preservation."
        ),
        "missing_integration": (
            "Integration: Seam test connecting DER-81 reducible bookkeeping obstruction to DER-82 cross-sector polar pairing."
        ),
        "missing_e2e": (
            "End-to-End: Automorphism group audit contrasting the 8-element l1 integer group with two-sector Hadamard mixing."
        ),
        "missing_mutation": (
            "Mutation: Admit a shearing matrix [[1,1],[0,1]] as cost-preserving; verify signed-permutation checks fail closed."
        ),
    },
    "DER-82": {
        "soundness": (
            "Verified across 9 Lean theorems in TwoMoves.lean under propext and Quot.sound. "
            "Conditional on reciprocity (OWE-14), capacity conservation (OWE-15), and sqrt(2) scalar action (OWE-16), derives polar bi-additivity, integer homogeneity, discrete Cauchy-Schwarz polar(u,v)^2 <= 16*N(u)*N(v), reciprocity, and integer readout uniqueness. "
            "Vulnerability: Homogeneity is established over integers Z (polar_int_homogeneous); "
            "extension to quadratic-surd scalars in Z[sqrt(2)] requires the external admission OWE-16."
        ),
        "prose_vs_code": (
            "Prose describes Slices S7-S8 as conditional recovery of the polar pairing and uniqueness under the Two Moves. "
            "Lean code axiomatizes N : V -> Int via hypothesis predicates CapacityConservation and Reciprocity."
        ),
        "boundaries_assumptions": (
            "Boundary conditions: Zero vector N(0)=0; negative integer scalars; collinear vectors saturating Cauchy-Schwarz. "
            "Unstated assumption: carrier V is an AddCommGroup with integer scalar action."
        ),
        "missing_unit": (
            "Unit: (1) Lean theorem instantiating TwoMoves hypotheses on the concrete 2D integer quadratic form N(x,y) = x^2 + y^2; "
            "(2) Python unit test checking polar bi-additivity and Cauchy-Schwarz across random integer vectors."
        ),
        "missing_integration": (
            "Integration: Seam test verifying that OWE-14, OWE-15, and OWE-16 admissions bind into DER-82 and block unconditional promotion of IMG-03."
        ),
        "missing_e2e": (
            "End-to-End: Full S1-to-S8 pipeline run from bare counting cost through failure modes to conditional polar recovery."
        ),
        "missing_mutation": (
            "Mutation: Alter the Cauchy-Schwarz factor 16 to 8 in law_implies_capacity_bound; verify counterexample vectors trigger failure."
        ),
    },
    "OWE-14": {
        "soundness": (
            "Open bridge obligation (0 Lean theorems; mechanized in scripts/check_one_way_of_seeing.py). "
            "Prices presentation-observation reciprocity (Move 1), which fails under bare two-sector counting cost (DER-78). "
            "Vulnerability: Reciprocity is introduced as an explicit structural admission rather than derived from bare counting."
        ),
        "prose_vs_code": (
            "Prose identifies OWE-14 as the first recovery move pricing mutual probe independence symmetry. "
            "Code tracks OWE-14 as an open admission edge feeding DER-82."
        ),
        "boundaries_assumptions": (
            "Boundary conditions: Symmetric zero-perturbation baseline; sign-flipped probe scalings. "
            "Unstated assumption: presentation and observation inhabit a common dualizable carrier."
        ),
        "missing_unit": (
            "Unit: (1) Lean theorem formalizing a concrete counterexample where CapacityConservation fails without Reciprocity; "
            "(2) Python unit test checking reciprocity violation witnesses on asymmetric norms."
        ),
        "missing_integration": (
            "Integration: Seam test verifying that DER-78 asymmetry motivates OWE-14 and feeds DER-82."
        ),
        "missing_e2e": (
            "End-to-End: Admission ledger audit confirming DER-82 remains conditionally perfected while OWE-14 is open."
        ),
        "missing_mutation": (
            "Mutation: Reclassify OWE-14 as DERIVED without Lean theorems; verify DAG validation and tripartite audit fail closed."
        ),
    },
    "OWE-15": {
        "soundness": (
            "Open bridge obligation (0 Lean theorems; mechanized in scripts/check_one_way_of_seeing.py). "
            "Prices witness capacity conservation under two-sector re-presentation (Move 2), addressing the +4 counting defect (DER-77) and ceiling-4 violation (DER-79). "
            "Vulnerability: Capacity conservation N(u+v) + N(u-v) = 2*(N(u) + N(v)) is admitted as Move 2 rather than derived from l1 counting."
        ),
        "prose_vs_code": (
            "Prose identifies OWE-15 as the parallelogram capacity conservation law required to bound multi-probe readouts. "
            "Code binds OWE-15 as an open admission required by DER-82."
        ),
        "boundaries_assumptions": (
            "Boundary conditions: Orthogonal sectors; collinear sectors; upper-capacity inequality reduction. "
            "Unstated assumption: two-sector sum and difference operations are defined on the carrier."
        ),
        "missing_unit": (
            "Unit: (1) Lean theorem showing that l1 counting cost violates UpperCapacity on (1,1) and (1,-1); "
            "(2) Python unit test evaluating capacity defect across p-norm candidates."
        ),
        "missing_integration": (
            "Integration: Seam test linking DER-77 and DER-79 capacity defects to OWE-15 and DER-82."
        ),
        "missing_e2e": (
            "End-to-End: Capacity conservation replay verifying upper-to-exact law equivalence across test carriers."
        ),
        "missing_mutation": (
            "Mutation: Drop OWE-15 from DER-82 unpriced admissions; verify validate_derivation_dag.py fails closed."
        ),
    },
    "OWE-16": {
        "soundness": (
            "Open bridge obligation (0 Lean theorems; mechanized in scripts/check_one_way_of_seeing.py). "
            "Prices the fixed real-embedded sqrt(2) scalar action needed to cross the Z[sqrt(2)] Galois conjugation boundary (DER-80). "
            "Vulnerability: Integer polarization uniqueness (DER-82) establishes Z-homogeneity, leaving the choice between +sqrt(2) and -sqrt(2) embeddings as an explicit admission."
        ),
        "prose_vs_code": (
            "Prose identifies OWE-16 as the scalar embedding admission separating integer polar uniqueness (DER-82) from complex Hilbert readout (IMG-03). "
            "Code records OWE-16 in admissions_catalog and wires it to DER-82."
        ),
        "boundaries_assumptions": (
            "Boundary conditions: Rational vs quadratic-surd coordinates; Galois involution sigma(sqrt(2)) = -sqrt(2). "
            "Unstated assumption: an ordered field embedding selecting the positive root of x^2 = 2 is fixed externally."
        ),
        "missing_unit": (
            "Unit: (1) Lean theorem showing that polar_int_homogeneous commutes with both Galois embeddings on Z[sqrt(2)]; "
            "(2) Python unit test comparing positive and negative sqrt(2) embedding readouts on normalized states."
        ),
        "missing_integration": (
            "Integration: Seam test connecting DER-80 readout plurality and OWE-16 to DER-82 and IMG-03."
        ),
        "missing_e2e": (
            "End-to-End: Embedding selection audit verifying that IMG-03 remains IMAGINED until OWE-14, OWE-15, and OWE-16 are discharged."
        ),
        "missing_mutation": (
            "Mutation: Promote IMG-03 to DERIVED while OWE-16 remains OWED; verify DAG bucket and audit checks fail closed."
        ),
    },
}

ADV2_WDP_NODES = {
    "DER-57": {
        "id": "DER-57",
        "code": "WDP-GUARDED-SCHEDULE-TOPOLOGY-AND-ONE-BIT-RETENTION",
        "layer": "6_WDP_CANONICAL_REPLAY_AND_BRIDGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Exact 5-Gate Guarded Schedule Topology, Validated One-Bit Retention Automaton, and Positive-Cost Commutation Limits",
        "current_coverage": {
            "lean_theorems_count": 29,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "scripts/check_admission_replay.py"
            ],
            "standalone_python_mechanization": False,
            "meta_validation_only": True,
            "incoming_edge_count": 4,
            "outgoing_edge_count": 3
        },
        "missing_unit_tests": [
            "Dedicated standalone Python unit tests mechanizing the 2-state retention automaton and 5-gate guard topology.",
            "Boundary unit tests evaluating schedule prefix safety when initial capacity supply is zero.",
            "Invariance unit tests checking task permutation equivalence against Lean theorem startsFirst_perm."
        ],
        "missing_integration_tests": [
            "Upstream integration tests verifying event streams from DER-33 and DER-42 conform to guard capacity preconditions.",
            "Downstream integration tests confirming that OWE-12 receives verified positive-cost commutation boundaries.",
            "Admission integration tests verifying that S0, S4, and S5 admissions are enforced across schedule execution."
        ],
        "missing_end_to_end_tests": [
            "Full schedule execution end-to-end tests evaluating 5-gate transitions across repeated update cycles.",
            "Capacity exhaustion end-to-end tests confirming that start events are refused when supply reaches zero.",
            "Cross-facet correspondence tests verifying Lean theorem bounds match Python execution counters."
        ],
        "missing_mutation_tests": [
            "Capacity decrement mutation tests replacing supply - 1 with supply + 1 in task start handler.",
            "Guard comparison mutation tests changing starts <= supply to starts < supply.",
            "Event reordering mutation tests checking that unsorted task traces trigger prefix-safety violations."
        ]
    },
    "DER-58": {
        "id": "DER-58",
        "code": "WDP-FOUNDATIONAL-BRIDGES-AND-SUBSTRATE-CERTIFICATES",
        "layer": "6_WDP_CANONICAL_REPLAY_AND_BRIDGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Formal Substrate Admission Certificates, Strict Refinement Height Bounds, and Endogenous Orbit-Weight Forcing",
        "current_coverage": {
            "lean_theorems_count": 18,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "scripts/check_admission_replay.py"
            ],
            "standalone_python_mechanization": False,
            "meta_validation_only": True,
            "incoming_edge_count": 5,
            "outgoing_edge_count": 5
        },
        "missing_unit_tests": [
            "Dedicated standalone Python unit tests computing substrate tree heights and orbit weight sums.",
            "Boundary unit tests evaluating mark separation on minimal syntax trees of depth zero and one.",
            "Property unit tests verifying orbit weight positivity across group actions on finite carriers."
        ],
        "missing_integration_tests": [
            "Upstream integration tests checking that inputs from DER-27 and DER-56 satisfy certificate preconditions.",
            "Downstream integration tests confirming that OWE-05, OWE-06, OWE-09, and OWE-10 receive valid substrate certificates.",
            "Refinement integration tests verifying that height bounds enforce termination in DER-67 dyadic towers."
        ],
        "missing_end_to_end_tests": [
            "End-to-end certificate issuance tests tracing substrate generation from markA/markB to bridge targets.",
            "Multi-step orbit evolution end-to-end tests checking mass conservation across successive rewrites.",
            "Cross-facet correspondence tests matching Lean height bounds with Python syntax tree traversals."
        ],
        "missing_mutation_tests": [
            "Mark equality mutation tests injecting markA == markB into the certificate evaluator.",
            "Height bound mutation tests relaxing strict tree height inequalities from <= to <.",
            "Orbit weight mutation tests altering positive weight coefficients to negative values."
        ]
    },
    "DER-59": {
        "id": "DER-59",
        "code": "WDP-OBSERVER-ADAPTER-COMPLETENESS-AND-READOUT-FACTORIZATION",
        "layer": "6_WDP_CANONICAL_REPLAY_AND_BRIDGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Constructive Observer Adapter Completeness, Section-Backed Readout Factorization, and Kernel Inclusion",
        "current_coverage": {
            "lean_theorems_count": 27,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "scripts/check_admission_replay.py"
            ],
            "standalone_python_mechanization": False,
            "meta_validation_only": True,
            "incoming_edge_count": 4,
            "outgoing_edge_count": 2
        },
        "missing_unit_tests": [
            "Dedicated standalone Python unit tests computing observer fiber decompositions and section inversions.",
            "Boundary unit tests verifying adapter behavior on singleton and empty observation fibers.",
            "Property unit tests asserting that tuple sections preserve componentwise section properties."
        ],
        "missing_integration_tests": [
            "Upstream integration tests verifying that adapters from DER-39 and DER-43 compose associatively.",
            "Downstream integration tests ensuring that sectioned observer maps partition constraint scopes in DER-66.",
            "Context integration tests checking that indexed context families satisfy sectioned sort map requirements."
        ],
        "missing_end_to_end_tests": [
            "End-to-end readout factorization tests confirming unique descent of fiber-constant predicates.",
            "Multi-stage observer cascade tests verifying zero information loss across sectioned adapters.",
            "Cross-facet correspondence tests matching Lean unique_factorization_iff with Python lookup tables."
        ],
        "missing_mutation_tests": [
            "Section map mutation tests altering section outputs to return elements outside the fiber.",
            "Fiber constancy mutation tests perturbing predicate values on a single fiber element.",
            "Kernel inclusion mutation tests dropping transitivity in kernel equivalence checking."
        ]
    },
    "DER-60": {
        "id": "DER-60",
        "code": "WDP-ADDITIVE-TENSOR-COMPLETION-AND-GROTHENDIECK-FACTORIZATION",
        "layer": "6_WDP_CANONICAL_REPLAY_AND_BRIDGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Cancellative Commutative Monoid Grothendieck Group Completion and Independent-Subsystem Tensor Costs",
        "current_coverage": {
            "lean_theorems_count": 54,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "scripts/check_admission_replay.py"
            ],
            "standalone_python_mechanization": False,
            "meta_validation_only": True,
            "incoming_edge_count": 4,
            "outgoing_edge_count": 2
        },
        "missing_unit_tests": [
            "Dedicated standalone Python unit tests implementing free abelian group terms and Grothendieck cancellation.",
            "Boundary unit tests checking monoid completion on empty list units and single generators.",
            "Algebraic property unit tests evaluating tensor cost additivity on multi-generator combinations."
        ],
        "missing_integration_tests": [
            "Upstream integration tests confirming cost metrics from DER-34 and DER-51 embed into the Grothendieck carrier.",
            "Downstream integration tests verifying that signed Grothendieck groups provide valid bases for DER-61 dagger pairing.",
            "Admission integration tests asserting additive cost target S5 conservation across tensor products."
        ],
        "missing_end_to_end_tests": [
            "End-to-end tensor factorization tests checking subsystem cost additivity across multi-agent processes.",
            "Grothendieck group reduction tests verifying canonical representation uniqueness under formal difference cancellation.",
            "Cross-facet correspondence tests matching Lean CommMonoid.interchange with Python tensor contractions."
        ],
        "missing_mutation_tests": [
            "Grothendieck addition mutation tests replacing (a+c, b+d) with (a+d, b+c).",
            "Permutation quotient mutation tests removing the interchange law from formal list equivalence.",
            "Cancellativity mutation tests introducing non-cancellative absorbing elements into generator lists."
        ]
    },
    "DER-61": {
        "id": "DER-61",
        "code": "WDP-DAGGER-OBSERVER-PAIRING-AND-ADJOINT-INVOLUTION",
        "layer": "6_WDP_CANONICAL_REPLAY_AND_BRIDGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Dagger Relational Observer Pairing, Contra-Involutive Composition, and Conjugate Bilinear Symmetry",
        "current_coverage": {
            "lean_theorems_count": 16,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "scripts/check_admission_replay.py"
            ],
            "standalone_python_mechanization": False,
            "meta_validation_only": True,
            "incoming_edge_count": 5,
            "outgoing_edge_count": 4
        },
        "missing_unit_tests": [
            "Dedicated standalone Python unit tests computing bilinear pairing Gram matrices and verifying positive-semidefiniteness.",
            "Boundary unit tests checking dagger involution on self-adjoint and skew-adjoint basis generators.",
            "Property unit tests verifying contra-involutive composition laws (A . B)^dagger = B^dagger . A^dagger."
        ],
        "missing_integration_tests": [
            "Upstream integration tests checking that Grothendieck group outputs from DER-60 feed valid inputs to DER-61.",
            "Downstream integration tests verifying that dagger pairing Gram matrices parameterize DER-62 quantum readouts.",
            "Relational observer integration tests linking DER-43 observer projections with DER-61 bilinear forms."
        ],
        "missing_end_to_end_tests": [
            "End-to-end adjoint consistency tests verifying that measurement expectation values remain positive across operations.",
            "Observer reciprocity end-to-end tests checking bilinear pairing symmetry under observer exchange.",
            "Cross-facet correspondence tests matching Lean signedDagger_unit with Python matrix conjugates."
        ],
        "missing_mutation_tests": [
            "Dagger composition mutation tests omitting the order reversal in adjoint composition.",
            "Gram matrix symmetry mutation tests swapping off-diagonal elements with unequal values.",
            "Positive-semidefiniteness mutation tests injecting negative eigenvalues into the observer metric."
        ]
    },
    "DER-62": {
        "id": "DER-62",
        "code": "WDP-GAUSSIAN-INT-QUANTUM-READOUT-AND-FINITE-MODEL-DISCHARGES",
        "layer": "6_WDP_CANONICAL_REPLAY_AND_BRIDGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Gaussian Integer Parseval Identity, 2-Adic Unnormalized Hadamard Obstruction, 3-Basis Qubit MUBs, Bell Schmidt Determinant, Discrete Noether Conservation, and Landauer Erasure",
        "current_coverage": {
            "lean_theorems_count": 24,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "scripts/check_admission_replay.py"
            ],
            "standalone_python_mechanization": False,
            "meta_validation_only": True,
            "incoming_edge_count": 7,
            "outgoing_edge_count": 8
        },
        "missing_unit_tests": [
            "Dedicated standalone Python unit tests implementing Gaussian integer arithmetic, 2-point Parseval identity, and MUB checks.",
            "Boundary unit tests evaluating 2-adic valuation obstruction preventing normalized Hadamard in Z[i].",
            "Discrete Bell determinant unit tests computing Schmidt decomposition on 2-qubit Gaussian integer states."
        ],
        "missing_integration_tests": [
            "Upstream integration tests confirming that curvature from DER-53 and pairing from DER-61 construct valid Z[i] states.",
            "Downstream integration tests verifying that Gaussian state vectors provide valid inputs for DER-63 tensor balancing and DER-75 capstone.",
            "Conservation integration tests linking discrete Noether charges with step transitions from DER-25."
        ],
        "missing_end_to_end_tests": [
            "End-to-end quantum readout simulation tracing from initial mark to Bell state correlation checks.",
            "Landauer erasure dissipation end-to-end tests tracking integer cost accumulation during state reset.",
            "Cross-facet correspondence tests matching Lean gaussian_ext and parseval identities with Python numerical runs."
        ],
        "missing_mutation_tests": [
            "Gaussian multiplication mutation tests altering i^2 = -1 to i^2 = +1.",
            "Parseval identity mutation tests altering the cleared-denominator factor 2 to 1.",
            "Hadamard obstruction mutation tests forcing odd determinant on unnormalized Hadamard matrices."
        ]
    },
    "DER-63": {
        "id": "DER-63",
        "code": "WDP-COMPLEX-TENSOR-BALANCING-AND-PHASE-EQUIVALENCE",
        "layer": "6_WDP_CANONICAL_REPLAY_AND_BRIDGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Bilinear Tensor Balancing Quotient and Fourth-Root Phase Action Equivalence",
        "current_coverage": {
            "lean_theorems_count": 14,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "scripts/check_admission_replay.py"
            ],
            "standalone_python_mechanization": False,
            "meta_validation_only": True,
            "incoming_edge_count": 4,
            "outgoing_edge_count": 2
        },
        "missing_unit_tests": [
            "Dedicated standalone Python unit tests implementing 4-tuple balancing quotients and fourth-root phase actions.",
            "Boundary unit tests checking behavior on zero vectors and orthogonal basis pairs under integer division by 2.",
            "Property unit tests verifying that four successive phase shifts return the identity transformation."
        ],
        "missing_integration_tests": [
            "Upstream integration tests confirming that Gaussian states from DER-62 satisfy even coordinate parity for division by 2.",
            "Downstream integration tests verifying that balanced tensor outputs conform to IMG-03 and IMG-05 cosmos interfaces.",
            "Carrier integration tests checking multiplicity M1 consistency across bilinear quotient reductions."
        ],
        "missing_end_to_end_tests": [
            "End-to-end phase rotation tests tracking 4-phase cyclic equivalence across composite state vectors.",
            "Multi-particle tensor balancing tests verifying quotient stability under tensor product composition.",
            "Cross-facet correspondence tests matching Lean sectionMap_project with Python array balancing."
        ],
        "missing_mutation_tests": [
            "Phase cycle mutation tests altering the 4-cycle permutation (a,b,c,d) -> (-b,a,-d,c).",
            "Integer division mutation tests replacing integer floor division with round-to-nearest in balance projection.",
            "Norm conservation mutation tests altering the doubleQuad_norm identity scaling factor."
        ]
    },
    "DER-64": {
        "id": "DER-64",
        "code": "WDP-MARKED-GAUGE-TRANSPORT-AND-TREE-DEFECT-INVARIANCE",
        "layer": "6_WDP_CANONICAL_REPLAY_AND_BRIDGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Marked Gauge Transport over Rooted Spanning Trees and Fundamental Cycle Holonomy Invariance",
        "current_coverage": {
            "lean_theorems_count": 19,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "scripts/check_admission_replay.py"
            ],
            "standalone_python_mechanization": False,
            "meta_validation_only": True,
            "incoming_edge_count": 5,
            "outgoing_edge_count": 2
        },
        "missing_unit_tests": [
            "Dedicated standalone Python unit tests computing spanning tree gauge transport and fundamental cycle holonomies.",
            "Boundary unit tests evaluating transport on trees with a single edge and trees with maximal branching.",
            "Invariance unit tests checking that gauge shifts leave fundamental cycle holonomies invariant."
        ],
        "missing_integration_tests": [
            "Upstream integration tests confirming that cochain transports from DER-37 and DER-47 feed valid gauge connections.",
            "Downstream integration tests verifying that tree defect invariants satisfy preconditions for DER-75 terminal capstone.",
            "Admissions integration tests checking that gauge transport respects additive cost targets S5."
        ],
        "missing_end_to_end_tests": [
            "End-to-end gauge transport simulations on Source-25 graph instances verifying path independence on trees.",
            "Holonomy invariance end-to-end tests evaluating cycle sums under random node gauge renamings.",
            "Cross-facet correspondence tests matching Lean diagnostic_after_shift with Python graph holonomy calculations."
        ],
        "missing_mutation_tests": [
            "Gauge shift mutation tests omitting the node potential difference in link transport.",
            "Tree chord mutation tests applying tree-transport rules to non-tree chord edges.",
            "Holonomy accumulation mutation tests flipping sign on fundamental cycle boundary orientations."
        ]
    },
    "DER-65": {
        "id": "DER-65",
        "code": "WDP-MERON-THERMO-LIMIT-CONSTANTS-AND-WILSON-ACTION-BOUNDS",
        "layer": "6_WDP_CANONICAL_REPLAY_AND_BRIDGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Cleared-Denominator Meron Action Constants, Plaquette Frustration Thresholds, and Thermodynamic Scaling Bounds",
        "current_coverage": {
            "lean_theorems_count": 18,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "scripts/check_admission_replay.py"
            ],
            "standalone_python_mechanization": False,
            "meta_validation_only": True,
            "incoming_edge_count": 5,
            "outgoing_edge_count": 2
        },
        "missing_unit_tests": [
            "Dedicated standalone Python unit tests computing cleared-denominator Meron actions and plaquette frustration lower bounds.",
            "Boundary unit tests evaluating frustration thresholds on unfrustrated vs maximally frustrated plaquettes.",
            "Scaling property unit tests checking that thermodynamic action bounds grow monotonically with lattice area."
        ],
        "missing_integration_tests": [
            "Upstream integration tests confirming that Trotter polynomial data from DER-49 and curvature from DER-53 match action inputs.",
            "Downstream integration tests verifying that action bounds inform IMG-07 and IMG-08 cosmos extensions.",
            "Carrier integration tests checking multiplicity M1 scaling across thermodynamic limit calculations."
        ],
        "missing_end_to_end_tests": [
            "End-to-end lattice action simulations tracking total Wilson action across increasing lattice sizes.",
            "Frustration bound end-to-end tests confirming that no field configuration dips below the frustration threshold.",
            "Cross-facet correspondence tests matching Lean meron_action_cleared constants with Python lattice action evaluations."
        ],
        "missing_mutation_tests": [
            "Frustration threshold mutation tests setting the lower bound to zero.",
            "Cleared denominator mutation tests omitting the integer clearing factor in action comparisons.",
            "Action scaling mutation tests changing monotonic growth from <= to >= in lattice enlargement checks."
        ]
    },
    "DER-66": {
        "id": "DER-66",
        "code": "WDP-FINITE-CONSTRAINT-REPRESENTATION-AND-CANONICAL-COVER",
        "layer": "6_WDP_CANONICAL_REPLAY_AND_BRIDGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Constructive Sum-Indexed Constraint Representation and Canonical Evaluation Embedding",
        "current_coverage": {
            "lean_theorems_count": 26,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "scripts/check_admission_replay.py"
            ],
            "standalone_python_mechanization": False,
            "meta_validation_only": True,
            "incoming_edge_count": 4,
            "outgoing_edge_count": 0
        },
        "missing_unit_tests": [
            "Dedicated standalone Python unit tests implementing constraint table gluing, row filtering, and canonical embeddings.",
            "Boundary unit tests evaluating gluing theorems on empty constraint families and singleton scopes.",
            "Exhaustive search unit tests verifying that finite row enumeration covers all satisfiable local assignments."
        ],
        "missing_integration_tests": [
            "Upstream integration tests checking that constraint definitions from DER-41 and adapters from DER-59 glue consistently.",
            "Context integration tests ensuring indexed context family M2 supplies compatible constraint scopes.",
            "Terminal leaf integration tests asserting that DER-66 exports stable evaluation tables without open bridge requirements."
        ],
        "missing_end_to_end_tests": [
            "End-to-end constraint satisfaction tests verifying that local solutions assemble into a consistent global assignment.",
            "Evaluation embedding end-to-end tests confirming that row injections preserve satisfaction status.",
            "Cross-facet correspondence tests matching Lean gluing_theorem_effective with Python constraint solvers."
        ],
        "missing_mutation_tests": [
            "Gluing compatibility mutation tests dropping pairwise overlap checks between intersecting scopes.",
            "Row membership mutation tests altering row equality validation to ignore unbound variables.",
            "Embedding injectivity mutation tests collapsing distinct local assignments into a single canonical row."
        ]
    },
    "DER-67": {
        "id": "DER-67",
        "code": "WDP-DYADIC-PRESENTATION-AND-REFINEMENT-TOWER-PROJECTIVE-LIMITS",
        "layer": "6_WDP_CANONICAL_REPLAY_AND_BRIDGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Constructive Dyadic Refinement Towers, Binary Restriction Fibers, and Compatible Projective Cochains",
        "current_coverage": {
            "lean_theorems_count": 15,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "scripts/check_admission_replay.py"
            ],
            "standalone_python_mechanization": False,
            "meta_validation_only": True,
            "incoming_edge_count": 4,
            "outgoing_edge_count": 2
        },
        "missing_unit_tests": [
            "Dedicated standalone Python unit tests implementing dyadic tower addresses, inclusion maps, and residue pairings.",
            "Boundary unit tests checking inclusion maps at base level 0 and single-step refinement level 1.",
            "Property unit tests verifying that dyadic orders grow strictly as 2^n across refinement heights."
        ],
        "missing_integration_tests": [
            "Upstream integration tests confirming that substrate certificates from DER-58 bound refinement heights in DER-67.",
            "Downstream integration tests verifying that compatible projective cochains satisfy open bridge OWE-10 preconditions.",
            "Step dynamics integration tests ensuring step history dynamics M3 provide well-ordered refinement transitions."
        ],
        "missing_end_to_end_tests": [
            "End-to-end dyadic refinement tests tracing address resolution from level N back to base mark.",
            "Projective limit compatibility tests asserting that restriction maps commute across level jumps (n -> n+2).",
            "Cross-facet correspondence tests matching Lean pairing_inclusion with Python bit-shift arithmetic."
        ],
        "missing_mutation_tests": [
            "Dyadic order mutation tests replacing 2^n with 2*n in level capacity calculation.",
            "Inclusion map mutation tests altering bit-shift offsets in binary address embedding.",
            "Residue pairing mutation tests omitting the modulo 2^n reduction in character pairing."
        ]
    },
    "DER-68": {
        "id": "DER-68",
        "code": "WDP-SELF-REFERENCE-BRIDGES-AND-LINKED-REPORT-FACTORIZATION",
        "layer": "6_WDP_CANONICAL_REPLAY_AND_BRIDGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Constructive Self-Reference Bridges, Partial Section Factorization, and Deferred Linked-Report Horizon",
        "current_coverage": {
            "lean_theorems_count": 10,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "scripts/check_admission_replay.py"
            ],
            "standalone_python_mechanization": False,
            "meta_validation_only": True,
            "incoming_edge_count": 4,
            "outgoing_edge_count": 3
        },
        "missing_unit_tests": [
            "Dedicated standalone Python unit tests implementing linked-report factorizations and deferred evaluation horizons.",
            "Boundary unit tests evaluating behavior on empty reports and trivial identity links.",
            "Acyclicity unit tests asserting that deferred evaluation graphs contain zero dependency cycles."
        ],
        "missing_integration_tests": [
            "Upstream integration tests checking that initiality retracts from DER-16 embed into DER-68 self-reference structures.",
            "Downstream integration tests verifying that linked reports satisfy functional classification preconditions in DER-69.",
            "Bridge integration tests ensuring that self-reference bridges support discharge requirements for OWE-07."
        ],
        "missing_end_to_end_tests": [
            "End-to-end self-inspection tests confirming that reports remain consistent across cascading evaluation rounds.",
            "Deferred horizon stability tests asserting that deferred reports evaluate identically to direct reports on convergence.",
            "Cross-facet correspondence tests matching Lean linked_report_available with Python graph report caches."
        ],
        "missing_mutation_tests": [
            "Deferral guard mutation tests removing the horizon staging check to trigger immediate cyclic self-reference.",
            "Fiber constancy mutation tests returning divergent report values on presentation fibers.",
            "Link verification mutation tests accepting unvalidated links as verified links."
        ]
    },
    "DER-69": {
        "id": "DER-69",
        "code": "WDP-FUNCTIONAL-CLASSIFICATION-AND-BLIND-SPOT-LINKAGE",
        "layer": "6_WDP_CANONICAL_REPLAY_AND_BRIDGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Decidable Functional Observer Classification, Zero-Tolerance Faithfulness, and Blind-Spot Linkage",
        "current_coverage": {
            "lean_theorems_count": 11,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "scripts/check_admission_replay.py"
            ],
            "standalone_python_mechanization": False,
            "meta_validation_only": True,
            "incoming_edge_count": 4,
            "outgoing_edge_count": 1
        },
        "missing_unit_tests": [
            "Dedicated standalone Python unit tests classifying observers into linked, stable, and blind-spot states.",
            "Boundary unit tests evaluating observers with zero reports (complete blind spot) and bijective observers (zero blind spot).",
            "Property unit tests checking that composite linked observers preserve linked classification."
        ],
        "missing_integration_tests": [
            "Upstream integration tests confirming that behavioral quotients from DER-39 and links from DER-68 construct valid classifiers.",
            "Downstream integration tests verifying that observer classification results feed into cosmos extension IMG-10.",
            "Context integration tests ensuring context family M2 supports all required observation fiber partitions."
        ],
        "missing_end_to_end_tests": [
            "End-to-end observer classification tests evaluating synthetic observer suites under noise injection.",
            "Zero-tolerance faithfulness tests asserting that any readout discrepancy immediately reclassifies the observer as unlinked.",
            "Cross-facet correspondence tests matching Lean no_blind_spot_linked with Python classification audits."
        ],
        "missing_mutation_tests": [
            "Blind spot partition mutation tests classifying observers with missing fibers as faithful.",
            "Faithfulness threshold mutation tests relaxing zero-tolerance discrepancy check to tolerate single errors.",
            "Stability mutation tests removing the prerequisite of fiber constancy from observer linking."
        ]
    },
    "DER-70": {
        "id": "DER-70",
        "code": "WDP-ADMISSION-COUNT-AND-SUBSTRATE-BUDGET-ACCOUNTING",
        "layer": "6_WDP_CANONICAL_REPLAY_AND_BRIDGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Exact Admission Event Counting, Monotone Ledger Accumulation, and Budget Conservation Identities",
        "current_coverage": {
            "lean_theorems_count": 12,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "scripts/check_admission_replay.py"
            ],
            "standalone_python_mechanization": False,
            "meta_validation_only": True,
            "incoming_edge_count": 5,
            "outgoing_edge_count": 1
        },
        "missing_unit_tests": [
            "Dedicated standalone Python unit tests tracking admission counts, potential functions, and ledger mass.",
            "Boundary unit tests evaluating potential and mass calculations on empty states and single-step histories.",
            "Monotonicity unit tests verifying that mass never decreases across all 8 enabled transition types."
        ],
        "missing_integration_tests": [
            "Upstream integration tests checking that step transitions from DER-33 and floor constraints from DER-45 increment ledger correctly.",
            "Downstream integration tests verifying that budget bounds enforce conservation in cosmos extension IMG-06.",
            "Admission integration tests asserting that S0 and S5 budget limits are respected across run executions."
        ],
        "missing_end_to_end_tests": [
            "End-to-end accounting audits tracking cumulative admission expenditures across complete derivation replays.",
            "Budget exhaustion end-to-end tests confirming that executions halt cleanly when declared budget limits are met.",
            "Cross-facet correspondence tests matching Lean every_step_mass_monotone with Python ledger logs."
        ],
        "missing_mutation_tests": [
            "Ledger mass mutation tests decrementing mass on state transitions (mass - 1 instead of mass + 1).",
            "Potential upper bound mutation tests altering potential update bounds to permit unbounded growth.",
            "Transition enabling mutation tests allowing unadmitted events to execute without incrementing admission counters."
        ]
    },
    "DER-71": {
        "id": "DER-71",
        "code": "WDP-BALANCE-PRESERVING-EDITS-AND-CYCLE-SPACE-INVARIANCE",
        "layer": "6_WDP_CANONICAL_REPLAY_AND_BRIDGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Balance-Preserving Cochain Edits, Coboundary Perturbation Invariance, and Zero-Sum Cycle Conservation",
        "current_coverage": {
            "lean_theorems_count": 10,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "scripts/check_admission_replay.py"
            ],
            "standalone_python_mechanization": False,
            "meta_validation_only": True,
            "incoming_edge_count": 4,
            "outgoing_edge_count": 2
        },
        "missing_unit_tests": [
            "Dedicated standalone Python unit tests computing directed tetrahedral cycle spaces and testing gradient balance preservation.",
            "Boundary unit tests evaluating cochain edits on trivial zero-cycles and isolated tetrahedral faces.",
            "Invariance unit tests checking that coboundary perturbations leave fundamental cycle evaluations unchanged."
        ],
        "missing_integration_tests": [
            "Upstream integration tests confirming that cochain edits from DER-38 and transports from DER-47 preserve tetrahedral balance.",
            "Downstream integration tests verifying that balanced cochains feed valid invariants to IMG-06 and IMG-07 cosmos interfaces.",
            "Cost target integration tests asserting that balance-preserving edits maintain zero-cost targets S5."
        ],
        "missing_end_to_end_tests": [
            "End-to-end cochain evolution tests executing 500 successive balanced edits and asserting zero-sum cycle conservation.",
            "Coboundary invariance end-to-end tests checking that gradient edits produce zero circulation across closed cycles.",
            "Cross-facet correspondence tests matching Lean gradient_balanced with Python cochain algebra."
        ],
        "missing_mutation_tests": [
            "Cycle balance mutation tests injecting non-zero circulation into gradient cochain updates.",
            "Tetrahedral orientation mutation tests flipping edge sign in the boundary differential operator.",
            "Update scope mutation tests modifying edges inside a cycle while asserting update_outside_cycle holds."
        ]
    },
    "DER-72": {
        "id": "DER-72",
        "code": "WDP-BATCH-10-CANONICAL-TRANSPORT-SYNTHESIS",
        "layer": "6_WDP_CANONICAL_REPLAY_AND_BRIDGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "WDP Batch 10 Synthesis: Multi-Step Transport Composition and Quotient Coherence",
        "current_coverage": {
            "lean_theorems_count": 18,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "scripts/check_admission_replay.py"
            ],
            "standalone_python_mechanization": False,
            "meta_validation_only": True,
            "incoming_edge_count": 4,
            "outgoing_edge_count": 1
        },
        "missing_unit_tests": [
            "Dedicated standalone Python unit tests implementing rational complex arithmetic, gratNormSq, and multi-step transport.",
            "Boundary unit tests checking transport composition on identity transports and zero norm vectors.",
            "Algebraic unit tests verifying norm multiplicativity gratNormSq(z * w) = gratNormSq(z) * gratNormSq(w)."
        ],
        "missing_integration_tests": [
            "Upstream integration tests verifying that transport structures from DER-50 and schedule guards from DER-57 compose into DER-72.",
            "Downstream integration tests confirming that Batch 10 quotient coherence satisfies preconditions for DER-73 window synthesis.",
            "Retention integration tests asserting that one-bit retention state S4 commutes across transport compositions."
        ],
        "missing_end_to_end_tests": [
            "End-to-end transport chain simulations evaluating quotient coherence across 20-step composite paths.",
            "Multi-step commutativity end-to-end tests checking that path alternatives evaluate to identical quotient states.",
            "Cross-facet correspondence tests matching Lean gratNormSq_mul with Python rational field arithmetic."
        ],
        "missing_mutation_tests": [
            "Complex multiplication mutation tests altering cross-terms in rational complex multiplication.",
            "Norm squared mutation tests changing x^2 + y^2 to x^2 - y^2 (hyperbolic norm).",
            "Transport composition mutation tests dropping associativity in chained transport maps."
        ]
    },
    "DER-73": {
        "id": "DER-73",
        "code": "WDP-BATCH-11-OBSTRUCTION-AND-WINDOW-SYNTHESIS",
        "layer": "6_WDP_CANONICAL_REPLAY_AND_BRIDGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "WDP Batch 11 Synthesis: Windowed Obstruction Bounds and Local-Global Glueing Certificates",
        "current_coverage": {
            "lean_theorems_count": 12,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "scripts/check_admission_replay.py"
            ],
            "standalone_python_mechanization": False,
            "meta_validation_only": True,
            "incoming_edge_count": 6,
            "outgoing_edge_count": 1
        },
        "missing_unit_tests": [
            "Dedicated standalone Python unit tests calculating windowed obstruction indices and local-global gluing certificates.",
            "Boundary unit tests evaluating obstruction bounds on single windows (zero obstruction) and 3-window overlaps.",
            "Event count unit tests checking stepRung change differences against admitting count inequalities."
        ],
        "missing_integration_tests": [
            "Upstream integration tests confirming that overlap frustration from DER-52 and transport from DER-72 construct valid Batch 11 certificates.",
            "Downstream integration tests verifying that window obstruction bounds feed into DER-74 higher cohomology synthesis.",
            "Carrier integration tests checking multiplicity M1 scaling across windowed partition overlaps."
        ],
        "missing_end_to_end_tests": [
            "End-to-end local-global gluing tests verifying that certified window families assemble into consistent global states.",
            "Obstruction bound end-to-end tests checking that total frustration remains bounded under window mesh refinement.",
            "Cross-facet correspondence tests matching Lean stepRung_change_eq_elems_diff with Python event counters."
        ],
        "missing_mutation_tests": [
            "Admitting count mutation tests inverting the inequality admittingCount <= everyCount to >=.",
            "Window obstruction mutation tests setting the frustration lower bound to negative infinity.",
            "Gluing certificate mutation tests omitting boundary consistency checks between overlapping windows."
        ]
    },
    "DER-74": {
        "id": "DER-74",
        "code": "WDP-BATCH-12-HIGHER-COHOMOLOGY-AND-CURVATURE-SYNTHESIS",
        "layer": "6_WDP_CANONICAL_REPLAY_AND_BRIDGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "WDP Batch 12 Synthesis: Simplicial Bianchi Conservation and Curvature-Holonomy Coupling",
        "current_coverage": {
            "lean_theorems_count": 18,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "scripts/check_admission_replay.py"
            ],
            "standalone_python_mechanization": False,
            "meta_validation_only": True,
            "incoming_edge_count": 6,
            "outgoing_edge_count": 3
        },
        "missing_unit_tests": [
            "Dedicated standalone Python unit tests implementing simplicial boundary differentials, verifying d^2 = 0 nilpotency.",
            "Boundary unit tests evaluating Bianchi identities on flat complexes vs complexes with localized curvature defects.",
            "Engine capacity unit tests checking rule observation counts across all 144 Genesis engine classes."
        ],
        "missing_integration_tests": [
            "Upstream integration tests confirming that discrete curvature splits from DER-53 and window bounds from DER-73 feed into DER-74.",
            "Downstream integration tests verifying that curvature-holonomy couplings satisfy preconditions for DER-75 capstone synthesis.",
            "Cosmos integration tests linking Bianchi conservation with IMG-01 and IMG-08 higher-dimensional cosmos models."
        ],
        "missing_end_to_end_tests": [
            "End-to-end simplicial cohomology simulations checking that total Bianchi curvature sums vanish on closed 3-surfaces.",
            "Curvature-holonomy coupling end-to-end tests verifying holonomy changes match enclosed curvature integrals.",
            "Cross-facet correspondence tests matching Lean bianchi_conservation_tetrahedral with Python boundary matrix calculations."
        ],
        "missing_mutation_tests": [
            "Coboundary nilpotency mutation tests altering boundary operator signs so that d^2 != 0.",
            "Curvature-holonomy coupling mutation tests decoupling link holonomies from face curvature values.",
            "Engine capacity mutation tests exceeding declared capacity limits for class 144 engines."
        ]
    },
    "DER-75": {
        "id": "DER-75",
        "code": "WDP-BATCH-13-TERMINAL-CAPSTONE-SYNTHESIS",
        "layer": "6_WDP_CANONICAL_REPLAY_AND_BRIDGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "WDP Batch 13 Terminal Synthesis: End-to-End Witnessed Difference Programme Replay Closure",
        "current_coverage": {
            "lean_theorems_count": 13,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "scripts/check_admission_replay.py"
            ],
            "standalone_python_mechanization": False,
            "meta_validation_only": True,
            "incoming_edge_count": 6,
            "outgoing_edge_count": 3
        },
        "missing_unit_tests": [
            "Dedicated standalone Python unit tests implementing the institutional boundary authorization firewall and software projection.",
            "Boundary unit tests evaluating firewall behavior on empty packet streams and all-software vs all-institutional packets.",
            "Tag validation unit tests verifying that packet tag filtering strictly enforces security boundaries."
        ],
        "missing_integration_tests": [
            "Upstream integration tests confirming that outputs from DER-62 (quantum), DER-64 (gauge), and DER-74 (cohomology) are accepted by DER-75.",
            "Downstream integration tests verifying that terminal replay closure supports cosmos extensions IMG-04, IMG-09, and IMG-10.",
            "Full admission integration tests asserting that S0, S4, S5, and M1 admissions are accounted for at terminal capstone."
        ],
        "missing_end_to_end_tests": [
            "Comprehensive end-to-end replay test verifying entire derivation DAG from mark to DER-75 capstone under non-zero costs.",
            "Security firewall end-to-end tests asserting that institutional packets cannot bypass software projection gates.",
            "Cross-facet correspondence tests matching Lean guardedEnforcement_respects_boundary with Python firewall logs."
        ],
        "missing_mutation_tests": [
            "Firewall bypass mutation tests allowing untagged institutional packets to pass software projections.",
            "Boundary respect mutation tests inverting the boolean outcome of RespectsInstitutionalBoundary.",
            "Terminal closure mutation tests marking replay verification successful when intermediate assertions fail."
        ]
    },
    "DER-76": {
        "id": "DER-76",
        "code": "WDP-COUNTING-COST-FORCED-DECLARED-WINDOW",
        "layer": "6_WDP_CANONICAL_REPLAY_AND_BRIDGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Bare Counting with Disjoint Additivity Forces an l1 Cost on a Declared Window",
        "current_coverage": {
            "lean_theorems_count": 6,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "scripts/check_one_way_of_seeing.py"
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 4,
            "outgoing_edge_count": 4
        },
        "missing_unit_tests": [
            "Property-based Python unit tests evaluating counting_cost_forced across randomized integer weight vectors and window lengths.",
            "Boundary unit tests verifying empty-window cost zero and singleton-window unit normalization.",
            "Equivalence unit tests comparing recursive list cost accumulation against iterative sum(abs(w(x))) evaluation."
        ],
        "missing_integration_tests": [
            "Upstream integration tests verifying that sign-invariant unit normalizations from DER-14 and sector weights from DER-27 feed DER-76.",
            "Downstream integration tests confirming that DER-76 counting cost feeds DER-77, DER-78, DER-80, and DER-81.",
            "Admission integration tests checking S0 and S5 cost target compliance across window concatenations."
        ],
        "missing_end_to_end_tests": [
            "End-to-end window partitioning simulations verifying disjoint additivity across multi-segment observation streams.",
            "Cross-facet correspondence tests matching Lean counting_cost_forced_weighted with Python check_one_way_of_seeing.py outputs.",
            "Refusal end-to-end tests confirming that non-additive window functionals are rejected by the S1 check suite."
        ],
        "missing_mutation_tests": [
            "Absolute value mutation tests replacing iabs(z) with z in weightedCost and verifying negative weight detection.",
            "Base case mutation tests setting empty-window cost C([]) = 1 instead of 0.",
            "Concatenation mutation tests replacing C(xs) + C(ys) with max(C(xs), C(ys))."
        ]
    },
    "DER-77": {
        "id": "DER-77",
        "code": "WDP-COUNTING-ACCOUNT-CEILING-FOUR-AND-DEFECT",
        "layer": "6_WDP_CANONICAL_REPLAY_AND_BRIDGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Two-Setting Counting Readout Reaches Algebraic Ceiling 4 with +4 Capacity Defect",
        "current_coverage": {
            "lean_theorems_count": 6,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "scripts/check_one_way_of_seeing.py"
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 4,
            "outgoing_edge_count": 1
        },
        "missing_unit_tests": [
            "Exhaustive Python unit tests enumerating all denominator-4 non-negative context tables satisfying marginal parity.",
            "Boundary unit tests checking counting_defect_two_sector on zero-defect axis inputs vs maximal-defect unit inputs.",
            "Marginal consistency unit tests verifying row and column sums across all four setting pairs."
        ],
        "missing_integration_tests": [
            "Upstream integration tests connecting DER-48 dual probe correlators and DER-76 counting cost to DER-77.",
            "Downstream integration tests verifying that the ceiling-4 table from DER-77 triggers the capacity violation in DER-79.",
            "Admission integration tests checking S0 and S5 compliance on cleared-denominator table arithmetic."
        ],
        "missing_end_to_end_tests": [
            "End-to-end context table replay computing four-probe correlator totals from raw table entries to score 16/4 = 4.",
            "Cross-facet correspondence tests matching Lean readout_reaches_four and counting_defect_two_sector with Python checks.",
            "Defect comparison end-to-end tests contrasting l1 counting defect (+4) against l2 capacity conservation (0)."
        ],
        "missing_mutation_tests": [
            "Sign flip mutation tests changing context (1,1) anti-correlation sign from -c11 to +c11.",
            "Normalization mutation tests altering a single table entry so total sum != 4.",
            "Marginal mutation tests perturbing tbl 0 on one context to break no-signaling marginal agreement."
        ]
    },
    "DER-78": {
        "id": "DER-78",
        "code": "WDP-COUNTING-COST-ONE-WAY-INDEPENDENCE",
        "layer": "6_WDP_CANONICAL_REPLAY_AND_BRIDGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Asymmetry of Probe Independence Under Two-Sector Counting Cost",
        "current_coverage": {
            "lean_theorems_count": 2,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "scripts/check_one_way_of_seeing.py"
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 3,
            "outgoing_edge_count": 1
        },
        "missing_unit_tests": [
            "Parameterized Python unit tests checking |q+p| + |-p| >= q across dense grids of integers p and positive q.",
            "Boundary unit tests evaluating probe shifts at t = -1, 0, +1 for both presentation-probe orderings.",
            "Counterexample unit tests verifying strict cost reduction |1 + (-1)*1| + |-1 + (-1)*0| = 1 < 2."
        ],
        "missing_integration_tests": [
            "Upstream integration tests verifying that DER-76 two-sector counting cost supplies the norm used in DER-78.",
            "Downstream integration tests confirming that DER-78 one-way independence motivates OWE-14 and feeds DER-82.",
            "Admission integration tests checking S0 and S5 tracking across rational scaling checks."
        ],
        "missing_end_to_end_tests": [
            "End-to-end directional independence audit comparing l1 probe asymmetry against symmetric inner-product orthogonality.",
            "Cross-facet correspondence tests matching Lean independent_of_probe and independence_not_symmetric with Python outputs.",
            "Rational scaling sweep end-to-end tests over denominator bounds q in [1, 100]."
        ],
        "missing_mutation_tests": [
            "Denominator guard mutation tests allowing q <= 0 in independent_of_probe.",
            "Vector coordinate mutation tests replacing probe [1,-1] with [1,0] and checking that asymmetry disappears.",
            "Inequality direction mutation tests flipping >= to > at p = 0 where equality holds."
        ]
    },
    "DER-79": {
        "id": "DER-79",
        "code": "WDP-WITNESS-CAPACITY-VIOLATION-AND-BOUND",
        "layer": "6_WDP_CANONICAL_REPLAY_AND_BRIDGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Witness Capacity Violation by Ceiling-4 Table and Integer Capacity Bound",
        "current_coverage": {
            "lean_theorems_count": 6,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "scripts/check_one_way_of_seeing.py"
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 3,
            "outgoing_edge_count": 2
        },
        "missing_unit_tests": [
            "Python unit tests checking (a+b)^2 + (a-b)^2 = 2*(a^2+b^2) and (a+b)^2 <= 2*(a^2+b^2) across integer grids.",
            "Boundary unit tests evaluating capacity bound readout_sq_le_eight at saturation points a^2+b^2 = 4.",
            "Table comparison unit tests contrasting ceiling-4 squared sum (8 > 4) with all-agree squared sum (4 <= 4)."
        ],
        "missing_integration_tests": [
            "Upstream integration tests verifying that the ceiling-4 table from DER-77 feeds directly into DER-79.",
            "Downstream integration tests confirming that DER-79 feeds DER-82 and motivates bridge target IMG-04.",
            "Admission integration tests verifying S0 and S5 compliance across quadratic capacity checks."
        ],
        "missing_end_to_end_tests": [
            "End-to-end witness capacity filtering pipeline separating capacity-respecting tables (s^2 <= 8) from ceiling-4 tables (s^2 = 16).",
            "Cross-facet correspondence tests matching Lean ceiling_table_violates_capacity and readout_sq_le_eight with Python checks.",
            "Saturation trajectory end-to-end tests tracking (a+b)^2 as a^2+b^2 varies up to the capacity threshold."
        ],
        "missing_mutation_tests": [
            "Capacity bound mutation tests changing 2*(a^2+b^2) to (a^2+b^2) in sum_sq_le_two_mul.",
            "Threshold mutation tests altering a^2+b^2 <= 4 to a^2+b^2 <= 8 while asserting s^2 <= 8.",
            "Sign mutation tests replacing (a-b)^2 with -(a-b)^2 in two_point_sq_identity."
        ]
    },
    "DER-80": {
        "id": "DER-80",
        "code": "WDP-READOUT-PLURALITY-QUARTIC-AND-QS2-CONJUGATE",
        "layer": "6_WDP_CANONICAL_REPLAY_AND_BRIDGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Readout Non-Uniqueness: Quartic Conservation Failure and Z[sqrt(2)] Galois Conjugate Plurality",
        "current_coverage": {
            "lean_theorems_count": 10,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "scripts/check_one_way_of_seeing.py"
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 5,
            "outgoing_edge_count": 1
        },
        "missing_unit_tests": [
            "Dedicated Python unit tests implementing QS2 arithmetic (Z[sqrt(2)]), Galois conjugation, and exact cleared-denominator readout weights.",
            "Boundary unit tests verifying quartic conservation failure (1348 != 2402) vs quadratic conservation (50 = 50) on [3,4,0].",
            "Non-multiplicativity unit tests checking g_half(qs2_sq(1,1)) = 17 != 9 = g_half(1,1)^2."
        ],
        "missing_integration_tests": [
            "Upstream integration tests connecting DER-62 two-point Parseval identities and DER-76 counting totals to DER-80.",
            "Downstream integration tests confirming that DER-80 readout plurality scopes DER-82 and motivates OWE-16.",
            "Carrier multiplicity integration tests verifying M1 admission tracking across multi-sector readouts."
        ],
        "missing_end_to_end_tests": [
            "End-to-end dual-readout comparison evaluating standard vs Galois-conjugate probability weights on normalized Z[sqrt(2)] states.",
            "Cross-facet correspondence tests matching Lean qs2_both_readouts_normalise and qs2_order_reversal with Python exact arithmetic.",
            "Power-law sweep end-to-end tests checking two-sector Hadamard conservation across exponents k = 1, 2, 4, 6."
        ],
        "missing_mutation_tests": [
            "Galois sign mutation tests replacing -b with +b in qs2_conj and verifying readout divergence collapses.",
            "Radicand mutation tests changing d = 2 to d = 3 in qs2_sq.",
            "Normalization denominator mutation tests altering 17^2 = 289 to 288 in qs2_both_readouts_normalise."
        ]
    },
    "DER-81": {
        "id": "DER-81",
        "code": "WDP-REDUCIBLE-BOOKKEEPING-AND-FINITE-SYMMETRY-OBSTRUCTION",
        "layer": "6_WDP_CANONICAL_REPLAY_AND_BRIDGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Self-Dual Nonnegative Cone Reducibility and Order-8 Counting Symmetry Obstruction",
        "current_coverage": {
            "lean_theorems_count": 3,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "scripts/check_one_way_of_seeing.py"
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 4,
            "outgoing_edge_count": 1
        },
        "missing_unit_tests": [
            "Python unit tests verifying self-duality of the non-negative orthant (Z>=0)^2 and zero cross-pairing of axis components.",
            "Exhaustive unit tests enumerating all 2x2 integer matrices in [-5,5]^4 and confirming 8 preserve l1 cost.",
            "Boundary unit tests checking cost preservation on basis vectors (1,0), (0,1) and diagonal (1,1)."
        ],
        "missing_integration_tests": [
            "Upstream integration tests connecting DER-55 sector splitting and DER-76 counting cost to DER-81.",
            "Downstream integration tests confirming that DER-81 bookkeeping reducibility motivates cross-sector polar pairing in DER-82.",
            "Admission integration tests verifying S0 and S5 tracking across cone duality and symmetry checks."
        ],
        "missing_end_to_end_tests": [
            "End-to-end cone decomposition and symmetry group audit contrasting reducible l1 bookkeeping with irreducible l2 inner products.",
            "Cross-facet correspondence tests matching Lean nonneg_pairs_self_dual and cost_preserving_is_signed_permutation with Python checks.",
            "Group composition end-to-end tests verifying that the 8 cost-preserving integer matrices form the dihedral group D4."
        ],
        "missing_mutation_tests": [
            "Cross-pairing mutation tests altering dot2((x0,0), (0,x1)) from 0 to x0*x1.",
            "Cone sign mutation tests permitting negative coordinates in nonneg2.",
            "Matrix entry mutation tests relaxing |a|+|c|=1 to |a|+|c|<=2 in cost_preserving_is_signed_permutation."
        ]
    },
    "DER-82": {
        "id": "DER-82",
        "code": "WDP-TWO-MOVES-POLAR-PAIRING-AND-UNIQUENESS",
        "layer": "6_WDP_CANONICAL_REPLAY_AND_BRIDGE",
        "bucket": "DERIVED",
        "status_detail": "DERIVED_CONDITIONALLY",
        "title": "Conditional Closure Under the Two Moves: Polar Bi-Additivity, Integer Homogeneity, Capacity Bound, Reciprocity, and Readout Uniqueness",
        "current_coverage": {
            "lean_theorems_count": 9,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "scripts/check_one_way_of_seeing.py"
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 12,
            "outgoing_edge_count": 1
        },
        "missing_unit_tests": [
            "Python unit tests checking polar bi-additivity, integer homogeneity polar(n*u, v) = n*polar(u, v), and four_N_linear_comb.",
            "Boundary unit tests evaluating law_implies_capacity_bound at n = 0, negative scalars, and orthogonal vs parallel vectors.",
            "Uniqueness unit tests verifying polar_is_the_readout on concrete quadratic forms over Z^2 and Z^4."
        ],
        "missing_integration_tests": [
            "Upstream integration tests verifying that DER-51, DER-61, DER-62, and DER-78..DER-81 compose into DER-82.",
            "Bridge dependency integration tests confirming that OWE-14, OWE-15, and OWE-16 classify DER-82 as CONDITIONALLY_PERFECTED.",
            "Downstream integration tests checking that DER-82 motivates IMG-03 while keeping IMG-03 in the IMAGINED bucket."
        ],
        "missing_end_to_end_tests": [
            "End-to-end Two-Moves recovery simulation executing UpperCapacity -> CapacityConservation -> polar bi-additivity -> Cauchy-Schwarz.",
            "Cross-facet correspondence tests matching all 9 Lean theorems in TwoMoves.lean with Python check_one_way_of_seeing.py.",
            "Conditional audit end-to-end tests verifying that discharging OWE-14..OWE-16 is required before unconditional promotion."
        ],
        "missing_mutation_tests": [
            "Polar definition mutation tests changing N(u+v) - N(u-v) to N(u+v) + N(u-v) and verifying bi-additivity fails.",
            "Homogeneity sign mutation tests dropping negation in polar(-u, v) = -polar(u, v).",
            "Discriminant bound mutation tests altering 16*N(u)*N(v) to 4*N(u)*N(v) in law_implies_capacity_bound."
        ]
    },
    "OWE-14": {
        "id": "OWE-14",
        "code": "WDP-RECIPROCITY-ADMISSION-BRIDGE",
        "layer": "6_OWED_BRIDGES",
        "bucket": "OWED",
        "status_detail": "OPEN_PROOF_OBLIGATION",
        "title": "Presentation-Observation Reciprocity Admission Bridge (Move 1)",
        "current_coverage": {
            "lean_theorems_count": 0,
            "python_checks": [
                "scripts/check_one_way_of_seeing.py"
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 0,
            "outgoing_edge_count": 1
        },
        "missing_unit_tests": [
            "Python unit tests checking Reciprocity(N): N(u+v) = N(u-v) <-> N(v+u) = N(v-u) across symmetric and asymmetric functionals.",
            "Boundary unit tests evaluating reciprocity on zero vectors and sign-inverted probes.",
            "Counterexample unit tests verifying that l1 counting cost with asymmetric probe scaling violates reciprocity."
        ],
        "missing_integration_tests": [
            "Integration tests verifying that OWE-14 is registered in admissions_catalog under reciprocity_admission.",
            "Downstream integration tests confirming that DER-82 declares an incoming requires_admission edge from OWE-14.",
            "Tripartite audit integration tests checking that OWE-14 is classified as NON_PERFECTED open bridge obligation."
        ],
        "missing_end_to_end_tests": [
            "End-to-end admission pricing audit tracing Move 1 from DER-78 asymmetry through OWE-14 to DER-82.",
            "DAG validation end-to-end tests confirming validate_derivation_dag.py --run-checks executes OWE-14 Python checks.",
            "Ledger consistency end-to-end tests verifying IMG-03 cites OWE-14 in its statement."
        ],
        "missing_mutation_tests": [
            "Admission catalog mutation tests deleting reciprocity_admission and verifying DAG validation fails closed.",
            "Edge kind mutation tests changing OWE-14 -> DER-82 from requires_admission to derives.",
            "Status mutation tests marking OWE-14 as PERFECTED without Lean formalization."
        ]
    },
    "OWE-15": {
        "id": "OWE-15",
        "code": "WDP-CAPACITY-CONSERVATION-ADMISSION-BRIDGE",
        "layer": "6_OWED_BRIDGES",
        "bucket": "OWED",
        "status_detail": "OPEN_PROOF_OBLIGATION",
        "title": "Witness Capacity Conservation Admission Bridge (Move 2)",
        "current_coverage": {
            "lean_theorems_count": 0,
            "python_checks": [
                "scripts/check_one_way_of_seeing.py"
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 0,
            "outgoing_edge_count": 1
        },
        "missing_unit_tests": [
            "Python unit tests checking UpperCapacity(N) and CapacityConservation(N) across quadratic vs non-quadratic forms.",
            "Boundary unit tests evaluating upper_implies_law reduction on doubled vectors 2*u and 2*v.",
            "Defect unit tests measuring N(u+v) + N(u-v) - 2*(N(u)+N(v)) across l1, l2, and l4 readouts."
        ],
        "missing_integration_tests": [
            "Integration tests verifying that OWE-15 is registered in admissions_catalog under capacity_conservation_admission.",
            "Downstream integration tests confirming that DER-82 declares an incoming requires_admission edge from OWE-15.",
            "Tripartite audit integration tests checking that OWE-15 is classified as NON_PERFECTED open bridge obligation."
        ],
        "missing_end_to_end_tests": [
            "End-to-end admission pricing audit tracing Move 2 from DER-77/DER-79 capacity failure through OWE-15 to DER-82.",
            "DAG validation end-to-end tests confirming validate_derivation_dag.py --run-checks executes OWE-15 Python checks.",
            "Ledger consistency end-to-end tests verifying IMG-03 cites OWE-15 in its statement."
        ],
        "missing_mutation_tests": [
            "Admission catalog mutation tests deleting capacity_conservation_admission and verifying DAG validation fails closed.",
            "Parallelogram coefficient mutation tests changing 2*(N(u)+N(v)) to (N(u)+N(v)) in capacity conservation checks.",
            "Status mutation tests marking DER-82 as unconditionally PERFECTED while depending on OWE-15."
        ]
    },
    "OWE-16": {
        "id": "OWE-16",
        "code": "WDP-SQRT2-SCALAR-ACTION-ADMISSION-BRIDGE",
        "layer": "6_OWED_BRIDGES",
        "bucket": "OWED",
        "status_detail": "OPEN_PROOF_OBLIGATION",
        "title": "Quadratic-Surd Scalar Action and Fixed Real Embedding Admission Bridge",
        "current_coverage": {
            "lean_theorems_count": 0,
            "python_checks": [
                "scripts/check_one_way_of_seeing.py"
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 0,
            "outgoing_edge_count": 1
        },
        "missing_unit_tests": [
            "Python unit tests comparing positive (+sqrt(2)) and conjugate (-sqrt(2)) real embeddings on Z[sqrt(2)] state vectors.",
            "Boundary unit tests verifying that pure integer vectors (b = 0) yield identical weights under both embeddings.",
            "Order-reversal unit tests checking that mixed-surd vectors flip sector preference under Galois conjugation."
        ],
        "missing_integration_tests": [
            "Integration tests verifying that OWE-16 is registered in admissions_catalog under sqrt2_scalar_action_admission.",
            "Downstream integration tests confirming that DER-82 declares an incoming requires_admission edge from OWE-16.",
            "Tripartite audit integration tests checking that OWE-16 is classified as NON_PERFECTED open bridge obligation."
        ],
        "missing_end_to_end_tests": [
            "End-to-end admission pricing audit tracing scalar embedding selection from DER-80 through OWE-16 and DER-82 to IMG-03.",
            "DAG validation end-to-end tests confirming validate_derivation_dag.py --run-checks executes OWE-16 Python checks.",
            "Ledger consistency end-to-end tests verifying IMG-03 cites OWE-16 in its statement."
        ],
        "missing_mutation_tests": [
            "Admission catalog mutation tests deleting sqrt2_scalar_action_admission and verifying DAG validation fails closed.",
            "Embedding sign mutation tests conflating sigma(sqrt(2)) = -sqrt(2) with +sqrt(2).",
            "Bucket mutation tests promoting IMG-03 to DERIVED while OWE-16 remains open."
        ]
    }
}


def _populate_tfq_critiques() -> None:
    from pathlib import Path
    import sys

    root = Path(__file__).resolve().parents[1]
    if str(root / "scripts") not in sys.path:
        sys.path.insert(0, str(root / "scripts"))
    import build_dag

    _, ext_nodes, ext_edges = build_dag._build_wave2_and_po_extension()
    inc_counts: dict[str, int] = {n["id"]: 0 for n in ext_nodes}
    out_counts: dict[str, int] = {n["id"]: 0 for n in ext_nodes}
    for e in ext_edges:
        if e["to"] in inc_counts:
            inc_counts[e["to"]] += 1
        if e["from"] in out_counts:
            out_counts[e["from"]] += 1

    for n in ext_nodes:
        nid = n["id"]
        code = n["code"]
        layer = n["layer"]
        bucket = n["bucket"]
        status_detail = n["status_detail"]
        title = n["title"]
        arts = n.get("artifacts", {})
        mod = n.get("lean_module") or arts.get("lean_module", "")
        py_checks = list(arts.get("python_checks", []))
        py_mod = n.get("python_module") or (py_checks[0] if py_checks else "scripts/check_primitive_difference.py")
        thm_cnt = len(n.get("lean_theorems") or arts.get("lean_theorems", []))

        ADV1_WDP_CRITIQUES[nid] = {
            "soundness": (
                f"Verified across {thm_cnt} Lean theorem(s) in {mod} with zero sorry and zero Classical.choice. "
                f"Formalizes {title} over finite discrete carriers and exact arithmetic; "
                f"does not extend to infinite-dimensional continuum limits."
            ),
            "prose_vs_code": (
                f"Mathematical derivation paper for {nid} ({code}) aligns with constructive declarations in {mod} "
                f"and executable Python checks in {py_mod}."
            ),
            "boundaries_assumptions": (
                f"Boundary conditions: finite discrete state carrier, explicit rational/integer arithmetic, "
                f"and host substrate admission S0_lean_core_host."
            ),
            "missing_unit": (
                f"Unit: (1) Lean boundary lemma testing degenerate carrier cardinality for {mod}; "
                f"(2) Python unit test sweeping extreme rational and integer inputs in {py_mod}."
            ),
            "missing_integration": (
                f"Integration: Seam test verifying composition between {nid} ({code}) and adjacent stage derivations."
            ),
            "missing_e2e": (
                f"End-to-End: Full pipeline replay from Lean receipt verification of {mod} through {py_mod}."
            ),
            "missing_mutation": (
                f"Mutation: Perturb invariant coefficients or sign guards in {py_mod} and verify fail-closed refusal."
            ),
        }

        ADV2_WDP_NODES[nid] = {
            "id": nid,
            "code": code,
            "layer": layer,
            "bucket": bucket,
            "status_detail": status_detail,
            "title": title,
            "current_coverage": {
                "lean_theorems_count": thm_cnt,
                "python_checks": py_checks,
                "standalone_python_mechanization": True,
                "meta_validation_only": False,
                "incoming_edge_count": inc_counts[nid],
                "outgoing_edge_count": out_counts[nid],
            },
            "missing_unit_tests": [
                f"Python unit tests exercising boundary and refusal paths in {py_mod} for {nid}.",
                f"Cross-check unit tests matching {thm_cnt} Lean theorem(s) in {mod} against Python oracle outputs.",
            ],
            "missing_integration_tests": [
                f"Upstream integration tests verifying parent node inputs into {nid} ({code}).",
                f"Admission traceability integration tests confirming S0_lean_core_host wiring for {nid}.",
            ],
            "missing_end_to_end_tests": [
                f"End-to-end verification replaying {nid} from Lean receipt check to Python oracle evaluation.",
                f"Tripartite audit end-to-end check confirming {nid} achieves PERFECTED correspondence.",
            ],
            "missing_mutation_tests": [
                f"Oracle mutation tests injecting off-by-one or sign-flip perturbations into {py_mod} for {nid}.",
                f"Receipt hash mutation tests verifying {nid} fails closed when {mod} source digest is altered.",
            ],
        }


_populate_tfq_critiques()


# --- One Way of Seeing seam, OmegaCodex carrier (DER-83..DER-85, OWE-17) ---
# OWE-14 and OWE-15 are shared with the WitnessedDifference seam above and keep its critiques.
_OMEGA_CODEX_ADV1 = {
    "DER-83": {
        "soundness": (
            "Verified across 62 Lean theorems in OmegaCodex/Core.lean using core axioms propext and Quot.sound. "
            "Formalizes stagings Staging S := S -> Int, counting_cost_forced on a declared repeat-free sector list "
            "under DisjointAdditive, NonnegHomogeneous, and SignSymmetric, weight_equal_along_relabeling, "
            "dual bound pairingOn_le_costOn, the two-sector counting account (e1, e2, fplus, fminus, pr_correlators, "
            "pr_account_reaches_four, prob4_*, basis_defect_four, comparison_changes_total), one-way independence "
            "(e1_independent_of_fminus, fminus_not_independent_of_e1, e1_certificate_family, fminus_certificate_unique), "
            "nonneg_pairs_self_dual, counting_symmetries_are_signed_permutations, and iabs_third_order_sum_zero. "
            "Vulnerability: Signed-permutation characterization is established for two sectors (Staging Bool); "
            "general n-sector signed-permutation characterization remains Supplied."
        ),
        "prose_vs_code": (
            "Prose in docs/one_way_of_seeing/02_glossary.md and 03_master_chain.md maps the four-act vocabulary "
            "to explicit Lean declarations in OmegaCodex/Core.lean over Int-valued stagings."
        ),
        "boundaries_assumptions": (
            "Boundary conditions: Repeat-free finite sector list NoRepeat L; two-sector carrier Bool; probe bound |z_i| <= 1. "
            "Declared assumptions: DisjointAdditive, NonnegHomogeneous, SignSymmetric, and the readout prescription prob4."
        ),
        "missing_unit": (
            "Unit: (1) Lean theorem extending signed-permutation symmetry characterization from 2 sectors to n sectors; "
            "(2) Python unit test checking counting_cost_forced on sector lists of length > 5 with non-uniform weights."
        ),
        "missing_integration": (
            "Integration: Seam test linking DER-83 two-sector counting account correlators to DER-84 BitClause violation."
        ),
        "missing_e2e": (
            "End-to-End: Full execution of scripts/check_omega_codex_seam.py verifying S1, S2, S3, S6, and B1 checks."
        ),
        "missing_mutation": (
            "Mutation: Drop NoRepeat L in counting_cost_forced or perturb prob4 by a sign flip; verify checks fail closed."
        ),
    },
    "DER-84": {
        "soundness": (
            "Verified across 31 Lean theorems in OmegaCodex/Recovery.lean using core axioms propext and Quot.sound. "
            "Formalizes BitClause and chsh_sq_le_eight_of_bitClause, counting_account_violates_bitClause, "
            "CapacityConservation, UpperHalf and Doubling (law_of_upper_half), the polarized pairing pol u v = cap(u+v) - cap(u-v) "
            "(symmetry, additivity, integer homogeneity without continuity, pol_self, cap_expand), "
            "independent_iff_pol_zero, reciprocity_of_law, bit_clause_of_law, and chsh_sq_le_eight_of_law. "
            "Vulnerability: Isolation (unique certificate under the law) is left as open gap G1; "
            "CapacityConservation and Reciprocity themselves are conditional Props priced as OWE-15 and OWE-14."
        ),
        "prose_vs_code": (
            "Prose in 02_glossary.md and 03_master_chain.md records Move 1 (reciprocity) and Move 2 (capacity conservation) "
            "as conditional recovery moves; Recovery.lean derives their consequences over Int without continuity."
        ),
        "boundaries_assumptions": (
            "Boundary conditions: Staging capacity cap u <= 1; additive probes f, g bounded by f(w)^2 <= cap(w). "
            "Declared assumptions: CapacityConservation cap, Nonneg cap, and Doubling cap."
        ),
        "missing_unit": (
            "Unit: (1) Lean theorem formalizing certificate isolation under CapacityConservation (gap G1); "
            "(2) Python unit test evaluating pol_smul_left and cap_expand across wider integer coefficient grids."
        ),
        "missing_integration": (
            "Integration: Seam test connecting DER-84 polarized pairing pol to DER-85 gram_pairing_is_polarization."
        ),
        "missing_e2e": (
            "End-to-End: Recovery pipeline check from UpperHalf and Doubling through CapacityConservation to S^2 <= 8."
        ),
        "missing_mutation": (
            "Mutation: Replace <= 4 with <= 8 in BitClause; verify chsh_sq_le_eight_of_bitClause fails."
        ),
    },
    "DER-85": {
        "soundness": (
            "Verified across 29 Lean theorems in OmegaCodex/Bridge.lean using core axioms propext and Quot.sound. "
            "Formalizes pair scalars Rt2 (a + b sqrt 2), readout non-selection (quartic_rival_not_conserved, "
            "conjugate_state_divergence, conjugate_readout_reverses_order), quadratic_readout_conserves, "
            "quadratic_readout_sqrt2_homogeneous, 625-pair grid checks (conservation_on_grid, conjugate_sqrt2_homogeneous_on_grid), "
            "quadCapacity_conserves, countCapacity_violates_law, gram_pairing_is_polarization, gram_capacity_conserves, "
            "no_integer_scalar_squares_to_two, shared_part_has_no_integer_normalizer, pairing_from_law, and finite negative boundaries "
            "(counting_third_order_sum_zero, indefinite_capacity_conserves, weak_positivity_does_not_give_pairing, no_counting_symmetry_mixes_sectors). "
            "Vulnerability: Native attainment of S^2 = 8 over Rt2 is left as open gap G2."
        ),
        "prose_vs_code": (
            "Prose in 02_glossary.md, 03_master_chain.md, and 06_upstream_map.md aligns every readout rival, "
            "pair-scalar identity, and negative boundary with its theorem in Bridge.lean."
        ),
        "boundaries_assumptions": (
            "Boundary conditions: 25-element Rt2 grid [-2..2]^2 (625 pairs); cleared-denominator comparisons. "
            "Declared assumptions: fixed embedding of Rt2 (whether id or conjugation reads the cost order)."
        ),
        "missing_unit": (
            "Unit: (1) Lean theorem establishing native cleared-denominator attainment of S^2 = 8 over Rt2 (gap G2); "
            "(2) Python unit test checking three-sector norm conservation additivity."
        ),
        "missing_integration": (
            "Integration: Seam test verifying that DER-61 observerPairing and DER-62 parseval_two_point_identity compose with DER-84 in Bridge.lean."
        ),
        "missing_e2e": (
            "End-to-End: Complete execution of scripts/check_omega_codex_seam.py and tests/test_omega_codex_seam.py across all 122 theorems."
        ),
        "missing_mutation": (
            "Mutation: Apply rt2_double once instead of twice in conservation_on_grid; verify conservation check fails closed."
        ),
    },
    "OWE-14": {
        "soundness": (
            "Open proof obligation (2 boundary/conditional Lean theorems in OmegaCodex/Recovery.lean: reciprocity_of_law, independent_iff_pol_zero). "
            "Tracks Move 1 (Reciprocity of independence, reciprocity_admission) as an explicit priced admission: "
            "refuted by the two-sector counting account (e1_independent_of_fminus, fminus_not_independent_of_e1) and derived under CapacityConservation."
        ),
        "prose_vs_code": (
            "Prose in 02_glossary.md and 05_dag_changes.md records reciprocity_admission as OWED when CapacityConservation is not assumed, "
            "and notes that in two sectors reciprocity does not imply CapacityConservation (the hexagon cost reaches 3)."
        ),
        "boundaries_assumptions": (
            "Boundary conditions: Cleared-denominator rational multiples a/b with b > 0; two-sector vs three-or-more-sector regimes."
        ),
        "missing_unit": (
            "Unit: (1) Native Lean formalization of the two-sector hexagon norm counterexample reaching S = 3 under reciprocity; "
            "(2) Python unit test verifying OWE-14 admission catalog registration."
        ),
        "missing_integration": (
            "Integration: Seam test between DER-83 one-way independence witnesses and OWE-14 reciprocity_admission."
        ),
        "missing_e2e": (
            "End-to-End: DAG audit test confirming OWE-14 gates IMG-03 and remains in bucket OWED."
        ),
        "missing_mutation": (
            "Mutation: Promote OWE-14 bucket to DERIVED in derivation_dag.json; verify validate_derivation_dag.py fails closed."
        ),
    },
    "OWE-15": {
        "soundness": (
            "Open proof obligation (4 conditional Lean theorems in OmegaCodex/Recovery.lean: law_of_upper_half, bit_clause_of_law, "
            "chsh_sq_le_eight_of_law, reciprocity_of_law). Tracks Move 2 (Capacity conservation under comparison, capacity_conservation_admission) "
            "as an explicit priced admission refuted by the counting capacity at (e1, e2) (countCapacity_violates_law)."
        ),
        "prose_vs_code": (
            "Prose in 02_glossary.md, 03_master_chain.md, and 05_dag_changes.md documents that CapacityConservation is not derived from "
            "the counting cost or disjoint additivity, keeping IMG-03 in bucket IMAGINED."
        ),
        "boundaries_assumptions": (
            "Boundary conditions: Two-sector comparison (u+v, u-v); upper-half inequality with doubling."
        ),
        "missing_unit": (
            "Unit: (1) Lean theorem comparing countCapacity defect across arbitrary basis pairs; "
            "(2) Python unit test checking OWE-15 catalog mapping for capacity_conservation_admission."
        ),
        "missing_integration": (
            "Integration: Seam test connecting DER-84 polarized pairing consequences with OWE-15 admission gating on IMG-03 and IMG-04."
        ),
        "missing_e2e": (
            "End-to-End: Audit verification that OWE-15 remains classified as NON_PERFECTED in the tripartite correspondence ledger."
        ),
        "missing_mutation": (
            "Mutation: Remove capacity_conservation_admission from admissions_catalog; verify DAG validation fails closed."
        ),
    },
    "OWE-17": {
        "soundness": (
            "Open proof obligation (3 Lean theorems in OmegaCodex/Bridge.lean: quadratic_readout_sqrt2_homogeneous, "
            "quadratic_readout_is_sqrt2_homogeneous, conjugate_sqrt2_homogeneous_on_grid). "
            "Tracks sqrt(2)-homogeneity of an abstract readout on pair scalars (sqrt2_homogeneity_admission) as a priced admission."
        ),
        "prose_vs_code": (
            "Prose in 02_glossary.md and 05_dag_changes.md distinguishes derived sqrt(2)-homogeneity of gQuad and witnessed grid "
            "homogeneity of gConj from the general abstract readout law priced by OWE-17."
        ),
        "boundaries_assumptions": (
            "Boundary conditions: Pair scalar sqrt2 = (0, 1); 25-point Rt2 grid [-2..2]^2."
        ),
        "missing_unit": (
            "Unit: (1) Lean proof of general gConj sqrt(2)-homogeneity for all x : Rt2; "
            "(2) Python unit test checking non-homogeneous readout rivals under multiplication by sqrt2."
        ),
        "missing_integration": (
            "Integration: Seam test linking DER-85 normalized comparison theorems to OWE-17 sqrt2_homogeneity_admission."
        ),
        "missing_e2e": (
            "End-to-End: Full claim-hygiene and DAG validation run confirming OWE-17 gates IMG-03."
        ),
        "missing_mutation": (
            "Mutation: Change OWE-17 status_detail from OPEN_PROOF_OBLIGATION to LEAN4_AND_PYTHON_VERIFIED; verify validator fails closed."
        ),
    },
    "DER-86": {
        "soundness": (
            "Verified across 54 Lean theorems in OccurrenceLadder.lean under propext and Quot.sound. "
            "Formalizes the finite occurrence ladder across L0 occurrence records, L1 survival, L2 co-occurrence, L3 pattern extraction, "
            "L4 self-recording feedback, L5 regime selection, and L6 composition with non-collapse counterexamples."
        ),
        "prose_vs_code": (
            "Prose derivation manuscript DER-86_OCCURRENCE-LADDER-L0-TO-L6.md aligns with OccurrenceLadder.lean theorems "
            "and mutation checks in tests/test_occurrence_ladder_mutations.py."
        ),
        "boundaries_assumptions": (
            "Boundary conditions: Empty trace vs singleton occurrence; threshold 0 vs positive threshold in L1 survival; "
            "finite regime transition bounds."
        ),
        "missing_unit": (
            "Unit: (1) Lean theorem extending L6 composition associativity to arbitrary n-fold trace concatenations; "
            "(2) Python unit test checking L0-to-L6 strict separation witnesses across randomized finite traces."
        ),
        "missing_integration": (
            "Integration: Seam test connecting DER-01 mark pairs and DER-02 directional asymmetry to DER-86 L0-L6 occurrence ladder."
        ),
        "missing_e2e": (
            "End-to-End: Full occurrence ladder replay from L0 record admission through L6 regime composition."
        ),
        "missing_mutation": (
            "Mutation: Perturb L1 survival threshold or L4 feedback step in test_occurrence_ladder_mutations.py; verify non-collapse checks fail closed."
        ),
    },
}
_OMEGA_CODEX_ADV2 = {
    "DER-83": {
        "id": "DER-83",
        "code": "OWS-CORE-COUNTING-COST-ACCOUNT-INDEPENDENCE-BOOKKEEPING",
        "layer": "8_ONE_WAY_OF_SEEING_SEAM",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Counting Cost Forced on a Declared Sector List, Two-Sector Counting Account Reaching 4, One-Way Independence, Signed-Permutation Bookkeeping, and the Dual Bound on a Sector List",
        "current_coverage": {
            "lean_theorems_count": 62,
            "python_checks": [
                "scripts/check_omega_codex_seam.py",
                "tests/test_omega_codex_seam.py",
                "scripts/check_primitive_difference.py"
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 4,
            "outgoing_edge_count": 3
        },
        "missing_unit_tests": [
            "Property unit tests evaluating counting_cost_forced on randomized repeat-free sector lists of length > 5.",
            "Boundary unit tests checking two-sector certificate families at higher probe bounds.",
            "Signed-permutation unit tests on 3-sector and 4-sector counting accounts."
        ],
        "missing_integration_tests": [
            "Upstream integration tests verifying that DER-01, DER-14, DER-27, and DER-51 structures align with OmegaCodex.Core.",
            "Downstream integration tests confirming that OmegaCodex.Core exports feed cleanly into DER-84 Recovery and DER-85 Bridge.",
            "Admission integration tests checking S0_lean_core_host and S5_additive_cost_target edges on DER-83."
        ],
        "missing_end_to_end_tests": [
            "End-to-end verification tracing from sector decomposition to two-sector counting account readout tables in Python and Lean.",
            "Receipt integrity end-to-end tests matching docs/omega_codex_core_verification.json against live Lean #print axioms output.",
            "Cross-facet correspondence tests verifying parity between Core.lean theorems and check_omega_codex_seam.py."
        ],
        "missing_mutation_tests": [
            "Probe bound mutation tests allowing probe coordinates > 1 and verifying pairing_le_countCost fails closed.",
            "Table entry mutation tests setting e = 2 in prob4 and verifying nonnegativity fails closed.",
            "Lean theorem removal and weakening mutation tests on OmegaCodex.Core in tests/test_lean_receipts.py."
        ]
    },
    "DER-84": {
        "id": "DER-84",
        "code": "OWS-RECOVERY-CAPACITY-BOUND-AND-TWO-MOVES",
        "layer": "8_ONE_WAY_OF_SEEING_SEAM",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Capacity Bound as an Integer Inequality and the Two Recovery Moves over Abstract Comparison Data: Upper Half to Law, Law to Bit Clause and S^2 <= 8, Law to Reciprocity, Polarized Pairing without Continuity",
        "current_coverage": {
            "lean_theorems_count": 31,
            "python_checks": [
                "scripts/check_omega_codex_seam.py",
                "tests/test_omega_codex_seam.py",
                "scripts/check_primitive_difference.py"
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 1,
            "outgoing_edge_count": 4
        },
        "missing_unit_tests": [
            "Boundary unit tests evaluating BitClause and chsh_sq_le_eight_of_bitClause across wider integer correlator grids.",
            "Polarization unit tests checking pol_add_left and pol_smul_left on multi-sector stagings.",
            "Independence unit tests checking cleared-denominator independence equivalence with pol = 0."
        ],
        "missing_integration_tests": [
            "Upstream integration tests checking that DER-83 Core definitions import cleanly into Recovery.lean.",
            "Downstream integration tests confirming that Recovery.lean theorems supply DER-85 Bridge and support IMG-03.",
            "Bridge obligation integration tests linking DER-84 conditional theorems to OWE-14 and OWE-15."
        ],
        "missing_end_to_end_tests": [
            "End-to-end recovery check tracing UpperHalf and Doubling through CapacityConservation to S^2 <= 8.",
            "Receipt verification end-to-end tests validating docs/omega_codex_recovery_verification.json SHA-256 and import hashes.",
            "Cross-facet audit tests matching 03_master_chain.md recovery rows against Recovery.lean."
        ],
        "missing_mutation_tests": [
            "BitClause threshold mutation tests relaxing <= 4 to <= 8 and verifying bound failure.",
            "Polarization sign mutation tests flipping cap(u+v) - cap(u-v) to cap(u+v) + cap(u-v).",
            "Lean theorem removal and weakening mutation tests on OmegaCodex.Recovery in tests/test_lean_receipts.py."
        ]
    },
    "DER-85": {
        "id": "DER-85",
        "code": "OWS-BRIDGE-PAIR-SCALARS-READOUT-NONSELECTION-AND-ONE-MECHANISM",
        "layer": "8_ONE_WAY_OF_SEEING_SEAM",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Pair Scalars a + b sqrt 2, Readout Non-Selection (Quartic and Conjugate Rivals, 625-Pair Grid), the Quadratic Capacity Law from the Two-Point Identity, the Gram Pairing as Polarization, the 2-Adic Normalizer Obstruction, and Finite Forms of Three Negative Boundaries",
        "current_coverage": {
            "lean_theorems_count": 29,
            "python_checks": [
                "scripts/check_omega_codex_seam.py",
                "tests/test_omega_codex_seam.py",
                "scripts/check_primitive_difference.py"
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 6,
            "outgoing_edge_count": 5
        },
        "missing_unit_tests": [
            "Unit tests evaluating Rt2 positivity and ordering at zero and boundary lattice points.",
            "Readout rival unit tests checking quartic, conjugate, and midpoint readouts outside the [-2..2]^2 grid.",
            "Negative boundary unit tests checking indefiniteCapacity and third-order counting sums on larger grids."
        ],
        "missing_integration_tests": [
            "Upstream integration tests verifying that DER-84 Recovery, DER-61 DaggerObserverPairing, and DER-62 GaussianIntQuantumReadout compose into DER-85.",
            "Downstream integration tests checking that DER-85 supports IMG-03 and IMG-04 while keeping IMG-03 in bucket IMAGINED.",
            "Glossary recurrence integration tests verifying Q1 vs H1, positive-weight separation, gauge normalization vs re-presentation, and nonnegative counting readout weights."
        ],
        "missing_end_to_end_tests": [
            "End-to-end execution of scripts/check_omega_codex_seam.py and tests/test_omega_codex_seam.py across all check groups.",
            "Receipt chain end-to-end tests verifying direct_imports hashes from Core.lean, Recovery.lean, DaggerObserverPairing.lean, and GaussianIntQuantumReadout.lean into Bridge.lean.",
            "Cross-facet correspondence tests auditing 02_glossary.md, 03_master_chain.md, and 04_module_map.md against Bridge.lean."
        ],
        "missing_mutation_tests": [
            "Conservation scaling mutation tests applying rt2_double once instead of twice and verifying rejection.",
            "Sector mixing mutation tests sending e1 to (1, 1) and verifying count_cost preservation fails.",
            "Lean theorem removal and weakening mutation tests on OmegaCodex.Bridge in tests/test_lean_receipts.py."
        ]
    },
    "DER-86": {
        "id": "DER-86",
        "code": "OCCURRENCE-LADDER-L0-TO-L6",
        "layer": "1_PREGENESIS_AND_PRIMITIVE_DIFFERENCE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Occurrence Ladder Levels L0 through L6: Occurrence, Survival, Co-Occurrence, Pattern, Self-Recording, Regime Selection, and Composition",
        "current_coverage": {
            "lean_theorems_count": 54,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_occurrence_ladder_mutations.py"
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 2,
            "outgoing_edge_count": 0
        },
        "missing_unit_tests": [
            "Unit tests evaluating L0 through L6 ladder separation on randomized finite traces.",
            "Boundary unit tests checking L1 survival at zero and maximal thresholds.",
            "Property unit tests checking L6 regime composition associativity."
        ],
        "missing_integration_tests": [
            "Upstream integration tests verifying DER-01 and DER-02 feed into DER-86.",
            "Receipt integration tests checking docs/occurrence_ladder_verification.json SHA-256 and theorem coverage.",
            "Admission integration tests verifying S0_lean_core_host and S4_constructor_Ind_Dis_Ref edges."
        ],
        "missing_end_to_end_tests": [
            "End-to-end occurrence ladder evaluation from L0 record capture through L6 composition.",
            "Cross-facet correspondence tests matching OccurrenceLadder.lean against DER-86 prose manuscript.",
            "Full mutation suite execution via tests/test_occurrence_ladder_mutations.py."
        ],
        "missing_mutation_tests": [
            "Survival threshold mutation tests perturbing L1 filtering rules.",
            "Feedback loop mutation tests omitting L4 self-recording state updates.",
            "Lean theorem removal mutation tests on OccurrenceLadder in tests/test_occurrence_ladder_mutations.py."
        ]
    },
    "OWE-14": {
        "id": "OWE-14",
        "code": "OWS-RECIPROCITY-ADMISSION",
        "layer": "8_ONE_WAY_OF_SEEING_SEAM",
        "bucket": "OWED",
        "status_detail": "OPEN_PROOF_OBLIGATION",
        "title": "Reciprocity of Independence (Move 1) as a Priced Admission",
        "current_coverage": {
            "lean_theorems_count": 2,
            "python_checks": [
                "scripts/check_omega_codex_seam.py"
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 0,
            "outgoing_edge_count": 1
        },
        "missing_unit_tests": [
            "Unit tests verifying OWE-14 bucket, status_detail, and reciprocity_admission in derivation_dag.json.",
            "Counterexample unit tests evaluating two-sector hexagon norm reciprocity without CapacityConservation.",
            "Documentation unit tests confirming 02_glossary.md and 05_dag_changes.md record Move 1 and its price."
        ],
        "missing_integration_tests": [
            "Integration tests verifying gates edge from OWE-14 to IMG-03.",
            "Catalog integration tests confirming reciprocity_admission maps to OWE-14 in admissions_catalog.",
            "Audit integration tests checking that OWE-14 is classified as NON_PERFECTED in tripartite_correspondence_audit.json."
        ],
        "missing_end_to_end_tests": [
            "End-to-end DAG validation tests confirming OWE-14 participates in full topological sort and hygiene checks.",
            "Bridge tracking end-to-end tests verifying all 15 OWED nodes are enumerated in audit summaries.",
            "Cross-facet correspondence tests matching OWE-14 prose statements with Recovery.lean theorem bindings."
        ],
        "missing_mutation_tests": [
            "Unearned promotion mutation tests setting OWE-14 bucket to DERIVED and verifying validator rejection.",
            "Admission catalog mutation tests deleting reciprocity_admission and checking failure.",
            "Status mutation tests changing OWE-14 status_detail from OPEN_PROOF_OBLIGATION to LEAN4_AND_PYTHON_VERIFIED."
        ]
    },
    "OWE-15": {
        "id": "OWE-15",
        "code": "OWS-CAPACITY-CONSERVATION-ADMISSION",
        "layer": "8_ONE_WAY_OF_SEEING_SEAM",
        "bucket": "OWED",
        "status_detail": "OPEN_PROOF_OBLIGATION",
        "title": "Capacity Conservation under Re-Presentation (Move 2) as a Priced Admission",
        "current_coverage": {
            "lean_theorems_count": 4,
            "python_checks": [
                "scripts/check_omega_codex_seam.py"
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 0,
            "outgoing_edge_count": 2
        },
        "missing_unit_tests": [
            "Unit tests verifying OWE-15 bucket, status_detail, and capacity_conservation_admission in derivation_dag.json.",
            "Comparison unit tests contrasting countCapacity violation against quadCapacity conservation.",
            "Documentation unit tests confirming 02_glossary.md and 05_dag_changes.md record Move 2 and its price."
        ],
        "missing_integration_tests": [
            "Integration tests verifying gates edges from OWE-15 to IMG-03 and IMG-04.",
            "Catalog integration tests confirming capacity_conservation_admission maps to OWE-15 in admissions_catalog.",
            "Audit integration tests checking that OWE-15 is classified as NON_PERFECTED in tripartite_correspondence_audit.json."
        ],
        "missing_end_to_end_tests": [
            "End-to-end DAG validation tests confirming OWE-15 passes schema, acyclicity, and hygiene checks.",
            "Tripartite audit end-to-end tests verifying OWE-15 is listed under Group 3.3 Open Bridge Obligations.",
            "Cross-facet correspondence tests matching OWE-15 prose descriptions with Recovery.lean and Bridge.lean."
        ],
        "missing_mutation_tests": [
            "Unearned promotion mutation tests setting OWE-15 bucket to DERIVED and verifying validator rejection.",
            "Admission catalog mutation tests mapping capacity_conservation_admission to a DERIVED node.",
            "Dangling reference mutation tests injecting unknown node IDs into OWE-15 statement."
        ]
    },
    "OWE-17": {
        "id": "OWE-17",
        "code": "OWS-SQRT2-HOMOGENEITY-ADMISSION",
        "layer": "8_ONE_WAY_OF_SEEING_SEAM",
        "bucket": "OWED",
        "status_detail": "OPEN_PROOF_OBLIGATION",
        "title": "sqrt 2-Homogeneity of a Readout on Pair Scalars as a Priced Admission",
        "current_coverage": {
            "lean_theorems_count": 3,
            "python_checks": [
                "scripts/check_omega_codex_seam.py"
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 0,
            "outgoing_edge_count": 1
        },
        "missing_unit_tests": [
            "Unit tests verifying OWE-17 bucket, status_detail, and sqrt2_homogeneity_admission in derivation_dag.json.",
            "Scalar homogeneity unit tests checking gQuad and gConj under multiplication by sqrt2 = (0, 1).",
            "Documentation unit tests confirming 02_glossary.md and 05_dag_changes.md record OWE-17."
        ],
        "missing_integration_tests": [
            "Integration tests verifying gates edge from OWE-17 to IMG-03.",
            "Catalog integration tests confirming sqrt2_homogeneity_admission maps to OWE-17.",
            "Audit integration tests checking that OWE-17 is classified as NON_PERFECTED in tripartite_correspondence_audit.json."
        ],
        "missing_end_to_end_tests": [
            "End-to-end DAG and claim hygiene validation confirming OWE-17 gates normalized comparison claims.",
            "Tripartite correspondence end-to-end tests verifying OWE-17 appears in open bridge obligation tables.",
            "Cross-facet correspondence tests matching Bridge.lean Sqrt2Homogeneous theorems with OWE-17."
        ],
        "missing_mutation_tests": [
            "Unearned promotion mutation tests setting OWE-17 bucket to DERIVED and verifying validator failure.",
            "Catalog removal mutation tests deleting sqrt2_homogeneity_admission.",
            "Claim hygiene mutation tests injecting forbidden words into OWE-17 statement and verifying rejection."
        ]
    }
}

for _shared in ("OWE-14", "OWE-15"):
    _OMEGA_CODEX_ADV1.pop(_shared, None)
    _OMEGA_CODEX_ADV2.pop(_shared, None)
ADV1_WDP_CRITIQUES.update(_OMEGA_CODEX_ADV1)
ADV2_WDP_NODES.update(_OMEGA_CODEX_ADV2)


# Legacy integration wave 1 (DER-87 through DER-94).
_LEGACY_WAVE1_ADV1 = {
    "DER-87": {
        "soundness": (
            "Verified across 13 Lean theorems in WitnessedDifference.IdentificationObstruction under propext only (9 axiom-free). Core-only rebuild of H3V7N5QF@e38945d Basic.lean; only_removal_restores takes a loop witness, and the not-Legal form carries only the double negation, because the source step needs excluded middle."
        ),
        "prose_vs_code": (
            "Node statement names the image-loop criterion, the merge criterion and loop persistence; the Lean module states these for Prop relations with DecidableEq T admitted for merge. The constructive restatement of only_removal_restores differs from the legacy wording and is recorded in the docstring."
        ),
        "boundaries_assumptions": (
            "Boundary conditions: merge u u (identity), relations with no pair between the merged ends, and fixtures on Fin 3 Bool tables only."
        ),
        "missing_unit": (
            "Unit: (1) Python enumeration of all irreflexive relations on Fin 3 checking the merge criterion; (2) Lean fixture with a loop present before merging."
        ),
        "missing_integration": (
            "Integration: Seam test connecting DER-02 merger_erases and TFQ-0537 irreflexive distinctness to DER-87."
        ),
        "missing_e2e": (
            "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_identification_obstruction_verification.json."
        ),
        "missing_mutation": (
            "Mutation: Replace mutants M3 and M7, which fail on an unbound hypothesis name, with mutants whose proofs still elaborate so the false statement itself is rejected."
        ),
    },
    "DER-88": {
        "soundness": (
            "Verified across 94 Lean theorems in WitnessedDifference.PairExcessCost under propext and Quot.sound, no Classical.choice. fewest_changes states task (reach a result from empty), class (finite Step sequences of the four change kinds) and cost (number of changes) for phi = n + sum|excess|."
        ),
        "prose_vs_code": (
            "Statements follow H3V7N5QF@e38945d lean4_core/Twentysecond; Same is taken as the plain-part definition (reading C-J1) and the bridge to WdpBatch4.Same22 is a lemma, not a second definition. Swap, Rename, Merge and Undo are not carried."
        ),
        "boundaries_assumptions": (
            "Boundary conditions: the empty state, states with zero terms, and the two-change return fixture where phi is below size. List.Perm quotient and reading C-inh are admissions."
        ),
        "missing_unit": (
            "Unit: (1) Python random walks over the four changes checking that phi moves by at most 1 per step; (2) Lean parity fixture on a three-term state."
        ),
        "missing_integration": (
            "Integration: Seam test checking that DER-70 aggregate potential agrees with DER-88 phi on states with one relation."
        ),
        "missing_e2e": (
            "End-to-End: Run scripts/check_pair_excess_counts.py and the receipt verification for WitnessedDifference.PairExcessCost in one pipeline."
        ),
        "missing_mutation": (
            "Mutation: Perturb the excess definition by one unit and verify fewest_changes fails to compile."
        ),
    },
    "DER-89": {
        "soundness": (
            "Verified across 17 Lean theorems in WitnessedDifference.LocalToGlobalConfluence; 12 generic theorems are axiom-free and 5 Fin 4 fixture theorems use propext. Newman's lemma is reached by Acc induction with termination and local confluence as hypotheses."
        ),
        "prose_vs_code": (
            "Statements follow 19L57G1@217130a InternalQuotienting.lean, generalized to Type u. external_minimizer_subsumption is a corollary of the selector fields and is labelled so."
        ),
        "boundaries_assumptions": (
            "Boundary conditions: non-terminating locally confluent step on Fin 4 (0<->1, 0->2, 1->3) that is not confluent; normal forms on terminating steps only."
        ),
        "missing_unit": (
            "Unit: (1) Python check of confluence on random finite terminating relations; (2) Lean fixture of a terminating non-locally-confluent step."
        ),
        "missing_integration": (
            "Integration: Seam test applying local_to_global_confluence to the DER-31 and DER-35 step relations."
        ),
        "missing_e2e": (
            "End-to-End: Receipt regeneration and DAG validation for docs/wdp_local_to_global_confluence_verification.json."
        ),
        "missing_mutation": (
            "Mutation: Replace mutants M1, M4, M6, M7 and M8, which fail on dropped hypothesis names, with mutants that elaborate and are rejected on the false statement."
        ),
    },
    "DER-90": {
        "soundness": (
            "Verified across 8 Lean theorems in WitnessedDifference.ApartnessSchemaPrices with no axioms. Cotransitivity of every observer apartness is equivalent to WLEM, stability to DNE, and locatedness implies WLEM; decidable observers are located."
        ),
        "prose_vs_code": (
            "Statements follow 19L57G1@217130a ContactBridge, PrimitiveCore and DiffInterface; pricing observers are rebuilt as Prop-view observers compared by Iff. The converse of the locatedness price is OPEN and recorded as prose only."
        ),
        "boundaries_assumptions": (
            "Boundary conditions: Bool observers (decided), oriented observers (cotransitivity fails by explicit witness), and the single-observer overlap with DER-86 id_readout_on_prop_isApart_iff_wem."
        ),
        "missing_unit": (
            "Unit: (1) Lean statement of the single-observer case derived from the schema-level theorem; (2) Python check of cotransitivity on all Bool observers of small carriers."
        ),
        "missing_integration": (
            "Integration: Seam test linking DER-86 identity-readout cotransitivity to the DER-90 schema result."
        ),
        "missing_e2e": (
            "End-to-End: Receipt regeneration and DAG validation for docs/wdp_apartness_schema_prices_verification.json."
        ),
        "missing_mutation": (
            "Mutation: Swap WLEM for LEM in the cotransitivity iff and verify the mutant is rejected."
        ),
    },
    "DER-91": {
        "soundness": (
            "Verified across 27 Lean theorems in WitnessedDifference.GeneralBoundaryCancellation, 18 under propext and 9 axiom-free; arithmetic avoids omega to keep Quot.sound out."
        ),
        "prose_vs_code": (
            "Statements follow 19L57G1@217130a BoundaryCancellation.lean and LadderGeneral.lean for list-encoded cells; d2_zero_general and d2_zero_dims_2_3_4 are not carried. The module does not discharge IMG-01."
        ),
        "boundaries_assumptions": (
            "Boundary conditions: signless and pseudo-cell countermodels decided by decide; sign convention and cell encoding are declared admissions."
        ),
        "missing_unit": (
            "Unit: (1) Python check of boundary-of-boundary cancellation on random ascending cells up to dimension 5; (2) Lean fixture in dimension 1."
        ),
        "missing_integration": (
            "Integration: Seam test connecting DER-13 and DER-30 boundary operators to DER-91 coefficients."
        ),
        "missing_e2e": (
            "End-to-End: Receipt regeneration and DAG validation for docs/wdp_general_boundary_cancellation_verification.json."
        ),
        "missing_mutation": (
            "Mutation: Drop the sign factor in coeffN and verify the cancellation theorem is rejected."
        ),
    },
    "DER-92": {
        "soundness": (
            "Verified across 10 Lean theorems in RequirementChannel under propext and Quot.sound. The replay iff covers every history from genesis; SuccessfulRequire names the guard because the Omega step is total."
        ),
        "prose_vs_code": (
            "Adapts 19L57G1@217130a EndogenousDemand.lean replay_reqs_iff_impose to InternalMetatheory.World; applyDelta_reqs has no counterpart and is not carried. The instance channel stays OPEN."
        ),
        "boundaries_assumptions": (
            "Boundary conditions: out-of-range, duplicate and diagonal require guards decided in failed_guard_leaves_reqs; bare occurrence without the guard is not sufficient."
        ),
        "missing_unit": (
            "Unit: (1) Python replay of random event lists checking reqs changes only on guarded require; (2) Lean fixture with an empty history."
        ),
        "missing_integration": (
            "Integration: Seam test connecting DER-16 sealed step to DER-92 replay over the audit suite [5] histories."
        ),
        "missing_e2e": (
            "End-to-End: Receipt regeneration and DAG validation for docs/requirement_channel_verification.json."
        ),
        "missing_mutation": (
            "Mutation: Remove the duplicate guard from SuccessfulRequire and verify the replay iff is rejected."
        ),
    },
    "DER-93": {
        "soundness": (
            "Verified across 12 Lean theorems in AdmissionAcyclicity, 4 under propext and 8 under propext and Quot.sound. Every native step keeps the regime or raises its weight, so admission cycles are identities and admitted instances are retained."
        ),
        "prose_vs_code": (
            "Statements follow 19L57G1@217130a sources (stepE_keep_or_grow, admission_cycle, no_admission_reversal) on the Regime4 carrier; the legacy Event kinds are listed in the docstring."
        ),
        "boundaries_assumptions": (
            "Boundary conditions: repeated newInst fixture and no_admission_reversal4 decided by decide; weight is the declared component sum."
        ),
        "missing_unit": (
            "Unit: (1) Python enumeration of short Regime4 traces checking weight monotonicity; (2) Lean fixture with an empty trace cycle."
        ),
        "missing_integration": (
            "Integration: Seam test connecting DER-06 and DER-18 replay to DER-93 acyclicity and the DER-33 extension."
        ),
        "missing_e2e": (
            "End-to-End: Receipt regeneration and DAG validation for docs/admission_acyclicity_verification.json."
        ),
        "missing_mutation": (
            "Mutation: Replace mutants M3 and M7, which fail on unknown identifiers, with mutants that elaborate and are rejected on the false statement."
        ),
    },
    "DER-94": {
        "soundness": (
            "Verified across 16 Lean theorems in WitnessedDifference.CabelloParity, 11 under propext and 5 axiom-free. The parity obstruction goes through double counting on one shared 18-ray, 9-context table."
        ),
        "prose_vs_code": (
            "Ray and context tables match 19L57G1@217130a; the H020 reconciliation map is decided in Lean. Cech and CHSH parts of the source are not carried."
        ),
        "boundaries_assumptions": (
            "Boundary conditions: a dropped context breaks the degree-two property and admits a valuation; the table is a supplied admission (cabello_table_supplied)."
        ),
        "missing_unit": (
            "Unit: (1) Python brute-force search over 0/1 valuations confirming no valid assignment; (2) Lean fixture checking orthogonality of one context numerically."
        ),
        "missing_integration": (
            "Integration: Seam test connecting TFQ-0596 natural-section reading to DER-94 contexts."
        ),
        "missing_e2e": (
            "End-to-End: Receipt regeneration and DAG validation for docs/wdp_cabello_parity_verification.json."
        ),
        "missing_mutation": (
            "Mutation: Duplicate one ray in a second context and verify cabello_valuation_obstruction is rejected."
        ),
    },
}
_LEGACY_WAVE1_ADV2 = {
    "DER-87": {
        "id": "DER-87",
        "code": "H3V-IDENTIFICATION-OBSTRUCTION-CRITERION",
        "layer": "1_MINIMAL_CHAIN_CORE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Identification Obstruction: Merged Ends, Surviving Loops, and Removal-Only Repair",
        "current_coverage": {
            "lean_theorems_count": 13,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_identification_obstruction_mutations.py"
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 3,
            "outgoing_edge_count": 0
        },
        "missing_unit_tests": [
            "Unit tests enumerating merges on all legal relations over Fin 3.",
            "Boundary unit tests for merge u u.",
            "Property unit tests checking loop persistence under random additions."
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-02 merger_erases.",
            "Receipt integration tests on docs/wdp_identification_obstruction_verification.json.",
            "Admission integration tests for S0_lean_core_host."
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against H3V7N5QF Basic.lean statements.",
            "Full mutation suite execution via tests/test_identification_obstruction_mutations.py."
        ],
        "missing_mutation_tests": [
            "Mutants that keep proofs elaborating so False statements are rejected.",
            "Lean theorem removal tests on WitnessedDifference.IdentificationObstruction.",
            "Fixture table perturbation tests."
        ]
    },
    "DER-88": {
        "id": "DER-88",
        "code": "WDP-SEED22-PAIR-EXCESS-EXACT-CHANGE-MINIMUM",
        "layer": "6_WDP_CANONICAL_REPLAY_AND_BRIDGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Seed-22 Pair-Level Exact Change Minimum n + Sum |excess| with Parity and Reachability Obstructions",
        "current_coverage": {
            "lean_theorems_count": 94,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_pair_excess_cost_mutations.py",
                "scripts/check_pair_excess_counts.py",
                "tests/test_pair_excess_counts.py"
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 6,
            "outgoing_edge_count": 0
        },
        "missing_unit_tests": [
            "Unit tests checking Step.phi_le on random states.",
            "Parity unit tests for phi.",
            "Bridge unit tests for same_iff_same22."
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-70 and DER-37.",
            "Receipt integration tests on docs/wdp_pair_excess_cost_verification.json.",
            "Integration tests running scripts/check_pair_excess_counts.py against Lean fixtures."
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against H3V7N5QF Twentysecond sources.",
            "Full mutation suite execution via tests/test_pair_excess_cost_mutations.py."
        ],
        "missing_mutation_tests": [
            "Excess definition perturbation tests.",
            "Lean theorem removal tests on WitnessedDifference.PairExcessCost.",
            "Seed-22 total perturbation tests in tests/test_pair_excess_counts.py."
        ]
    },
    "DER-89": {
        "id": "DER-89",
        "code": "WDP-LOCAL-TO-GLOBAL-CONFLUENCE-AND-NORMAL-FORM-QUOTIENT",
        "layer": "3_POST_SEAL_SEPARATION_AND_RETENTION",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Constructive Newman Lemma, Equivalence-Joinability Coincidence, and Normal-Form Quotient",
        "current_coverage": {
            "lean_theorems_count": 17,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_local_to_global_confluence_mutations.py"
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 4,
            "outgoing_edge_count": 0
        },
        "missing_unit_tests": [
            "Unit tests on random terminating relations.",
            "Boundary unit tests for empty relations.",
            "Normal-form uniqueness unit tests."
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-31 and DER-35.",
            "Receipt integration tests on docs/wdp_local_to_global_confluence_verification.json.",
            "Admission integration tests for M3_step_history_dynamics."
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against 19L57G1 InternalQuotienting.lean.",
            "Full mutation suite execution via tests/test_local_to_global_confluence_mutations.py."
        ],
        "missing_mutation_tests": [
            "Mutants that keep proofs elaborating so False statements are rejected.",
            "Lean theorem removal tests on WitnessedDifference.LocalToGlobalConfluence.",
            "Fixture step perturbation tests on Fin 4."
        ]
    },
    "DER-90": {
        "id": "DER-90",
        "code": "APARTNESS-SCHEMA-PRICES-WLEM-DNE",
        "layer": "2_SEAL_AND_ZERO_EQUIVALENCE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Apartness Schema Prices: Cotransitivity is WLEM, Stability is DNE, Locatedness Implies WLEM",
        "current_coverage": {
            "lean_theorems_count": 8,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_apartness_schema_prices_mutations.py"
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 3,
            "outgoing_edge_count": 0
        },
        "missing_unit_tests": [
            "Unit tests on Bool observers.",
            "Oriented-observer unit tests.",
            "Decidable-observer locatedness unit tests."
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-01 and DER-05.",
            "Receipt integration tests on docs/wdp_apartness_schema_prices_verification.json.",
            "Overlap integration tests against DER-86."
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against 19L57G1 ContactBridge sources.",
            "Full mutation suite execution via tests/test_apartness_schema_prices_mutations.py."
        ],
        "missing_mutation_tests": [
            "WLEM to LEM swap tests.",
            "Lean theorem removal tests on WitnessedDifference.ApartnessSchemaPrices.",
            "Observer definition perturbation tests."
        ]
    },
    "DER-91": {
        "id": "DER-91",
        "code": "GENERAL-SIGNED-BOUNDARY-CANCELLATION-LIST-CELLS",
        "layer": "4_LOCAL_GLOBAL_AND_L1_GEOMETRY",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Signed Boundary Cancellation on List Cells in Every Dimension, with Signless and Pseudo-Cell Countermodels",
        "current_coverage": {
            "lean_theorems_count": 27,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_general_boundary_cancellation_mutations.py"
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 4,
            "outgoing_edge_count": 1
        },
        "missing_unit_tests": [
            "Unit tests on random ascending cells.",
            "Dimension-one boundary unit tests.",
            "Sign helper unit tests."
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-13 and DER-30.",
            "Receipt integration tests on docs/wdp_general_boundary_cancellation_verification.json.",
            "Downstream integration tests toward IMG-01."
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against 19L57G1 BoundaryCancellation.lean.",
            "Full mutation suite execution via tests/test_general_boundary_cancellation_mutations.py."
        ],
        "missing_mutation_tests": [
            "Sign factor removal tests.",
            "Lean theorem removal tests on WitnessedDifference.GeneralBoundaryCancellation.",
            "Countermodel perturbation tests."
        ]
    },
    "DER-92": {
        "id": "DER-92",
        "code": "REQUIREMENT-CHANNEL-ON-INTERNAL-METATHEORY-WORLD",
        "layer": "5_INTERNAL_METATHEORY",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Requirement Channel: require Is the Unique Guarded Writer of World.reqs",
        "current_coverage": {
            "lean_theorems_count": 10,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_requirement_channel_mutations.py"
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 4,
            "outgoing_edge_count": 0
        },
        "missing_unit_tests": [
            "Unit tests replaying random event lists.",
            "Guard boundary unit tests.",
            "Empty-history unit tests."
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-16.",
            "Receipt integration tests on docs/requirement_channel_verification.json.",
            "Audit suite [5] integration tests."
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against 19L57G1 EndogenousDemand.lean.",
            "Full mutation suite execution via tests/test_requirement_channel_mutations.py."
        ],
        "missing_mutation_tests": [
            "Guard removal tests.",
            "Lean theorem removal tests on RequirementChannel.",
            "Event kind perturbation tests."
        ]
    },
    "DER-93": {
        "id": "DER-93",
        "code": "OMEGA-REGIME4-ADMISSION-ACYCLICITY",
        "layer": "5_INTERNAL_METATHEORY",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Regime4 Admission Acyclicity, Instance Retention, and No Encoded Two-Cycle",
        "current_coverage": {
            "lean_theorems_count": 12,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_admission_acyclicity_mutations.py"
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 4,
            "outgoing_edge_count": 1
        },
        "missing_unit_tests": [
            "Unit tests enumerating short Regime4 traces.",
            "Empty-trace cycle unit tests.",
            "Instance retention unit tests."
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-06 and DER-18.",
            "Receipt integration tests on docs/admission_acyclicity_verification.json.",
            "Downstream integration tests toward DER-33."
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against 19L57G1 sources.",
            "Full mutation suite execution via tests/test_admission_acyclicity_mutations.py."
        ],
        "missing_mutation_tests": [
            "Mutants that keep proofs elaborating so False statements are rejected.",
            "Lean theorem removal tests on AdmissionAcyclicity.",
            "Weight definition perturbation tests."
        ]
    },
    "DER-94": {
        "id": "DER-94",
        "code": "L57-CABELLO-18-RAY-PARITY-OBSTRUCTION",
        "layer": "3_FINITE_OBSTRUCTION_AND_GAUGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Cabello 18-Ray Parity Obstruction on One Shared Table",
        "current_coverage": {
            "lean_theorems_count": 16,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_cabello_parity_mutations.py"
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 2,
            "outgoing_edge_count": 1
        },
        "missing_unit_tests": [
            "Unit tests searching 0/1 valuations.",
            "Context orthogonality unit tests.",
            "Degree-two unit tests."
        ],
        "missing_integration_tests": [
            "Upstream integration tests from TFQ-0596.",
            "Receipt integration tests on docs/wdp_cabello_parity_verification.json.",
            "Downstream integration tests toward IMG-04."
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against atlas quantum.py tables.",
            "Full mutation suite execution via tests/test_cabello_parity_mutations.py."
        ],
        "missing_mutation_tests": [
            "Ray duplication tests.",
            "Lean theorem removal tests on WitnessedDifference.CabelloParity.",
            "Context table perturbation tests."
        ]
    },
}
ADV1_WDP_CRITIQUES.update(_LEGACY_WAVE1_ADV1)
ADV2_WDP_NODES.update(_LEGACY_WAVE1_ADV2)


# Legacy integration wave 2 (DER-95 through DER-113).
_LEGACY_WAVE2_ADV1 = {
    "DER-95": {
        "soundness": "Verified across 83 Lean theorems in WitnessedDifference.ObstructionReadings under propext and Quot.sound, no Classical.choice. The local-cause and outcome readings agree on loop-free states for all four kinds of change and differ on a decided state with a loop; the cost bounds are lower bounds over Reach17 sequences only and fail on ReachAll at oneLoop, with attainment carried at two targets. Independent review verdict SOUND; its low findings were fixed.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: States are lists (terms, asserted pairs) with an own keep-one-copy dedup in St.identify; the source uses finite sets from an external library. A state is a listing: two listings of the same sets are different states, and Step17.nodup states that changes keep listings free of repeats; Constructive restatement: hasXrx_iff_not_loopFree, m1_iff_m2_of_loopFree and Step17.loopFree_out are carried with no excluded middle (the source uses by_contra and double-negation elimination).",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host, M3_step_history_dynamics (Reach17, ReachAll), S5_additive_cost_target (cost = number of changes; costA, costB, addedCount additive), chosen carrier List Nat; a state is a listing. Not carried or left open: cost_lower_bound_A/B are lower bounds only; attainment for every loop-free well-formed target (fewest_changes17_A/B) is OWED. Attainment is carried at cleared and oneTerm only (cost_bound_attained); Base-step embedding not carried: Omega has no base Step on this carrier.",
        "missing_unit": "Unit: (1) Attainment of the cost bound for every loop-free well-formed target, which is OWED; (2) Python enumeration of Reach17 and ReachAll sequences of length up to 3 from givenA.",
        "missing_integration": "Integration: Seam test connecting DER-87 and TFQ-0537 and DER-09 and DER-70 and DER-18 to DER-95.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_obstruction_readings_verification.json.",
        "missing_mutation": "Mutation: Extend the 18 statement mutants in tests/test_obstruction_readings_mutations.py with mutants that drop each hypothesis of the main theorem in turn.",
    },
    "DER-96": {
        "soundness": "Verified across 28 Lean theorems in WitnessedDifference.ObstructionProtocolWitnesses under propext and Quot.sound, no Classical.choice. Both parts are statements about two specified step relations: the two-attempt minimum ranges over ReachRM sequences of every length from givenA with an empty list, and the guard bypass is one identification step of the imported Step from a state reached by guarded additions. Independent review verdict SOUND; its low findings were fixed.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: Refusal memory is stated on the carrier of WitnessedDifference.ObstructionReadings (imported): its St, four changes, LoopFree, HasXrx, givenA, oneLoop, Step17, Reach17, ReachAll. The source has its own list state whose identification keeps repeated pairs; StepRM is Prop-valued (the source's is Type-valued; no statement tells its constructors apart).",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host, M3_step_history_dynamics (ReachRM, ReachG, ReachGEdit), S4_retention_state_bit (a result carries its list of refused changes), M1_carrier_multiplicity (inherited with the atom-list carrier of DER-88). Not carried or left open: No minimum is claimed for the guard: 5 is the length of one witness sequence to pairState; Refusal memory is examined under one reading (every performed change empties the list); other readings of 'kept with that result' are not examined.",
        "missing_unit": "Unit: (1) Bridge between the PairExcessCost state type used for the guard and the source's multiplicity-function state, which is not stated; (2) Python enumeration of guarded sequences of length up to 5.",
        "missing_integration": "Integration: Seam test connecting DER-88 and DER-09 and DER-95 to DER-96.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_obstruction_protocol_witnesses_verification.json.",
        "missing_mutation": "Mutation: Extend the 18 statement mutants in tests/test_obstruction_protocol_witnesses_mutations.py with mutants that drop each hypothesis of the main theorem in turn.",
    },
    "DER-97": {
        "soundness": "Verified across 181 Lean theorems in WitnessedDifference.GaugeCostDistance under propext and Quot.sound, no Classical.choice. cost3_iff_min is an exact minimum: a lower bound for every sequence of the four declared kinds of change and attainment, with the least taken over every integer-valued shift; no equality with Phi_1 is stated and that carrier translation stays OWED. Independent review FIXABLE because half of the code lines matched the legacy text, then SOUND after the derivations were rewritten.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: Carrier is PairExcessCost.St (wave 1): St, Step, Reach, plain, excess, phi, gridSum and fewest_changes are imported, not repeated; St.swap, St.rename, Step.swap, Same.rename, Same3.rename, Step.not_same3, Step.cost3_odd, Step.cost3_le become swap, rename, step_swap, same_rename, same3_rename, step_not_same3, step_cost3_odd, step_cost3_le; step_cost3_le: the source hypothesis Cost3 G (phi G) is unused in the source derivation and is dropped. phi_cost_step_le is the statement c' <= c + 1 under G.WF and Cost3 G (phi G), both used; fewest_step_cost_le is kept in the Fewest form as its corollary, and its docstring says that Fewest G enters only through G.WF and Cost3 G (phi G), the no-pair part being unused.",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host (Lean 4.33 core; axioms propext and Quot.sound only), S5_additive_cost_target (cost = number of changes along a sequence), M1_carrier_multiplicity (assertions as atom lists counted with multiplicity), M3_step_history_dynamics (results compared through sequences of Step changes). Not carried or left open: OWED: carrier translation between the shift sum (unit weight over all ordered pairs of present terms, loops included, table not antisymmetric) and Phi_1 of TFQ-0003 on edge cochains. No equality is stated; the wave2 phrase 'L1 obstruction distance' is carried only as n + least shift sum; Not claimed: single-term raisings find the fewest with at most three terms (source paper and computation only).",
        "missing_unit": "Unit: (1) The carrier translation between the shift sum over ordered pairs and Phi_1 on edge cochains, which is OWED; (2) Python recomputation of the costs 12 and 6 of the two three-term fixtures and of the four-term fixture.",
        "missing_integration": "Integration: Seam test connecting DER-88 and DER-64 and DER-47 and TFQ-0391 to DER-97.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_gauge_cost_distance_verification.json.",
        "missing_mutation": "Mutation: Extend the 24 statement mutants in tests/test_gauge_cost_distance_mutations.py with mutants that drop each hypothesis of the main theorem in turn.",
    },
    "DER-98": {
        "soundness": "Verified across 19 Lean theorems in WitnessedDifference.TriangleBlindness under propext and Quot.sound, no Classical.choice. blind_three_iff covers all ordered triples and cone_decides holds for every n and c without the legacy bound c < n. Independent review verdict SOUND; its low findings were fixed.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: Legacy St/Same3 states replaced by integer tables Nat->Nat->Int; Nothing is defined by the criterion of the source same3_nothing_iff (loops, two-way sums, sums around all triples zero); the source lemma itself is not carried, the gradient form is; blind_three_iff quantifies over all ordered triples of three different terms (Blind 3 e), the source compared only the two orientations of (0,1,2).",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host, chosen carrier: Nat terms below n, Int entries, chosen readout: loops, two-way sums, sums around triples, Nothing defined by criterion (source equivalence same3_nothing_iff not carried). Not carried or left open: Legacy Same3 sameness, filled triples and Told are not carried; Four-term converse not carried (paper only).",
        "missing_unit": "Unit: (1) Lean statement that every Int table on n terms arises as the excess of a legacy assertion list, which is argued by counting and not compiled; (2) Python enumeration of blind tables on 3 and 4 terms.",
        "missing_integration": "Integration: Seam test connecting DER-47 and DER-71 to DER-98.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_triangle_blindness_verification.json.",
        "missing_mutation": "Mutation: Extend the 10 statement mutants in tests/test_triangle_blindness_mutations.py with mutants that drop each hypothesis of the main theorem in turn.",
    },
    "DER-99": {
        "soundness": "Verified across 39 Lean theorems in WitnessedDifference.TwoRelationChangeCost under propext and Quot.sound, no Classical.choice. fewest_changes_size is a lower bound over every sequence of the four changes with the target reached exactly, and the restricted step class has the same minimum (part_minimum_same_with_and_without_restriction). Independent review verdict FIXABLE for one mislabelled fixture, since renamed.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: Carrier is PairExcessCost.St (atom list, exact list equality), not NDSt (Finset terms, multiplicity maps); Parity and size step need no well-formedness hypothesis on the list carrier.",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host, S5_additive_cost_target (cost = number of changes), M1_carrier_multiplicity (atom lists), M3_step_history_dynamics (sequences of changes). Not carried or left open: Eighth seed with two given names (costA8_eq, reach8_iff_r, givenA4/givenB4) not carried; Relation exchange (swap) and Reach9.proj, ofR embeddings not carried; additivity stated for both q instead.",
        "missing_unit": "Unit: (1) Constructor-by-constructor comparison of StepOn (isOn q) on q-only states with the seventh seed step relation, which was checked informally only; (2) Python enumeration of shortest change sequences for small two-relation states.",
        "missing_integration": "Integration: Seam test connecting DER-88 and DER-70 to DER-99.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_two_relation_change_cost_verification.json.",
        "missing_mutation": "Mutation: Extend the 16 statement mutants in tests/test_two_relation_change_cost_mutations.py with mutants that drop each hypothesis of the main theorem in turn.",
    },
    "DER-100": {
        "soundness": "Verified across 45 Lean theorems in LocalStrategyCapacity under propext and Quot.sound, no Classical.choice. The exclusion is for one declared class (radius-d window-local views with one finite alphabet for all chain lengths) and is stated as failure to clear from the threshold k^(2d+1)+2d+2 on; exactness of the threshold is carried at radius 0 and at one radius-one instance only. Independent review verdict SOUND; its low findings were fixed.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: Pigeonhole: source pigeonhole (B + 1 indices into B values, unordered pair) becomes collision_of_lt for any M < N with p < q, derived from Omega's pigeonhole_inj_le; collision_forced_iff adds exactness. nodup_length_le is not derived again; Locality: source ViewLocal asks v i = g (colourBall colour i d) at every index. With the truncated ball all indices i <= d share one window, so for d >= 2 every such view has v 1 = v 2 and the source exclusion holds with the finite-alphabet hypothesis idle (all_index_locality_collapses). ViewLocal here takes the chain length and asks for the factorisation on the deep interior only; the class is larger and the exclusion stated here implies the source one.",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host, M2_indexed_context_family and M3_step_history_dynamics (through reflState and profile1; enter in BaseObstructed, structuralColour, window_on_chain), Chosen carrier: chain indices in Nat, stage carrier {0, ..., n}; colours in Nat; strategy views in Nat (capacity_bound allows any view type), Chosen readout: equality of profile1 (reflState n) as the inherited obstruction; window ball i d with truncated subtraction. Not carried or left open: OWE-07 and OWE-13 stay OWED. The node excludes one declared class (radius-d window-local, one finite alphabet for all chain lengths); strategies with a growing or unbounded alphabet and views that are not window-local are outside it and are not excluded; Exactness of the threshold k ^ (2 * d + 1) + 2 * d + 2 is shown only at radius 0 (every k >= 1) and for k = 2 at radius 1 (view form, n = 11) and radius 2 (a member of the strategy class clearing exactly n < 38). No matching construction at other k and d.",
        "missing_unit": "Unit: (1) Matching construction at general k and d showing the threshold is attained, which is not carried; (2) Python enumeration of window-local strategies for small k, d and n.",
        "missing_integration": "Integration: Seam test connecting DER-26 and DER-23 to DER-100.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/local_strategy_capacity_verification.json.",
        "missing_mutation": "Mutation: Extend the 20 statement mutants in tests/test_local_strategy_capacity_mutations.py with mutants that drop each hypothesis of the main theorem in turn.",
    },
    "DER-101": {
        "soundness": "Verified across 60 Lean theorems in WitnessedDifference.FamilyKnowledge under propext and Quot.sound, no Classical.choice. exceeds_minimum states the lower bound (at least 2 members and at least 3 distinct data) over every nonempty exceeding instance and both bounds are attained together; knows_iff_classRep ties Knows to the legacy factoring form. Independent review FIXABLE for undisclosed closeness to the legacy text, then SOUND after the proofs were rewritten.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: Knows defined by determination on SigEq (legacy: FactorsOn D (pQ D Q) q); knows_iff_factorsOn links the two with a local FactorsOn and a choice-free lookup; information is a local deduplicated signature count (legacy: sealed classCount).",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host, DecidableEq on signatures (List Nat), chosen carrier List Nat, presentations Nat -> Nat, chosen cost measure: class count, not bits. Not carried or left open: demurred-claim result (Policy.demurred, respond) not carried; Chain.lean stationary-chain and truth results not carried; chain corollary of DER-34 pigeonhole not restated.",
        "missing_unit": "Unit: (1) Lean statement of the legacy demurred_known result, which is not carried; (2) Python enumeration of exceeding instances over three data.",
        "missing_integration": "Integration: Seam test connecting DER-43 and DER-24 and DER-34 to DER-101.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_family_knowledge_verification.json.",
        "missing_mutation": "Mutation: Extend the 13 statement mutants in tests/test_family_knowledge_mutations.py with mutants that drop each hypothesis of the main theorem in turn.",
    },
    "DER-102": {
        "soundness": "Verified across 24 Lean theorems in WitnessedDifference.PointedInitiality under propext and Quot.sound, no Classical.choice. d2_initial gives existence and uniqueness of a point- and relation-preserving map into every object with no irreflexivity; targets have carriers in Type only. Independent review verdict SOUND; its low findings were fixed.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: PtdRel/Hom/Initial redefined standalone; no PrimDiff import; D2 and S2 defined locally; bigObj n replaced by wideObj (n+1) (same carrier Fin (n+3)); larger_not_initial is stated for it.",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host, Named object signature: carrier, relation, two points, one asserted edge; morphisms preserve points and relation, Named carriers: Bool for d2 and s2, Fin (n+2) for wideObj n. Not carried or left open: Not carried: faithful-presentation category of bigObj3, d2_initial_irrefl, s2_initial_sym, d2Swap_initial, two_initials_not_identical, catsFindings registry; TorsorAndOperations.D2_initial_pointed is not reused or imported; the relationship is documented only.",
        "missing_unit": "Unit: (1) Restatement of d2_initial for carriers in Type u; (2) Lean fixture for the legacy faithful-presentation category, which is not carried.",
        "missing_integration": "Integration: Seam test connecting DER-02 to DER-102.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_pointed_initiality_verification.json.",
        "missing_mutation": "Mutation: Extend the 12 statement mutants in tests/test_pointed_initiality_mutations.py with mutants that drop each hypothesis of the main theorem in turn.",
    },
    "DER-103": {
        "soundness": "Verified across 146 Lean theorems in WitnessedDifference.NineReadings under propext, no Classical.choice. The 72 off-diagonal cells are checked cell by cell through cell_sound with tally 17 implications, 51 countermodels and 4 cells left OPEN; the four implications into Bl are not settled here. Independent review FIXABLE for the wording of the OPEN cells, since reworded.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: Carriers Fin 1, Fin 2, Fin 3 replace Unit, Bool, Fin 3; String table matrixCells and string constants open_cell_* replaced by Reading/kind/CellSpec/cell_sound/kind_tally; OPEN cells carry the located-of-decidable statement instead of a string.",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host, Setting signature, chosen finite carriers Fin 1, Fin 2, Fin 3, locatedness is separate data (conjunct of Bl). Not carried or left open: Four cells A->Bl, Bs->Bl, Bc->Bl, F->Bl are OPEN: no decidable countermodel exists; no countermodel can be exhibited in Lean since each implication holds under excluded middle; status in core logic without excluded middle is not settled by this module; No theorem states a minimum carrier size over all settings.",
        "missing_unit": "Unit: (1) Checked agreement statement between the local readings and PointedRelation, PrimitiveAdmissionFloor and PrimitiveDifference, where agreement is by inspection only; (2) Python enumeration of the 51 countermodel tables.",
        "missing_integration": "Integration: Seam test connecting DER-01 and TFQ-0537 and DER-90 to DER-103.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_nine_readings_verification.json.",
        "missing_mutation": "Mutation: Extend the 12 statement mutants in tests/test_nine_readings_mutations.py with mutants that drop each hypothesis of the main theorem in turn.",
    },
    "DER-104": {
        "soundness": "Verified across 19 Lean theorems in RuleCoverageBlindness under propext and Quot.sound, no Classical.choice. rule_separation_converse_false negates the converse of the imported separableWithRules_implies_separable4 on a regime built by the normal update steps; the 16 Bool readings fall into four behaviour classes of size 4. Independent review verdict SOUND; its low findings were fixed.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: Regime-level statements have no legacy counterpart; legacy is Bool-only; 16 readings are the truth tables reading4 (reading4_complete), enumerated as tables; the count states 4 behaviours each with 4 preimages covering all 16 tables (the earlier vacuous membership conjunct was removed).",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host, chosen readout (coverage, admission) with sealedDerivable = ||, admission-only reading supplied as Bool reader, chosen carrier coveredRegime. Not carried or left open: No characterisation of all separable4-but-not-rule-separated triples; only full-coverage sufficiency and one countermodel.",
        "missing_unit": "Unit: (1) Characterisation of the regimes where the converse holds, which is left open; (2) Python enumeration of the 16 truth tables and their behaviour classes.",
        "missing_integration": "Integration: Seam test connecting DER-06 and DER-07 to DER-104.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/rule_coverage_blindness_verification.json.",
        "missing_mutation": "Mutation: Extend the 10 statement mutants in tests/test_rule_coverage_blindness_mutations.py with mutants that drop each hypothesis of the main theorem in turn.",
    },
    "DER-105": {
        "soundness": "Verified across 63 Lean theorems in Regime4Renaming under propext and Quot.sound, no Classical.choice. Collapse and separability are carried along any Iso4 for data below r.data and along bijective datum and form renamings; only the response half of the legacy step transport is carried. Independent review FIXABLE for status labels, since corrected.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: Iso.symm, Iso.trans, collapsed_transport become iso4Symm, iso4Trans, collapsed4_iso4 (functions, not dot-notation, since Iso4 is in MinimalSeparation's namespace); Regime4 has no rules field; Collapse transport theorems carry no ordered-requirements hypothesis (collapse never reads reqs); relabel4Iso keeps it and two fixtures show it is needed.",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host, chosen carrier: Regime4 over Nat, chosen renaming type Ren4 n (bijection of Nat keeping [0,n)), chosen selection policy leastCollapsedPair4 for the fixture. Not carried or left open: Imposition half of TransStep not carried; No countermodel that the range fields of Ren4 are necessary.",
        "missing_unit": "Unit: (1) Lean statement of step transport for a step that inserts a pair into the requirement store, which Regime4 does not have; (2) fixture deciding whether the range-keeping fields of Ren4 are needed.",
        "missing_integration": "Integration: Seam test connecting DER-06 to DER-105.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/regime4_renaming_verification.json.",
        "missing_mutation": "Mutation: Extend the 12 statement mutants in tests/test_regime4_renaming_mutations.py with mutants that drop each hypothesis of the main theorem in turn.",
    },
    "DER-106": {
        "soundness": "Verified across 112 Lean theorems in WitnessedDifference.RungIso under propext and Quot.sound, no Classical.choice. Iso is a supplied datum of four maps with fifteen conditions and none is constructed from two regimes; count transport needs Clean, with decided countermodels for each dropped condition, and whether a stake condition weaker than Uniform suffices stays OPEN. Independent review verdict SOUND; its low findings were fixed.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: Carrier is Omega's WdpBatch9.RungRegime with stepRung/replayRung; the source restates a sealed kernel in each package; Iso range conditions read d < r.data and f < r.forms.length; the source writes d in List.range r.data.",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host, M2_indexed_context_family (RungCtx contexts; wfCtx selects those a regime reads), M3_step_history_dynamics (stepRung, replayRung; sections 7 and 8 only), chosen carrier WdpBatch9.RungRegime (Nat-indexed data and forms, List components). Not carried or left open: NOT_CARRIED: exhausted_step_keep, distinguishes_step_keep and the four begin/end exhibits (ExhaustStep.lean); fresh_form_exhausted, no_exhausted_at_genesis, exhaustion_at_one (Exhaust.lean), which leaves L57-research-20/exhausted-sources carried in part (PLAUSIBLE); NOT_CARRIED: the relabelling action and canonical-key soundness of IsoCanon.lean; counts_not_of_class (already in WdpBatch11.rung6_succession_element_count_and_countermodels).",
        "missing_unit": "Unit: (1) Lean statement that Dupfree and WdpBatch11.isCleanRegimeBool agree, which is not stated; (2) Python search for an Iso between two small regimes, since existence of an Iso is decided nowhere.",
        "missing_integration": "Integration: Seam test connecting DER-50 and DER-72 and DER-73 and DER-06 to DER-106.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_rung_iso_verification.json.",
        "missing_mutation": "Mutation: Extend the 13 statement mutants in tests/test_rung_iso_mutations.py with mutants that drop each hypothesis of the main theorem in turn.",
    },
    "DER-107": {
        "soundness": "Verified across 41 Lean theorems in WitnessedDifference.DiscreteNoetherLadder under propext and Quot.sound, no Classical.choice. charge_const needs both invariance and stationarity, each shown by a decided countermodel that violates only that premise; the smooth tier is not carried and stays OPEN. Independent review FIXABLE because the first version was too close to the legacy text, then SOUND after a rewrite.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: Rework after verifier copy finding: own layout and proofs; charge_step keeps the legacy proof. About a third of distinct code lines still coincide with the legacy files (34 percent of distinct lines, 30 percent leaving out lines under 15 characters); the header says so. No linter suppression in the file; Variation is encoded by tangent-per-edge (edgeDual/varAction) with generic sumTo_two, instead of the legacy dual history vary/actionD.",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host, chosen carrier Int x Int with Expr polynomials in four slots, chosen weights central c / aniso and generators rot / shift. Not carried or left open: Smooth tier OPEN; Legacy passage_conserved_blind (PState) not carried.",
        "missing_unit": "Unit: (1) Independent re-derivation of the integer polynomial normalisation lemmas used by the central-weight instance; (2) Python recomputation of the charge along the countermodel histories.",
        "missing_integration": "Integration: Seam test connecting OWE-01 to DER-107.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_discrete_noether_ladder_verification.json.",
        "missing_mutation": "Mutation: Extend the 15 statement mutants in tests/test_discrete_noether_ladder_mutations.py with mutants that drop each hypothesis of the main theorem in turn.",
    },
    "DER-108": {
        "soundness": "Verified across 12 Lean theorems in WitnessedDifference.DiagonalFlip under propext and Quot.sound, no Classical.choice. no_onto_family is stated over any index and value sorts for any fixed-point-free flip; the instance claims are locally restated propositions derived from the generic lemma, and the two existing Omega theorems are not rewritten to import it. Independent review FIXABLE for universe levels, since generalised.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: seq_uncountable stated as a negation of surjectivity rather than an existential d; symmetric content; Bool instance self_hosting_shape duplicates the shape of GaussianIntQuantumReadout.self_hosting_diagonal_obstruction locally, derived from the generic lemma, without importing it.",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host, fixed-point-free flip as hypothesis (supplied by not, flipFin), chosen condition 2 <= c for Fin c. Not carried or left open: Common lemma covering obstruction_under_irrefl and seq_uncountable stays OPEN; Share-bridge to PrimDiff binders stays OPEN.",
        "missing_unit": "Unit: (1) Refactor test importing this module from InternalMetatheory or GaussianIntQuantumReadout to tie the restated propositions to the existing theorems; (2) Lean statement of a common lemma covering obstruction_under_irrefl and seq_uncountable, which is open.",
        "missing_integration": "Integration: Seam test connecting DER-17 to DER-108.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_diagonal_flip_verification.json.",
        "missing_mutation": "Mutation: Extend the 11 statement mutants in tests/test_diagonal_flip_mutations.py with mutants that drop each hypothesis of the main theorem in turn.",
    },
    "DER-109": {
        "soundness": "Verified across 35 Lean theorems in WitnessedDifference.ObserverRedundancy under propext and Quot.sound, no Classical.choice. robust_iff and deletion_robust_iff state the threshold k+1 with task, comparison class and cost named; the module follows the legacy declarations closely and its header says so. Independent review verdict SOUND; its low findings were fixed.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: Knows defined by determination on D (legacy: FactorsOn of joint presentation pQ); knows_iff_factors ties it to factoring with an explicit list-search map; Local SigEq/Knows/Pres replace the Compression and ResearchTwoTheorems imports.",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host, chosen carrier List Nat, presentations Nat -> Nat, seats are list positions, duplicates count twice (independent-failure assumption), chosen readout: Knows as determination. Not carried or left open: Legacy knows_family_iff_joint, seat_corruption_iff, target_member_preserves, ballot compression not carried; No cost model beyond seat count; no correlated failures.",
        "missing_unit": "Unit: (1) Cross-module equivalence between this module's Knows and FamilyKnowledge.Knows; (2) Python enumeration of Repl k and Del k families on four data.",
        "missing_integration": "Integration: Seam test connecting DER-43 and DER-59 and TFQ-0553 to DER-109.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_observer_redundancy_verification.json.",
        "missing_mutation": "Mutation: Extend the 11 statement mutants in tests/test_observer_redundancy_mutations.py with mutants that drop each hypothesis of the main theorem in turn.",
    },
    "DER-110": {
        "soundness": "Verified across 26 Lean theorems in WitnessedDifference.ObserverVisibility under propext and Quot.sound, no Classical.choice. jobs_le_mass is the supplied contract field summed over the list, with non_contractive_breaks_passivity as the decided fixture where J exceeds I; allGreen_iff_joint_kernel is a reformulation. Independent review verdict SOUND; its low findings were fixed.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: allGreen is over watcher list x element list, not recursive over pairs; no_recovery_modulus quantifies over all f with J computed, no f 0 = 0 hypothesis.",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host, contraction bound LinCon.contract supplied field (contraction_bound_supplied), Nat-valued gauge supplied (nat_valued_gauge), chosen carrier Int x Int, l1 gauge, first-coordinate readout, chosen edge list (no DAG catalog keys). Not carried or left open: soundness iff im(D) cap product of kernels = 0 (legacy OV5) not carried; OPEN; dual-coefficient bound (OV8) and path coboundary (OV6) not carried.",
        "missing_unit": "Unit: (1) Comparison with the atlas counterparts, which was limited to declaration names; (2) Python recomputation of the three-patch witness and the scaled family.",
        "missing_integration": "Integration: Seam test connecting DER-43 and DER-51 to DER-110.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_observer_visibility_verification.json.",
        "missing_mutation": "Mutation: Extend the 14 statement mutants in tests/test_observer_visibility_mutations.py with mutants that drop each hypothesis of the main theorem in turn.",
    },
    "DER-111": {
        "soundness": "Verified across 28 Lean theorems in WitnessedDifference.PhaseMultiplicity under propext and Quot.sound, no Classical.choice. multiplicity_bound is an upper bound over every reversal-invariant integer readout and every index list, attained by rep; orbit_count states the N/2+1 orbit count in one statement. Standalone node with no amplitude bridge reading. Independent review FIXABLE because the proofs were too close to the legacy text, then SOUND after a rewrite.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: three_needs_four: Realizable N 3 <-> 4 <= N for every N (source: instances N=2,3,4; no 0<N hypothesis); realizable_iff and signs_iff drop the source hypothesis 1 <= k (hold at k=0); 0<N kept in realizable_iff (needed at k=1).",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host, chosen carrier: Nat indices with reversal (N-j)%N, chosen readout class: Nat->Int invariant below N, chosen cost measure: order N / number k. Not carried or left open: Gauss.lean polarization/separates_iff_cross/fiber_necessary not carried (outside S31 spec results); injectivity of Re on orbit representatives for general N not carried.",
        "missing_unit": "Unit: (1) Injectivity of the real part on orbit representatives for general N, which is not carried; (2) Python enumeration of Realizable N k for N up to 8.",
        "missing_integration": "Integration: Seam test connecting DER-62 to DER-111.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_phase_multiplicity_verification.json.",
        "missing_mutation": "Mutation: Extend the 11 statement mutants in tests/test_phase_multiplicity_mutations.py with mutants that drop each hypothesis of the main theorem in turn.",
    },
    "DER-112": {
        "soundness": "Verified across 25 Lean theorems in HornSoundnessTransfer under propext, no Classical.choice. The transfer characterisation is an iff with HasFalsumClause for every clause set, with DecidableEq named as an admission where used and the converse without it left OPEN. Independent review FIXABLE twice (closeness to the legacy text, then a doubled namespace), both fixed.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: Reworked rather than copied: legacy stepping-stone lemmas (atom head on full, non-falsum on Unit, falsum clause, pure non-falsum on full, reflexive-point lemmas) are merged into diagonal_atoms, head_true_on_full, full_models_of_no_falsum and the generalised xx_clause_holds_iff; proof scripts are new; identity atom constructor renamed ident; Transfers is a separate definition; its equivalence with entailing irreflexivity is carried by irrefl_witness_ne (legacy DUPLICATE kept as a bridge).",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host, two-variable Horn grammar (chosen), identity atom x = y as optional primitive, carriers in Type 0. Not carried or left open: Converse of the above-point identification without DecidableEq is neither carried nor refuted (no countermodel constructible in core); Legacy finite sweep table over carriers 1..4 not carried.",
        "missing_unit": "Unit: (1) The converse of the above-point identification without DecidableEq, which is neither carried nor refuted; (2) Python sweep of clause sets over carriers 1 to 4, which the legacy has and this module does not.",
        "missing_integration": "Integration: Seam test connecting DER-01 to DER-112.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/horn_soundness_transfer_verification.json.",
        "missing_mutation": "Mutation: Extend the 15 statement mutants in tests/test_horn_soundness_transfer_mutations.py with mutants that drop each hypothesis of the main theorem in turn.",
    },
    "DER-113": {
        "soundness": "Verified across 17 Lean theorems in WitnessedDifference.FiniteCommutatorTrace under propext and Quot.sound, no Classical.choice. no_ccr holds for every n >= 1 and every c != 0 over Int matrices with both hypotheses used, and IsCCR is the full entrywise matrix equation on the index range; finite-dimensional case only. Independent review verdict SOUND; its low findings were fixed.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: Sum is lsum over any list with pointwise-equality hypothesis; scalarId defines c I_n directly instead of scalarMul c identity; obstruction stated entrywise (IsCCR) so no equality of functions is used; n >= 1 and c != 0 are explicit hypotheses with negative fixtures.",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host, Int entries only (no field), sums via List.finRange / lsum (chosen readout). Not carried or left open: Python ch05_quantum_carriers.py:commutator_trace_obstruction still hardcodes Tr[A,B] = 0; not edited; Infinite-dimensional and field-valued cases not carried.",
        "missing_unit": "Unit: (1) Python recomputation of the 2x2 product, trace and commutator fixtures; (2) field-valued or infinite-dimensional cases, which are outside this module.",
        "missing_integration": "Integration: Seam test connecting OWE-01 to DER-113.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_finite_commutator_trace_verification.json.",
        "missing_mutation": "Mutation: Extend the 9 statement mutants in tests/test_finite_commutator_trace_mutations.py with mutants that drop each hypothesis of the main theorem in turn.",
    },
}
_LEGACY_WAVE2_ADV2 = {
    "DER-95": {
        "id": "DER-95",
        "code": "H3V-OBSTRUCTION-READINGS-M1-M2-REFUSE-PERFORM-RENAME-COST",
        "layer": "3_POST_SEAL_SEPARATION_AND_RETENTION",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Obstruction Readings on a Named One-Relation Change System: Local Cause vs Outcome, Refuse vs Perform, Injective Renaming, and Two Cost Measures",
        "current_coverage": {
            "lean_theorems_count": 83,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_obstruction_readings_mutations.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 8,
            "outgoing_edge_count": 2,
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of ObstructionReadings in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-87 and TFQ-0537 and DER-09 and DER-70 and DER-18.",
            "Receipt integration tests on docs/wdp_obstruction_readings_verification.json.",
            "Downstream integration tests toward IMG-09 and DER-96.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_obstruction_readings_mutations.py.",
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of ObstructionReadings.",
            "Lean theorem removal tests on WitnessedDifference.ObstructionReadings.",
            "Fixture table perturbation tests.",
        ],
    },
    "DER-96": {
        "id": "DER-96",
        "code": "H3V-OBSTRUCTION-PROTOCOL-WITNESSES-REFUSAL-MEMORY-GUARD-BYPASS",
        "layer": "3_POST_SEAL_SEPARATION_AND_RETENTION",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Refusal Memory and Cross-Relation Guard: Two Obstruction Protocols and What Each Does Not Keep Out",
        "current_coverage": {
            "lean_theorems_count": 28,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_obstruction_protocol_witnesses_mutations.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 6,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of ObstructionProtocolWitnesses in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-88 and DER-09 and DER-95.",
            "Receipt integration tests on docs/wdp_obstruction_protocol_witnesses_verification.json.",
            "Admission integration tests for S0_lean_core_host.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_obstruction_protocol_witnesses_mutations.py.",
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of ObstructionProtocolWitnesses.",
            "Lean theorem removal tests on WitnessedDifference.ObstructionProtocolWitnesses.",
            "Fixture table perturbation tests.",
        ],
    },
    "DER-97": {
        "id": "DER-97",
        "code": "H3V-SEED23-COST-N-PLUS-LEAST-SHIFT-SUM",
        "layer": "6_WDP_CANONICAL_REPLAY_AND_BRIDGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Seed-23 Exact Change Minimum n + Least Shift Sum over Ordered Pairs, Generated Gradient Sameness, Parity, Fewest-State Criteria, and Seed-22 Exchange and Rewriting",
        "current_coverage": {
            "lean_theorems_count": 181,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_gauge_cost_distance_mutations.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 7,
            "outgoing_edge_count": 1,
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of GaugeCostDistance in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-88 and DER-64 and DER-47 and TFQ-0391.",
            "Receipt integration tests on docs/wdp_gauge_cost_distance_verification.json.",
            "Downstream integration tests toward TFQ-0003.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_gauge_cost_distance_mutations.py.",
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of GaugeCostDistance.",
            "Lean theorem removal tests on WitnessedDifference.GaugeCostDistance.",
            "Fixture table perturbation tests.",
        ],
    },
    "DER-98": {
        "id": "DER-98",
        "code": "H3V-TRIANGLE-BLINDNESS-AND-CONE-DECIDING-SETS",
        "layer": "3_FINITE_OBSTRUCTION_AND_GAUGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Triangle Blindness of Integer Tables and Cone Deciding Sets",
        "current_coverage": {
            "lean_theorems_count": 19,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_triangle_blindness_mutations.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 3,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of TriangleBlindness in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-47 and DER-71.",
            "Receipt integration tests on docs/wdp_triangle_blindness_verification.json.",
            "Admission integration tests for S0_lean_core_host.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_triangle_blindness_mutations.py.",
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of TriangleBlindness.",
            "Lean theorem removal tests on WitnessedDifference.TriangleBlindness.",
            "Fixture table perturbation tests.",
        ],
    },
    "DER-99": {
        "id": "DER-99",
        "code": "H3V-TWO-RELATION-CHANGE-COST-EQUALS-SIZE",
        "layer": "6_WDP_CANONICAL_REPLAY_AND_BRIDGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Two-Relation Exact Change Minimum Equals Size, Parity Alternation, Cost Additivity over Parts and Part-Decided Reachability",
        "current_coverage": {
            "lean_theorems_count": 39,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_two_relation_change_cost_mutations.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 5,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of TwoRelationChangeCost in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-88 and DER-70.",
            "Receipt integration tests on docs/wdp_two_relation_change_cost_verification.json.",
            "Admission integration tests for S0_lean_core_host.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_two_relation_change_cost_mutations.py.",
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of TwoRelationChangeCost.",
            "Lean theorem removal tests on WitnessedDifference.TwoRelationChangeCost.",
            "Fixture table perturbation tests.",
        ],
    },
    "DER-100": {
        "id": "DER-100",
        "code": "L57-COLOURED-WINDOW-CAPACITY-AND-FINITE-LOCAL-STRATEGY-CLASS-EXCLUSION",
        "layer": "3_POST_SEAL_SEPARATION_AND_RETENTION",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Coloured Radius-d Window Capacity Bound, Finite-Alphabet Local Strategy Class Exclusion and 2^w Signature Capacity (N21-N22)",
        "current_coverage": {
            "lean_theorems_count": 45,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_local_strategy_capacity_mutations.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 4,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of LocalStrategyCapacity in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-26 and DER-23.",
            "Receipt integration tests on docs/local_strategy_capacity_verification.json.",
            "Admission integration tests for S0_lean_core_host.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_local_strategy_capacity_mutations.py.",
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of LocalStrategyCapacity.",
            "Lean theorem removal tests on LocalStrategyCapacity.",
            "Fixture table perturbation tests.",
        ],
    },
    "DER-101": {
        "id": "DER-101",
        "code": "L57-FAMILY-KNOWLEDGE-EXCEEDS-CORRESPONDENCE-BALLOT",
        "layer": "3_POST_SEAL_SEPARATION_AND_RETENTION",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Family Knowledge: Exact Exceeding Condition, Minimal Counts, Correspondence, Aggregation Loss and Ballot Compression",
        "current_coverage": {
            "lean_theorems_count": 60,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_family_knowledge_mutations.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 4,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of FamilyKnowledge in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-43 and DER-24 and DER-34.",
            "Receipt integration tests on docs/wdp_family_knowledge_verification.json.",
            "Admission integration tests for S0_lean_core_host.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_family_knowledge_mutations.py.",
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of FamilyKnowledge.",
            "Lean theorem removal tests on WitnessedDifference.FamilyKnowledge.",
            "Fixture table perturbation tests.",
        ],
    },
    "DER-102": {
        "id": "DER-102",
        "code": "L57-POINTED-INITIALITY-UNIQUE-MAPS-FROM-D2",
        "layer": "1_PRE_SEAL_MARK_AND_TORSOR",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Pointed Initiality: Unique Maps from the Oriented Two-Point Witness",
        "current_coverage": {
            "lean_theorems_count": 24,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_pointed_initiality_mutations.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 2,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of PointedInitiality in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-02.",
            "Receipt integration tests on docs/wdp_pointed_initiality_verification.json.",
            "Admission integration tests for S0_lean_core_host.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_pointed_initiality_mutations.py.",
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of PointedInitiality.",
            "Lean theorem removal tests on WitnessedDifference.PointedInitiality.",
            "Fixture table perturbation tests.",
        ],
    },
    "DER-103": {
        "id": "DER-103",
        "code": "L57-NINE-READINGS-MATRIX",
        "layer": "1_PRE_SEAL_MARK_AND_TORSOR",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Nine Readings of One Primitive Difference: Implication Matrix with Four OPEN Located Cells",
        "current_coverage": {
            "lean_theorems_count": 146,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_nine_readings_mutations.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 4,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of NineReadings in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-01 and TFQ-0537 and DER-90.",
            "Receipt integration tests on docs/wdp_nine_readings_verification.json.",
            "Admission integration tests for S0_lean_core_host.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_nine_readings_mutations.py.",
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of NineReadings.",
            "Lean theorem removal tests on WitnessedDifference.NineReadings.",
            "Fixture table perturbation tests.",
        ],
    },
    "DER-104": {
        "id": "DER-104",
        "code": "L57-RULE-COVERAGE-BLINDNESS-REGIME4-CONVERSE",
        "layer": "3_POST_SEAL_SEPARATION_AND_RETENTION",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Rule Coverage Blindness on Regime4 and the Failed Converse of Rule-Separation Implies separable4",
        "current_coverage": {
            "lean_theorems_count": 19,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_rule_coverage_blindness_mutations.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 3,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of RuleCoverageBlindness in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-06 and DER-07.",
            "Receipt integration tests on docs/rule_coverage_blindness_verification.json.",
            "Admission integration tests for S0_lean_core_host.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_rule_coverage_blindness_mutations.py.",
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of RuleCoverageBlindness.",
            "Lean theorem removal tests on RuleCoverageBlindness.",
            "Fixture table perturbation tests.",
        ],
    },
    "DER-105": {
        "id": "DER-105",
        "code": "L57-REGIME4-RENAMING-ISO4-TRANSPORT",
        "layer": "3_POST_SEAL_SEPARATION_AND_RETENTION",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Regime4 Renaming, Iso4 Symmetry and Transitivity, and Collapse and Separability Transport",
        "current_coverage": {
            "lean_theorems_count": 63,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_regime4_renaming_mutations.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 2,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of Regime4Renaming in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-06.",
            "Receipt integration tests on docs/regime4_renaming_verification.json.",
            "Admission integration tests for S0_lean_core_host.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_regime4_renaming_mutations.py.",
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of Regime4Renaming.",
            "Lean theorem removal tests on Regime4Renaming.",
            "Fixture table perturbation tests.",
        ],
    },
    "DER-106": {
        "id": "DER-106",
        "code": "L57-RUNG-REGIME-ISO-COUNTS-AND-TRANSPORT",
        "layer": "6_WDP_CANONICAL_REPLAY_AND_BRIDGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "RungRegime Isomorphism with Rules and Sorted Requirements: Component Counts on Clean Regimes, Separability, Demand and Exhaustion Transport, and Matched-History First Counts",
        "current_coverage": {
            "lean_theorems_count": 112,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_rung_iso_mutations.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 6,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of RungIso in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-50 and DER-72 and DER-73 and DER-06.",
            "Receipt integration tests on docs/wdp_rung_iso_verification.json.",
            "Admission integration tests for S0_lean_core_host.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_rung_iso_mutations.py.",
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of RungIso.",
            "Lean theorem removal tests on WitnessedDifference.RungIso.",
            "Fixture table perturbation tests.",
        ],
    },
    "DER-107": {
        "id": "DER-107",
        "code": "L57-DISCRETE-NOETHER-LADDER-INT-IDENTITY",
        "layer": "3_FINITE_OBSTRUCTION_AND_GAUGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Discrete Noether Ladder over Int Dual Numbers (Finite Identity Only)",
        "current_coverage": {
            "lean_theorems_count": 41,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_discrete_noether_ladder_mutations.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 1,
            "outgoing_edge_count": 1,
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of DiscreteNoetherLadder in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from OWE-01.",
            "Receipt integration tests on docs/wdp_discrete_noether_ladder_verification.json.",
            "Downstream integration tests toward IMG-06.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_discrete_noether_ladder_mutations.py.",
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of DiscreteNoetherLadder.",
            "Lean theorem removal tests on WitnessedDifference.DiscreteNoetherLadder.",
            "Fixture table perturbation tests.",
        ],
    },
    "DER-108": {
        "id": "DER-108",
        "code": "L57-GENERIC-DIAGFLIP-FIXED-POINT-FREE-DIAGONAL",
        "layer": "5_INTERNAL_METATHEORY",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Generic Fixed-Point-Free Diagonal (diagFlip) with Bool and Fin c Non-Surjectivity",
        "current_coverage": {
            "lean_theorems_count": 12,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_diagonal_flip_mutations.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 2,
            "outgoing_edge_count": 1,
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of DiagonalFlip in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-17.",
            "Receipt integration tests on docs/wdp_diagonal_flip_verification.json.",
            "Downstream integration tests toward IMG-10.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_diagonal_flip_mutations.py.",
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of DiagonalFlip.",
            "Lean theorem removal tests on WitnessedDifference.DiagonalFlip.",
            "Fixture table perturbation tests.",
        ],
    },
    "DER-109": {
        "id": "DER-109",
        "code": "L57-SEAT-REDUNDANCY-ROBUSTNESS-THRESHOLD",
        "layer": "3_POST_SEAL_SEPARATION_AND_RETENTION",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Seat Redundancy Thresholds: Knowledge as a Separating-Seat Count, Replacement and Deletion Robustness at k+1, Removal, Extension and Relabel Witnesses",
        "current_coverage": {
            "lean_theorems_count": 35,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_observer_redundancy_mutations.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 4,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of ObserverRedundancy in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-43 and DER-59 and TFQ-0553.",
            "Receipt integration tests on docs/wdp_observer_redundancy_verification.json.",
            "Admission integration tests for S0_lean_core_host.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_observer_redundancy_mutations.py.",
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of ObserverRedundancy.",
            "Lean theorem removal tests on WitnessedDifference.ObserverRedundancy.",
            "Fixture table perturbation tests.",
        ],
    },
    "DER-110": {
        "id": "DER-110",
        "code": "L57-OBSERVER-VISIBILITY-UNBOUNDED-ALL-GREEN-GAP",
        "layer": "3_FINITE_OBSTRUCTION_AND_GAUGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Observer Visibility: Passivity, Joint-Kernel Cover, and an Unbounded All-Green Mass Gap on the Three-Patch Family",
        "current_coverage": {
            "lean_theorems_count": 26,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_observer_visibility_mutations.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 3,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of ObserverVisibility in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-43 and DER-51.",
            "Receipt integration tests on docs/wdp_observer_visibility_verification.json.",
            "Admission integration tests for S0_lean_core_host.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_observer_visibility_mutations.py.",
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of ObserverVisibility.",
            "Lean theorem removal tests on WitnessedDifference.ObserverVisibility.",
            "Fixture table perturbation tests.",
        ],
    },
    "DER-111": {
        "id": "DER-111",
        "code": "L57-PHASE-MULTIPLICITY-REVERSAL-ORBIT-COUNT",
        "layer": "3_FINITE_OBSTRUCTION_AND_GAUGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Reversal-Invariant Readouts Separate At Most N/2+1 Values: An Involution Orbit Count",
        "current_coverage": {
            "lean_theorems_count": 28,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_phase_multiplicity_mutations.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 2,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of PhaseMultiplicity in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-62.",
            "Receipt integration tests on docs/wdp_phase_multiplicity_verification.json.",
            "Admission integration tests for S0_lean_core_host.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_phase_multiplicity_mutations.py.",
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of PhaseMultiplicity.",
            "Lean theorem removal tests on WitnessedDifference.PhaseMultiplicity.",
            "Fixture table perturbation tests.",
        ],
    },
    "DER-112": {
        "id": "DER-112",
        "code": "L57-HORN-SOUNDNESS-TRANSFER-FALSUM-CRITERION",
        "layer": "1_PRE_SEAL_MARK_AND_TORSOR",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Horn-Clause Soundness Transfer: Falsum Criterion and Identity-Atom Countermodel",
        "current_coverage": {
            "lean_theorems_count": 25,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_horn_soundness_transfer_mutations.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 2,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of HornSoundnessTransfer in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-01.",
            "Receipt integration tests on docs/horn_soundness_transfer_verification.json.",
            "Admission integration tests for S0_lean_core_host.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_horn_soundness_transfer_mutations.py.",
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of HornSoundnessTransfer.",
            "Lean theorem removal tests on HornSoundnessTransfer.",
            "Fixture table perturbation tests.",
        ],
    },
    "DER-113": {
        "id": "DER-113",
        "code": "L57-FINITE-COMMUTATOR-TRACE-ALL-N",
        "layer": "3_FINITE_OBSTRUCTION_AND_GAUGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Finite Commutator Trace Obstruction for All Dimensions over Int",
        "current_coverage": {
            "lean_theorems_count": 17,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_finite_commutator_trace_mutations.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 1,
            "outgoing_edge_count": 1,
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of FiniteCommutatorTrace in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from OWE-01.",
            "Receipt integration tests on docs/wdp_finite_commutator_trace_verification.json.",
            "Downstream integration tests toward IMG-06.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_finite_commutator_trace_mutations.py.",
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of FiniteCommutatorTrace.",
            "Lean theorem removal tests on WitnessedDifference.FiniteCommutatorTrace.",
            "Fixture table perturbation tests.",
        ],
    },
}
ADV1_WDP_CRITIQUES.update(_LEGACY_WAVE2_ADV1)
ADV2_WDP_NODES.update(_LEGACY_WAVE2_ADV2)


# LGGR/PFP/CW integration wave A (DER-114 through DER-121).
_LEGACY_WAVEA_ADV1 = {
    "DER-114": {
        "soundness": "Verified across 43 Lean theorems in WitnessedDifference.CycleL1Minimum under propext and Quot.sound, no Classical.choice (axiom tally {\"none\": 1, \"{Quot.sound, propext}\": 28, \"{propext}\": 14}). Main statements: cobd_sum_zero, cycle_lower_bound, cycle_attained, cycle_minimum, cycle_unit_minimum, cycle_unique_residual, margin_le_dirDeriv, c4_minimum. Adversarial review verdict PLAUSIBLE; its findings were fixed or recorded in the wave A report.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: Weights are Int with 0<=wmin<=w e instead of Nat with w e>0; Uniqueness drops the spec hypothesis h != 0, which the argument does not use; legacy statement carried it; Unit-weight corollary needs no k>=1 hypothesis (k=0 trivial); Legacy margin_le_dirDeriv read the sign bit as a real sign; here the inequality holds for any bit, and the weight hypothesis is shown necessary; CUT-is-not-projection holds only relative to weights (1,2,2); under unit weights the CUT is a minimiser (per PFP-03 verifier).",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host, S5_additive_cost_target, chosen carrier: Nat-indexed Int functions read only below k, Q results follow by clearing denominators (stated, not formalised), sign and support bits in the margin lemma are supplied data. Not carried or left open: rational statements (clearing denominators, not formalised); arbitrary real-valued statements require a separate argument; convexity closure of legacy Theorem 5.3 prose; least-squares projection as a checked weighted minimiser; graphs other than the cycle.",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of CycleL1Minimum; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting DER-51 to DER-114.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_cycle_l1_minimum_verification.json.",
        "missing_mutation": "Mutation: Extend the 15 statement mutants in tests/test_cycle_l1_minimum_mutations.py with mutants that drop each remaining hypothesis in turn.",
    },
    "DER-115": {
        "soundness": "Verified across 18 Lean theorems in ProjectionObstruction.DualWitness.GeneralCertificate under propext and Quot.sound, no Classical.choice (axiom tally {\"none\": 5, \"{Quot.sound, propext}\": 13}). Main statements: dotProduct_le_weightedL1, dotProduct_residual, weak_duality_of_box_cocycle, ofBoxCocycle_optimal, triangleBoxCertificate_agrees, triangleBoxCertificate_optimal, box_zero_weight_forces_zero. Adversarial review verdict VERIFIED; its findings were fixed or recorded in the wave A report.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: Lists and residual = omega + D p restated on Fin m -> Int with finSum and residual = K - M gamma; Zero-weight refusal carried as a general lemma plus decided triangle-shaped fixtures, not the legacy quotient-norm statement.",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host, Int carrier at common denominator scale, applyM arbitrary: only annihilation by Y assumed, weights are Nat. Not carried or left open: Cocycle-necessity countermodel family (slice B01); PFP-12, PFP-17, PFP-27 countermodels; Existence or construction of dual witnesses; strong duality.",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of GeneralCertificate; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting TFQ-0326 to DER-115.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/po_dual_witness_general_certificate_verification.json.",
        "missing_mutation": "Mutation: Extend the 12 statement mutants in tests/test_po_dual_witness_general_certificate_mutations.py with mutants that drop each remaining hypothesis in turn.",
    },
    "DER-116": {
        "soundness": "Verified across 25 Lean theorems in WitnessedDifference.ContextParityCertificates under propext and Quot.sound, no Classical.choice (axiom tally {\"none\": 8, \"{Quot.sound, propext}\": 16, \"{propext}\": 1}). Main statements: sum_flatten, double_count_degree, total_even, parity_certificate_sound, even_contexts_of_odd_size, no_odd_size_certificate, mermin_peres_no_assignment, ghz_no_sign_assignment, specker_no_global_table. Adversarial review verdict VERIFIED; its findings were fixed or recorded in the wave A report.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: Mermin-Peres legacy theorem bundled a trivial row/column parity-equality conjunct; only non-existence carried, over Bool xor; Specker: all twelve marginal equations are hypotheses; only d000 and d111 nonnegativity is used (the legacy had constant arithmetic).",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host, parity and sign constraints supplied as bits, not derived from Pauli operators, valuations are Nat-valued, degree is List.count on the flattened incidence list; a repeated ray counts twice, contexts are List Nat; Bool bits; Int masses scaled by 2, GHZ sign convention sgn false = 1, sgn true = -1. Not carried or left open: PFP verify_exact orthogonality-graph colouring, 60-ray cap and refusal codes; derivation of parity data from Pauli operators; GHZ quantum eigenvalue pins of the yaml (the fixture holds no tables).",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of ContextParityCertificates; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting DER-94 to DER-116.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_context_parity_certificates_verification.json.",
        "missing_mutation": "Mutation: Extend the 12 statement mutants in tests/test_context_parity_certificates_mutations.py with mutants that drop each remaining hypothesis in turn.",
    },
    "DER-117": {
        "soundness": "Verified across 25 Lean theorems in WitnessedDifference.ActionSufficiency under propext and Quot.sound, no Classical.choice (axiom tally {\"none\": 4, \"{Quot.sound, propext}\": 7, \"{propext}\": 14}). Main statements: policy_iff_fibers, policy_iff_fibers_complete, query_policy_iff_fiberConstant, act_min_cost, identify_min_cost, allTrees_complete. Adversarial review verdict VERIFIED; its findings were fixed or recorded in the wave A report.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: Policy restricted to dflt :: acts; the unrestricted iff only under completeness of acts; Empty-type countermodel stated without a default since none exists; Full signature carried as an instance of the iff on the fixture.",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host, DecidableEq on report type, listed carriers (List P, List Act), Bool-valued permissions, declared default action dflt, deterministic truthful test table with Boolean outcomes, Nat prices 1 and 10, comparison class: non-repeating adaptive trees over {t1,t2}; cost: worst case over m1,m2,m3 of path price. Not carried or left open: ACT-06 general no-solution certificate; demo.py receipts and budgets; other fixtures.",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of ActionSufficiency; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting TFQ-0626 to DER-117.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_action_sufficiency_verification.json.",
        "missing_mutation": "Mutation: Extend the 14 statement mutants in tests/test_action_sufficiency_mutations.py with mutants that drop each remaining hypothesis in turn.",
    },
    "DER-118": {
        "soundness": "Verified across 12 Lean theorems in WitnessedDifference.UniversalImageDescent under propext and Quot.sound, no Classical.choice (axiom tally {\"none\": 12}). Main statements: allAlong_adjunction, allAlong_greatest_sound, allAlong_exact_iff, propFiberConstant_iff_descent, allAlong_comp, allAlong_and. Adversarial review verdict VERIFIED; its findings were fixed or recorded in the wave A report.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: all_q, FiberConstant, entails, pullback renamed allAlong, PropFiberConstant, inline implications; universe-polymorphic Type u/v/w instead of Type; composition stated as allAlong (r o q) A z <-> allAlong r (allAlong q A) z (legacy direction swapped); mixed_fiber_obstruction not restated; effect on allAlong carried as mixed_fiber_exact_fails.",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host, Prop-valued predicates, no decidability assumed, report map q is given, not constructed, Bool-valued reports with a x = true as predicate in the bridge. Not carried or left open: function-equality forms of composition and conjunction; existential left adjoint.",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of UniversalImageDescent; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting DER-43 to DER-118.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_universal_image_descent_verification.json.",
        "missing_mutation": "Mutation: Extend the 11 statement mutants in tests/test_universal_image_descent_mutations.py with mutants that drop each remaining hypothesis in turn.",
    },
    "DER-119": {
        "soundness": "Verified across 28 Lean theorems in WitnessedDifference.RepresentativeCalibration under propext and Quot.sound, no Classical.choice (axiom tally {\"none\": 4, \"{Quot.sound, propext}\": 19, \"{propext}\": 5}). Main statements: calibration_complete, calibration_converse, sharpness, valid_iff_meets, meets_length, heads_meets, heads_length, min_probes. Adversarial review verdict VERIFIED on pass 2; its findings were fixed or recorded in the wave A report.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: Counting statements use List.Pairwise (position-wise) disjointness; sharpness assumes only that every other listed class is apart from the missed one, and valid_iff_meets assumes the legacy distinct-values apartness; Completeness is stated per listed class instead of over a concatenated carrier list; Converse states its probe-in-some-class hypothesis directly; Minimum, certificate characterisation and attainment are new relative to the legacy file; Lower bound uses own del instead of List.erase (core erase lemmas pull Classical.choice).",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host, classes as a declared finite List (List Nat) over Nat, Bool-valued spec and detector, class-constancy of spec and detector assumed, not checked against a mechanism, position-wise disjointness and nonempty classes for the counting statements; distinct-values apartness for the validity characterisation. Not carried or left open: Multi-valued detectors; Classes derived from a mechanism; Behaviour of detectors off the listed elements.",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of RepresentativeCalibration; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting DER-69 to DER-119.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_representative_calibration_verification.json.",
        "missing_mutation": "Mutation: Extend the 15 statement mutants in tests/test_representative_calibration_mutations.py with mutants that drop each remaining hypothesis in turn.",
    },
    "DER-120": {
        "soundness": "Verified across 18 Lean theorems in ProjectionObstruction.Curvature.CurvatureCochain under propext and Quot.sound, no Classical.choice (axiom tally {\"none\": 4, \"{Quot.sound, propext}\": 13, \"{propext}\": 1}). Main statements: triple_d1_d0_eq_curvature, triple_d1_d0_vanishes_iff_flat, quad_delta2_curvature_eq_zero, delta2_delta1_eq_commutator_of_additive, delta2_delta1_eq_commutator_core_of_additive, delta2_delta1_flat. Adversarial review verdict VERIFIED; its findings were fixed or recorded in the wave A report.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: fibre Int instead of abelian group; triple cochains d0, d1 as plain functions tripleD0, tripleD1; hypothesis RespectsSub f is f (x - y) = f x - f y; additivity for sums and f 0 = 0 derived in respectsSub_zero, respectsSub_sub_add.",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host, fibre fixed to Int, additivity RespectsSub as a named hypothesis. Not carried or left open: degree-2 quotient H2 (PO001-C12 says it is not generic); general abelian group fibre; Mathlib forms using abel; legacy corollaries of d2_curvature_eq_lower_curvature_difference other than the general sc form.",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of CurvatureCochain; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting TFQ-0608 to DER-120.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/po_curvature_curvature_cochain_verification.json.",
        "missing_mutation": "Mutation: Extend the 13 statement mutants in tests/test_po_curvature_cochain_mutations.py with mutants that drop each remaining hypothesis in turn.",
    },
    "DER-121": {
        "soundness": "Verified across 18 Lean theorems in WitnessedDifference.ToleranceHolonomyBound under propext and Quot.sound, no Classical.choice (axiom tally {\"none\": 6, \"{Quot.sound, propext}\": 9, \"{propext}\": 3}). Main statements: holonomy_bound, sharp_field_attains, local_green_global_red, two_green_fields_differ. Adversarial review verdict VERIFIED; its findings were fixed or recorded in the wave A report.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: sign is a Bool read by sgn, not an Int with side condition; witness stated as one theorem with a field on the cycle; sharpness for arbitrary signs; legacy triple (Int,Int,Nat) replaced by a record Edge.",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host, Int scaling of rational data by a common denominator, edge list as declared readout of a cycle, sign set by construction (Bool orientation), tolerances as Nat. Not carried or left open: closure of the walk and edge-simplicity (declared readout); rational data without scaling; survivor-count and coboundary statements of the same legacy file.",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of ToleranceHolonomyBound; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting DER-15 to DER-121.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_tolerance_holonomy_bound_verification.json.",
        "missing_mutation": "Mutation: Extend the 16 statement mutants in tests/test_tolerance_holonomy_bound_mutations.py with mutants that drop each remaining hypothesis in turn.",
    },
}
_LEGACY_WAVEA_ADV2 = {
    "DER-114": {
        "id": "DER-114",
        "code": "PFP-CYCLE-L1-MINIMUM-LIGHTEST-EDGE",
        "layer": "4_LOCAL_GLOBAL_AND_L1_GEOMETRY",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Weighted L1 Minimum w_min*|h| on a k-Cycle, Uniqueness on a Strictly Lightest Edge, Tie Countermodel and C4 Fixture",
        "current_coverage": {
            "lean_theorems_count": 43,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_cycle_l1_minimum_mutations.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 5,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of CycleL1Minimum in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-51.",
            "Receipt integration tests on docs/wdp_cycle_l1_minimum_verification.json.",
            "Admission integration tests for S0_lean_core_host.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_cycle_l1_minimum_mutations.py.",
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of CycleL1Minimum.",
            "Lean theorem removal tests on WitnessedDifference.CycleL1Minimum.",
            "Fixture table perturbation tests.",
        ],
    },
    "DER-115": {
        "id": "DER-115",
        "code": "PO-DUAL-WITNESS-GENERAL-BOX-COCYCLE-CERTIFICATE",
        "layer": "3_FINITE_OBSTRUCTION_AND_GAUGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "General Box-Cocycle Certificate Derives Weak Duality Field",
        "current_coverage": {
            "lean_theorems_count": 18,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_po_dual_witness_general_certificate_mutations.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 4,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of GeneralCertificate in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from TFQ-0326.",
            "Receipt integration tests on docs/po_dual_witness_general_certificate_verification.json.",
            "Admission integration tests for S0_lean_core_host.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_po_dual_witness_general_certificate_mutations.py.",
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of GeneralCertificate.",
            "Lean theorem removal tests on ProjectionObstruction.DualWitness.GeneralCertificate.",
            "Fixture table perturbation tests.",
        ],
    },
    "DER-116": {
        "id": "DER-116",
        "code": "WDP-CONTEXT-PARITY-CERTIFICATES-GENERIC",
        "layer": "3_FINITE_OBSTRUCTION_AND_GAUGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Parity Certificates for Contextuality on Context Lists, with Mermin-Peres, GHZ and Specker Tables",
        "current_coverage": {
            "lean_theorems_count": 25,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_context_parity_certificates_mutations.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 3,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of ContextParityCertificates in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-94.",
            "Receipt integration tests on docs/wdp_context_parity_certificates_verification.json.",
            "Admission integration tests for S0_lean_core_host.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_context_parity_certificates_mutations.py.",
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of ContextParityCertificates.",
            "Lean theorem removal tests on WitnessedDifference.ContextParityCertificates.",
            "Fixture table perturbation tests.",
        ],
    },
    "DER-117": {
        "id": "DER-117",
        "code": "CW-ACTION-SUFFICIENCY-HELLY2-ACT1-ID11",
        "layer": "3_POST_SEAL_SEPARATION_AND_RETENTION",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Choice-Free Action Sufficiency on Listed Carriers, Helly-2 Failure, and Acting Cost 1 versus Identification Cost 11 on One Fixture",
        "current_coverage": {
            "lean_theorems_count": 25,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_action_sufficiency_mutations.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 4,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of ActionSufficiency in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from TFQ-0626.",
            "Receipt integration tests on docs/wdp_action_sufficiency_verification.json.",
            "Admission integration tests for S0_lean_core_host.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_action_sufficiency_mutations.py.",
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of ActionSufficiency.",
            "Lean theorem removal tests on WitnessedDifference.ActionSufficiency.",
            "Fixture table perturbation tests.",
        ],
    },
    "DER-118": {
        "id": "DER-118",
        "code": "WDP-ALL-ALONG-IMAGE-ADJUNCTION",
        "layer": "6_WDP_CANONICAL_CHAPTER",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Forall-Along-q Image of a Predicate: Adjunction with Pullback, Exact Descent and Composition",
        "current_coverage": {
            "lean_theorems_count": 12,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_universal_image_descent_mutations.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 5,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of UniversalImageDescent in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-43.",
            "Receipt integration tests on docs/wdp_universal_image_descent_verification.json.",
            "Admission integration tests for S0_lean_core_host.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_universal_image_descent_mutations.py.",
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of UniversalImageDescent.",
            "Lean theorem removal tests on WitnessedDifference.UniversalImageDescent.",
            "Fixture table perturbation tests.",
        ],
    },
    "DER-119": {
        "id": "DER-119",
        "code": "LGGR-REPRESENTATIVE-CALIBRATION-MINIMUM-PROBES",
        "layer": "6_WDP_CANONICAL_REPLAY_AND_BRIDGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Representative Calibration: Completeness, Sharpness and Minimum Probe Count",
        "current_coverage": {
            "lean_theorems_count": 28,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_representative_calibration_mutations.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 3,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of RepresentativeCalibration in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-69.",
            "Receipt integration tests on docs/wdp_representative_calibration_verification.json.",
            "Admission integration tests for S0_lean_core_host.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_representative_calibration_mutations.py.",
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of RepresentativeCalibration.",
            "Lean theorem removal tests on WitnessedDifference.RepresentativeCalibration.",
            "Fixture table perturbation tests.",
        ],
    },
    "DER-120": {
        "id": "DER-120",
        "code": "PO-CURVATURE-CURVATURE-COCHAIN",
        "layer": "3_FINITE_OBSTRUCTION_AND_GAUGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Coboundary Curvature d1 d0 = K And Delta2 Delta1 = Commutator From Additivity",
        "current_coverage": {
            "lean_theorems_count": 18,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_po_curvature_cochain_mutations.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 4,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of CurvatureCochain in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from TFQ-0608.",
            "Receipt integration tests on docs/po_curvature_curvature_cochain_verification.json.",
            "Admission integration tests for S0_lean_core_host.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_po_curvature_cochain_mutations.py.",
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of CurvatureCochain.",
            "Lean theorem removal tests on ProjectionObstruction.Curvature.CurvatureCochain.",
            "Fixture table perturbation tests.",
        ],
    },
    "DER-121": {
        "id": "DER-121",
        "code": "LGGR-TOLERANCE-SUM-HOLONOMY-BOUND-LOCAL-GREEN-GLOBAL-RED",
        "layer": "4_LOCAL_GLOBAL_AND_L1_GEOMETRY",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Tolerance-Sum Holonomy Bound, Its Sharpness, and a Locally Green, Globally Red Witness",
        "current_coverage": {
            "lean_theorems_count": 18,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_tolerance_holonomy_bound_mutations.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 4,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of ToleranceHolonomyBound in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-15.",
            "Receipt integration tests on docs/wdp_tolerance_holonomy_bound_verification.json.",
            "Admission integration tests for S0_lean_core_host.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_tolerance_holonomy_bound_mutations.py.",
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of ToleranceHolonomyBound.",
            "Lean theorem removal tests on WitnessedDifference.ToleranceHolonomyBound.",
            "Fixture table perturbation tests.",
        ],
    },
}
ADV1_WDP_CRITIQUES.update(_LEGACY_WAVEA_ADV1)
ADV2_WDP_NODES.update(_LEGACY_WAVEA_ADV2)

# Legacy integration wave 3 (19L57G1@217130a, H3V7N5QF@e38945d); core only, no Mathlib.
# Generated from the per-slice hunk files at integration time.
_LEGACY_WAVE3_ADV1 = {
    "DER-122": {
        "soundness": "Verified across 32 Lean theorems in WitnessedDifference.ProbeAcquisition under propext and Quot.sound, no Classical.choice (axiom tally {\"none\": 4, \"{Quot.sound, propext}\": 18, \"{propext}\": 10}). Main statements: lower_bound, no_acquisition_below_bound, transcripts_silent_below_bound, complete_table_acquires, acquisition_cost_exact, promised_count_refuted. Independent adversarial review: 1 findings (0 high, 0 medium, 1 low), addressed in a fix round and rechecked; final status PLAUSIBLE.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: The legacy view-list Evaluator and its Sharp are replaced by a verdict function Nat -> Nat -> Bool with Sharp n E p, because the sealed two-theorems tree is not in Omega's lean4; the lower bound is then stated for every verdict function; The legacy one-view-per-datum table evaluator is replaced by the direct reading sameT of the complete table; log_views, acquired_kernel and the view-count bound are not carried; allPairs and its length are rebuilt locally (WdpBatch7.allPairsCount is arithmetic only and is cited, not imported); classCount on [0,1] is replaced by FamilyKnowledge.information; Sharpness is over bounds x < n instead of membership in List.range n.",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host, S5_additive_cost_target, probe grammar: one probe asks p x = p y at cost one, protocol and rule are supplied external functions, chosen carrier: actors Nat -> Nat on the range 0..n-1, chosen readout: evaluator as a verdict function Nat -> Nat -> Bool, DecidableEq on Nat only, no choice, shared datum index between protocol and actor supplied. Not carried or left open: log_views, acquired_kernel, logE and the view-count bound from the two-theorems tree: OPEN; finite table encoding preserving signatures and knowledge (part of inst-run-congr): not carried; converse of acquires_implies_fixes (evaluator computed from a partition-fixing transcript): OPEN; exact-N refutation at every n = N <= 6 (legacy finite model): not carried; only n = N = 2 decided; no claim about randomized protocols.",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of ProbeAcquisition; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting DER-101 to DER-122.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_probe_acquisition_verification.json.",
        "missing_mutation": "Mutation: Extend the 12 statement mutants in tests/test_probe_acquisition_mutations.py with mutants that drop each remaining hypothesis in turn.",
    },
    "DER-123": {
        "soundness": "Verified across 35 Lean theorems in WitnessedDifference.ScopedAuthorization under propext and Quot.sound, no Classical.choice (axiom tally {\"none\": 13, \"{Quot.sound, propext}\": 12, \"{propext}\": 10}). Main statements: respond_assert_iff, demur_carries_witness, demurred_known, demurred_total_iff, scoped_sound_refuses_residual, scoped_sound_le_knowsB, authorization_not_correctness, determination_not_truth. Independent adversarial review: 4 findings (0 high, 3 medium, 1 low), addressed in a fix round and rechecked; final status PLAUSIBLE.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: knowsB is decide of the Prop Knows, so the legacy iff with a separate Boolean becomes knowsB_iff; Residuals are a list built from D times D with membership lemma mem_residualsL to the Prop Residual; Corr is renamed Agrees; truth_from_admitted_target is stated with a fixture showing t in Q is needed; residual_answerable and evidence_is_not_a_digest are not restated; the former is imported; knows, authorization, determination, truth are interpretive labels for definitions; established_iff_eq is carried as same_survives_iff_eq and scoped_identity_not_absolute as identity_not_absolute; demurred_total_iff is stated as 'demurred value is not the mark 0 on D' instead of settledB; demurred_zero_iff and demurred_settled are dropped.",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host, chosen carrier Nat lists and Nat -> Nat claims, ScopedSound hypothesis on the rule, never derived, demurral mark 0 with values shifted by one, admitted target t, supplied indicator member for extension, three-valued Outcome and PairClaim definitions. Not carried or left open: any rule stronger than scoped soundness (what a rightful authority may do); any derivation of ScopedSound; evidence_is_not_a_digest; relation of separatesB to rung or regime separation; unit prose of the three textbook files beyond the named Lean statements.",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of ScopedAuthorization; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting DER-101 to DER-123.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_scoped_authorization_verification.json.",
        "missing_mutation": "Mutation: Extend the 22 statement mutants in tests/test_scoped_authorization_mutations.py with mutants that drop each remaining hypothesis in turn.",
    },
    "DER-124": {
        "soundness": "Verified across 49 Lean theorems in WitnessedDifference.Regime4Uncollapse under propext and Quot.sound, no Classical.choice (axiom tally {\"none\": 3, \"{Quot.sound, propext}\": 37, \"{propext}\": 9}). Main statements: uncollapse_item_only_by_mention, uncollapse_delta_only_by_mention, uncollapse_item_iff_new_mention, recollapse_by_instance, recollapse_breaks_requirement, separable4_unadmitted_audit, family_uncollapse_iff_separates, family_index_dependence. Independent adversarial review: 5 findings (0 high, 1 medium, 4 low), addressed in a fix round and rechecked; final status PLAUSIBLE.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: Restated on Regime4 and applyDelta4 instead of the sealed 6-tuple Regime with single-item applyItem; the mention criterion is derived again with new proofs; Regime4 has no well-formedness predicate: Wf4 is defined locally and stated as a hypothesis wherever used; each of its two clauses is shown necessary by a decided fixture; Strengthened: necessity of mention becomes an exact criterion for one item (iff the item is a new instance mentioning d or d', for d distinct from d'); it does not lift to deltas (delta_mentions_not_sufficient); Legacy mention_not_sufficient used a uniform rule; Regime4 has no rules, so the fixture is re-admission of a present instance, plus a delta whose two mentioning instances cancel; Rule re-collapse, collapsed_ruleAll and the Apartness section are not carried (no rule store on Regime4; Apartness packaging out of scope); Requirement and target validity facts generalised to any delta whose result collapses a requirement or its own target; family_index_dependence uses the Ren4 swap from Regime4Renaming (mapData4) in place of the legacy renameRegime; The genesis cost-2 floor is new relative to the legacy: task separate any pair from a genesis regime, comparison class all Item4 lists on which applyDelta4 succeeds, cost measure item count; collapsed4_newDatum and collapsed4_unadmitted_pair take only the range clause of Wf4 as hypothesis (the form clause is not read).",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host, M2_indexed_context_family, S5_additive_cost_target, local well-formedness predicate Wf4 (hypothesis), raw natural-number indices for data, forms and pairs, family comparison by identical raw indices and, in the repaired family, a supplied index map per member, DecidableEq on Nat, List Nat and Regime4 for decided fixtures, chosen fixture regimes rangeBad, formBad, bothMarked, unmarked, markA. Not carried or left open: rule re-collapse and collapsed_ruleAll (Regime4 has no rules); Apartness packaging of separable4 and collapsedIn4; exact criterion for a whole delta (only necessity is stated; the iff fails at delta level); arity-weighted genesis floor beyond DER-07; statements on regimes outside Wf4; any claim for the 6-tuple regime; unit 16 recollapse_changes_views, verdict_mono (RegimeBridge) and collapsed_iff_indist.",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of Regime4Uncollapse; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting DER-105 to DER-124.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_regime4_uncollapse_verification.json.",
        "missing_mutation": "Mutation: Extend the 22 statement mutants in tests/test_regime4_uncollapse_mutations.py with mutants that drop each remaining hypothesis in turn.",
    },
    "DER-125": {
        "soundness": "Verified across 35 Lean theorems in WitnessedDifference.PathDependentCost under propext and Quot.sound, no Classical.choice (axiom tally {\"none\": 17, \"{Quot.sound, propext}\": 12, \"{propext}\": 6}). Main statements: additive_eq_edgeSum, not_exact_of_routes, closed_walk_stationary, span_not_exact, writes_closed, writes_not_exact, cannot_erase_loop, cell_cost. Independent adversarial review: 8 findings (0 high, 3 medium, 5 low), addressed in a fix round and rechecked; final status PLAUSIBLE.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: Passage machine rebuilt as a two-event local machine because the legacy one rests on a sealed trace algebra; writes_closed and cannot_erase_loop are restated on it; Cell is adjacent commuting swaps tested at the prefix state; non-membership is by length invariance, not the legacy permutation lemma; exact_closed and budgetDelta_exact not restated (coboundary direction of the cited telescoping); Item count non-difference and diff additivity not restated (DUPLICATE_CITED); Truncation fixture uses a separate NatAdditive notion for Nat-valued costs; The legacy reflexivity hypothesis of closed_directed_walk_is_stationary is unused and dropped; cannot_erase_loop is specific to the loop through the cost invariant cell_cost; the length fact is separate (cell_length, nonempty_not_erased) and holds for every nonempty history; natDiff_additive_of_mono is a corollary of the local natDiff_additive_of_diff, as in the legacy.",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host, S5_additive_cost_target, Int-valued costs (S5_additive_cost_target), step function applied left to right (one-item action supplied), order laws of closed_walk_stationary as hypotheses, chosen carrier Nat x Bool and weighting span, chosen passage machine with events setBudget and setLicense, Cell as adjacent commuting swaps, supplied Nat functional in the truncation fixture, Closed defined as agreement of totals of [a,b] and [b,a] on commuting squares. Not carried or left open: classification of every non-self cycle of an undirected graph; whether a finite candidate list exhausts additive weightings; link between the local machine and the sealed trace algebra; atlas ledger row P2-SPAN still reads NOT_CARRIED; the atlas is not edited here; exact_closed and budgetDelta_exact as separate statements.",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of PathDependentCost; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting TFQ-0699 to DER-125.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_path_dependent_cost_verification.json.",
        "missing_mutation": "Mutation: Extend the 24 statement mutants in tests/test_path_dependent_cost_mutations.py with mutants that drop each remaining hypothesis in turn.",
    },
    "DER-126": {
        "soundness": "Verified across 43 Lean theorems in WitnessedDifference.PrefixThreads under propext and Quot.sound, no Classical.choice (axiom tally {\"none\": 10, \"{Quot.sound, propext}\": 32, \"{propext}\": 1}). Main statements: ofSeq_toSeq, eventual_not_compatible, restrictEven_eq, shift_not_local, stepThread_eq_ofSeq, twin_collapse_cylinders_disjoint, dval_twin_diff, orbit_eventually_periodic. Independent adversarial review: 3 findings (0 high, 0 medium, 3 low), addressed in a fix round and rechecked; final status PLAUSIBLE.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: The legacy quotient_points_distinct_iff states one direction; carried as unrelated_of_quotient_ne with no iff in the name; The twin valuation is stated for every base c and every a + 1 < c, with Fin 2 as the decided fixture; the legacy is base 2; eventually_periodic is restated over Nat values below n, with the collision ordered i < j and the pigeonhole cited from ObserverResolution; bond_stepStage and toSeq_stepThread hold by unfolding and are helpers; the carried content is stepThread_eq_ofSeq and stepThread_comp; shift_not_local is stated on threads over Fin 2 as well as in the legacy list form; The 192-run census is replaced by the n-cycle (cycle_period_sum_eq).",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host, S5_additive_cost_target, chosen carrier Fin c, bonding as restriction to a prefix (declared), TwinRel as inductive equivalence closure of elementary twins (chosen), Quotient of that setoid as the twin quotient, integer valuation dval with base c, total successor map g restricted by hypothesis to [0, n), funext, Subtype.ext and Quotient.sound (propext, Quot.sound). Not carried or left open: fork/branching compatibility (needs the legacy Control); every topological claim: product topology, Cantor, Hausdorff, total disconnectedness (declared only in the legacy); the 192-run census; any identification of threads with an interval or circle; general cofinal restriction (only the even reindexing); relation between TwinRel and the dyadic towers of DyadicPresentation (not imported); legacy quotient_destroys_clopen_separation, locally_constant_chain, twin_collapse_predicate_transport, adjacent_cylinders_glue (not carried); distinct_quotient_points_representatives_non_equivalent carried only as unrelated_of_quotient_ne.",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of PrefixThreads; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting TFQ-0553 to DER-126.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_prefix_threads_verification.json.",
        "missing_mutation": "Mutation: Extend the 15 statement mutants in tests/test_prefix_threads_mutations.py with mutants that drop each remaining hypothesis in turn.",
    },
    "DER-127": {
        "soundness": "Verified across 41 Lean theorems in WitnessedDifference.SimulationCycleCollapse under propext and Quot.sound, no Classical.choice (axiom tally {\"none\": 32, \"{Quot.sound, propext}\": 3, \"{propext}\": 6}). Main statements: cycle_core, strict_no_return_run, lift_cycle_core, acyclic_of_core_injective, counter_encoding, toggle_counter_encoding, obs_const_on_cycle, toggle_no_faithful_obs. Independent adversarial review: 5 findings (0 high, 1 medium, 4 low), addressed in a fix round and rechecked; final status PLAUSIBLE.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: Paths are the proposition Reach (some event list replays from s to t) instead of the legacy dependent Path type; events_injective, append_assoc and the event-list bijection are not carried; swap_core and passage_sim_cycle are stated for any MonotoneHost, not for the sealed passage; budgetSim and toggleSim target a declared register host with a frozen core number, not the passage budget field; ObsSim is stated for any target observation that factors through the core (hypothesis hfac), not the passage native observation; The tick is an integer quarter turn, the swap is the Bool toggle, the counter host is an occurrence record; the P209b matrices and conservation-ladder tick are not used; Totality of step functions is an admission; Omega Option-valued steps are not adapted.",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host, M3_step_history_dynamics, total deterministic step functions, supplied measure, core and keep-or-grow premises (MonotoneHost), supplied translation data enc, tr, comm, supplied observation map and target observation with the factoring hypothesis, declared toy hosts (occurrence record, register host), chosen carriers List Nat, Nat, Bool, Int * Int, Nat * Nat, structure reproduction read as injectivity of the core of the encoding. Not carried or left open: NB-15: no rule selects a translation's target event lists (open); NB-17: read-back of the X310 carrier and G012 codec (open); OWE-12 mentioned, not discharged; passage cycle result NB-6 (needs the sealed passage); P209b matrix carrier, matrix_budget_adapter, conservation-ladder tick; dependent Path type, events_injective, append_assoc.",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of SimulationCycleCollapse; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting DER-18 to DER-127.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_simulation_cycle_collapse_verification.json.",
        "missing_mutation": "Mutation: Extend the 23 statement mutants in tests/test_simulation_cycle_collapse_mutations.py with mutants that drop each remaining hypothesis in turn.",
    },
    "DER-128": {
        "soundness": "Verified across 52 Lean theorems in WitnessedDifference.FootprintCommutation under propext and Quot.sound, no Classical.choice (axiom tally {\"none\": 40, \"{Quot.sound, propext}\": 6, \"{propext}\": 6}). Main statements: disjoint_commutes, write_write_conflict, read_write_conflict, left_right_comm, square_fails_on_the_tape, footprint_swap_preserves_run. Independent adversarial review: 3 findings (0 high, 1 medium, 2 low), addressed in a fix round and rechecked; final status PLAUSIBLE.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: left_right_comm requires g to keep the second coordinate below m; the spec wording 'for any f, g' is false without it (left_right_needs_range); The legacy hypothesis 0 < m is dropped: the case m = 0 is handled separately and the square still holds; Coordinate-update commutation and preservation are derived from disjoint_commutes via updAt_respects instead of being stated by unfolding; The tape section runs on an explicit step function (stepWith) and tapeBy, not on the legacy Control machine; only the order-on-tape claim of R-MAZURKIEWICZ is carried; The adapter adds supplied guards that depend only on read loci, so the step is genuinely Option-valued and refusals commute too.",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host, M3_step_history_dynamics, chosen carrier State3 with three Nat coordinates and supplied capacities n2, nm, DecidableEq on State3 and Locus, footprints supplied as Bool flags, not derived from operations, Respects as the definition of an operation obeying its footprint, guards supplied as Bool functions depending only on read loci, tape as list of visited data, schedule as a function of the datum, destutter as chosen readout, two loci of two points with the flip. Not carried or left open: legacy obs_one_locus and the product/schedule machine (dropped); full trace quotient of R-MAZURKIEWICZ (only the order-on-tape claim is carried; atlas not edited); footprints derived from operations; more than three loci; a scheduler choosing between enabled operations.",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of FootprintCommutation; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting DER-42 to DER-128.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_footprint_commutation_verification.json.",
        "missing_mutation": "Mutation: Extend the 25 statement mutants in tests/test_footprint_commutation_mutations.py with mutants that drop each remaining hypothesis in turn.",
    },
    "DER-129": {
        "soundness": "Verified across 28 Lean theorems in WitnessedDifference.CancellationCertificate under propext and Quot.sound, no Classical.choice (axiom tally {\"none\": 3, \"{Quot.sound, propext}\": 25}). Main statements: certificate_dominated, dominated_certificate_pos, dominated_certificate_neg, certificate_iff_dominated, wedge_no_certificate, refusal_no_certificate. Independent adversarial review: 8 findings (0 high, 1 medium, 7 low), addressed in a fix round and rechecked; final status PLAUSIBLE.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: Rearrangement is the equal-count relation Rearr instead of List.Perm, because core erase, count and Perm lemmas pull Classical.choice; one direction to List.Perm is given (rearr_of_perm), the converse is not; count and delete are defined here by structural recursion; the legacy used List.count and List.erase with hand-built lemmas; The non-positive converse is obtained by negating the list instead of a second descent; The legacy witness_certificate, witness_not_separable and fibrewise_odd_cancels are not carried.",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host, chosen carrier List Int, chosen formalisation of rearrangement (equal counts at every integer), DecidableEq Int through if-equalities in cnt, certificate shape: pair block then non-negative or non-positive residual. Not carried or left open: bounded census at bound 2 over 15625 families (Python); row census n<=60 with 54/150 and 29 refusals (Python); converse of rearr_of_perm (equal counts imply List.Perm); interacting witness [1,2,-1,-2,1,1] and its non-separability; real-valued weights: statements are over integers only.",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of CancellationCertificate; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting DER-71 to DER-129.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_cancellation_certificate_verification.json.",
        "missing_mutation": "Mutation: Extend the 18 statement mutants in tests/test_cancellation_certificate_mutations.py with mutants that drop each remaining hypothesis in turn.",
    },
    "DER-130": {
        "soundness": "Verified across 28 Lean theorems in WitnessedDifference.FamilyClosureNaturality under propext and Quot.sound, no Classical.choice (axiom tally {\"none\": 28}). Main statements: natural_iff_natural_closure, has_natural_section_iff, natural_symm, natural_on_path, mapPair_comp, mapPair_inv, natural_closure_closure, mapPair_closureInv. Independent adversarial review: 6 findings (0 high, 1 medium, 5 low), addressed in a fix round and rechecked; final status VERIFIED.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: The base (DiffObs, Bij, PresIso, mapPair, Family, Sec, IsNatural) is reconstructed from the atlas source instead of pinned verbatim, because the atlas file imports a sealed kernel that cannot be imported; closure_contains_inverse and closure_contains_composite are carried as the arrows closureInv and closureComp together with their action on pairs, so they state something beyond a definition; natural_closure_closure is stated as natural_iff_natural_closure applied to closure D, which is its content; the legacy proof composed three equivalences.",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host, chosen monomorphic carriers Type, supplied invertible per-arrow maps (PresIso data with explicit inverse), declared family D, fixture readout xor with zero predicate v = false, decide on Bool in fixtures. Not carried or left open: CF-18: record-level PresIso laws (equality of records); CF-18: families with relations among arrows; CF-18: closure of a heterogeneous HFamily (HFamily, HSec, HIsNatural are declared for later slices only); CF-18: invariance of the fixed-point obstruction witness data under closing; strict growth of the closure for every family is not claimed.",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of FamilyClosureNaturality; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting DER-15 to DER-130.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_family_closure_naturality_verification.json.",
        "missing_mutation": "Mutation: Extend the 23 statement mutants in tests/test_family_closure_naturality_mutations.py with mutants that drop each remaining hypothesis in turn.",
    },
    "DER-131": {
        "soundness": "Verified across 13 Lean theorems in WitnessedDifference.FamilyEmbedding under propext and Quot.sound, no Classical.choice (axiom tally {\"none\": 13}). Main statements: natural_section_iff_embed, hnatural_of_natural, natural_of_hnatural, mapPair_recast_val, one_object_section_iff, obstructed_H_no_section. Independent adversarial review: 3 findings (0 high, 1 medium, 2 low), addressed in a fix round and rechecked; final status PLAUSIBLE.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: Recast is built by subst, not the cast operator, so the transport law is stated on pair values; One-object case is a fixed admissible pair of the arrow in this module's one-object family, because the archival hAuto_iff_auto is in a sealed module that cannot be imported; Fixture arrows are encoded as pairs of Bool objects (source, target), loops where they agree; same four arrows as the legacy.",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host, one carrier X shared by all objects, supplied per-arrow PresIso, Bool carrier with imported boolEqObs readout and negIso, declared families, not derived. Not carried or left open: heterogeneous crossing carriers (OPEN); bridge to LocalGlobalObstruction.natural_section_exists_iff_fixed_pair (different carrier: observer map on a bare type; not carried); composition with the sealed hAuto_iff_auto.",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of FamilyEmbedding; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting DER-15 to DER-131.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_family_embedding_verification.json.",
        "missing_mutation": "Mutation: Extend the 13 statement mutants in tests/test_family_embedding_mutations.py with mutants that drop each remaining hypothesis in turn.",
    },
    "DER-132": {
        "soundness": "Verified across 49 Lean theorems in WitnessedDifference.NaturalSectionHolonomy under propext and Quot.sound, no Classical.choice (axiom tally {\"none\": 31, \"{propext}\": 18}). Main statements: transport_reverse_transport, reverse_transport_transport, transport_of_natural, section_iff_generators, section_iff_loops_fixed, section_iff_fixed_pair, section_iff_represent, squareFlip_no_natural_section. Independent adversarial review: 5 findings (0 high, 4 medium, 1 low), addressed in a fix round and rechecked; final status VERIFIED.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: Base DiffObs, PresIso, mapPair laws and HFamily are imported from FamilyClosureNaturality instead of the sealed package; Walks are one inductive type with nil, fwd, bwd constructors; the legacy has a separate Step type; The legacy hop families for two and four labels are one generic family parameterised by the flip map, so the square and star non-existence statements are stronger than the legacy ones; The hop and flip relations are recomputed from lists of site edges and moves, and the k = 3 index permutations from lists of occupied sites, instead of the legacy case formulas; DER-15 is related in words only: its carrier is its own Bool-triangle data, so no bridge theorem is stated and LocalGlobalObstruction is not imported; Holonomy form is stated with a named predicate LoopFixed and with the constant-roots hypothesis hroot, a sufficient condition kept so the derivation uses no choice; it is not shown to be needed, and the statement without it holds classically and is not carried; The generic star theorem needs only that the flip map moves every pair (no involution hypothesis); starWalk_transport states three flips as a triple application.",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host, supplied invertible per-arrow maps (PresIso data, with explicit inverse), declared family, arrows and forest as data (no choice), chosen carriers Bool, Fin 3, Fin 4 and Nat site labels, DecidableEq on Fin n through eqObs with readout Bool, declared hop relation, flip rule and site graphs (chain, square, star), hroot: roots constant along arrows, supplied (sufficient, not shown needed). Not carried or left open: the Python census (chains P2..P6, ladder, holonomy group orders, uniform flip as a gauge); derivation of a forest from the arrows without a choice; a bridge theorem to LocalGlobalObstruction (DER-15); a k = 3 chain fixture; OWE-08 (text only); the holonomy criterion without hroot (true classically via a base root per component; uses Classical.choice, so not carried).",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of NaturalSectionHolonomy; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting DER-15 to DER-132.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_natural_section_holonomy_verification.json.",
        "missing_mutation": "Mutation: Extend the 21 statement mutants in tests/test_natural_section_holonomy_mutations.py with mutants that drop each remaining hypothesis in turn.",
    },
    "DER-133": {
        "soundness": "Verified across 53 Lean theorems in WitnessedDifference.ChordSquareRepairPrice under propext and Quot.sound, no Classical.choice (axiom tally {\"none\": 30, \"{Quot.sound, propext}\": 9, \"{propext}\": 14}). Main statements: outer_flux_eq_sum, section_iff_faces_flat, outer_zero_but_obstructed, repair_mass_zero_iff_section, repair_mass_le_one_iff, repair_mass_le_two, square_section_iff_flux_zero, z3_price_two_exact. Independent adversarial review: 1 findings (0 high, 1 medium, 0 low), addressed in a fix round and rechecked; final status PLAUSIBLE.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: The legacy AbGroup, which has no commutativity field, is replaced by Grp with differently named fields and an honest name; Vertices and edges are inductive types V4 and E5 and labels are Bool; the legacy used Fin 4 and Fin 2; One generic family over PhaseData serves the chord square and the one-edge flux square; the section statements are about HFamily, HSec and HIsNatural of NaturalSectionHolonomy; The one-edge flux square is the plain four-cycle with flux on one edge; the extra frozen particle of the legacy family is dropped; Z_3 fixtures replace the legacy Z_4 instances; the price attainment is shown by decided fixtures at exactly 0, 1 and 2; The legacy price bounds carried a commutativity hypothesis; here they hold for every Grp without it, by two explicit tree potentials, and the legacy gauge-class lemmas (reaches_of_sameClass and the flux additivity lemmas) are not carried.",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host, S5_additive_cost_target, chosen carriers V4, E5 and Bool labels, supplied group structure Grp on the register type (any type, not finite), DecidableEq on the register type for the support mass only, declared hop rule: adjacency of five edges, phases from w, the label-true particle moves, two declared triangular faces, support mass as the chosen cost measure. Not carried or left open: the Z_N census for N <= 4 (Python); other cost measures than the support mass; a bridge to the Int-valued quotient statements of DER-51 and DER-47; fill_transfers as a separate statement; complexes larger than the chord square; the gauge-class description by flux pairs (legacy reaches_of_sameClass).",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of ChordSquareRepairPrice; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting DER-51 to DER-133.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_chord_square_repair_price_verification.json.",
        "missing_mutation": "Mutation: Extend the 16 statement mutants in tests/test_chord_square_repair_price_mutations.py with mutants that drop each remaining hypothesis in turn.",
    },
    "DER-134": {
        "soundness": "Verified across 51 Lean theorems in WitnessedDifference.RungRoundCounts under propext and Quot.sound, no Classical.choice (axiom tally {\"none\": 1, \"{Quot.sound, propext}\": 40, \"{propext}\": 10}). Main statements: rest_counted, growths_counted, no_return_class, recurrence_is_stutter, counts_of_class, naming_bounded, tail_forced, pinned_by_requirement. Independent adversarial review: 3 findings (0 high, 2 medium, 1 low), addressed in a fix round and rechecked; final status VERIFIED.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: Four legacy recursions (growths, rest, changes, after) are one weighted recursion tally with four weights, to state the append and cons facts once; growths_given_base and rest_given_base (existence of a function of base and regime) are stated as equalities with WdpBatch11.growthCountFromState and restSumFromState; replayE_split is cited as RungIso.replay_append; tally_append adds the split of the counts; counts_not_of_class is not carried; it duplicates WdpBatch11.rung6_succession_element_count_and_countermodels; The unsplit law size r = size b + changes is derived from the split as a helper (elems_eq_base_add_changes), not carried as a headline; RungSuccessionCount owns it; Clean is not needed: the three Iso statements are also stated for every base (counts_of_class_noclean, recurrence_noclean, no_return_noclean); the Clean forms are kept unchanged as the legacy statements.",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host, M2_indexed_context_family, M3_step_history_dynamics, chosen CHANGING reading of a round, chosen carrier RungRegime, chosen naming readout with supplied threshold t, supplied Iso datum, Clean base hypothesis (legacy-form theorems only), DecidableEq RungRegime. Not carried or left open: during counts and the duration-vector statements of Gaps.lean other than tail_forced and pinned_by_requirement are not carried; counts_not_of_class is cited from WdpBatch11, not carried; the headline unsplit succession law and its countermodels belong to RungSuccessionCount.",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of RungRoundCounts; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting DER-106 to DER-134.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_rung_round_counts_verification.json.",
        "missing_mutation": "Mutation: Extend the 22 statement mutants in tests/test_rung_round_counts_mutations.py with mutants that drop each remaining hypothesis in turn.",
    },
    "DER-135": {
        "soundness": "Verified across 34 Lean theorems in WitnessedDifference.GenesisIsoTransport under propext and Quot.sound, no Classical.choice (axiom tally {\"none\": 1, \"{Quot.sound, propext}\": 16, \"{propext}\": 17}). Main statements: oneOrbit_iso, reqMember_iso, e3_carried, e4_carried, carried_e3_iff_e4, readings_cover_orbit_cells, minima_differ_at_genL, readings_use_observables. Independent adversarial review: 6 findings (0 high, 3 medium, 3 low), addressed in a fix round and rechecked; final status PLAUSIBLE.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: isoTrans and isoSymm are RungIso.Iso.trans and Iso.symm; separable_iso_iff and collapsed_iso_iff of the source are RungIso.separable_iso and collapsed_iso; The source Demand is renamed ReadDemand to avoid RungIso.Demand; demand_of_readDemand relates them in one direction only, since the converse for a same label needs not-collapsed to give separable, which is not derived constructively; e3_flip_eq_e4, e4_flip_eq_e3 and flip_flip are rfl and are not carried; carried_e3_iff_e4 is carried instead; The source genesis history with four supply tokens is stated here as two admitDatum events from genesisRegime, since supply tokens are inert in WdpBatch9; minima_differ_at_genL states only that E4 has a demand and E1 has none at genL; the source reading as count-minimal engines is not a theorem here; ruleReading_observables only records four entries of the WdpBatch9 primaryObservable table; readings_use_observables ties each reading to its observable; the pairing of rule and reading is a chosen table.",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host, M2_indexed_context_family, chosen carrier RungRegime with Nat indexed data, supplied Iso inhabitants (swapL, swapFold, foldReq are constructed here, others are supplied by the caller), Reading as a chosen pair of predicates, ruleReading as a chosen table of readings for menu rules, declared stake in ofStake and allApart_demand_at_genL. Not carried or left open: E6 stays OPEN: no reading and no result here; The Python rectangle transport replay of WdpBatch9 is not replayed; only the Lean side of the OPEN cell for E3 and E4 is discharged; The five menu rules reading profile emptiness, size or class count have no reading here; The converse of demand_of_readDemand for a pair labelled same; Count-minimal engine statements of the source are not stated.",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of GenesisIsoTransport; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting DER-106 to DER-135.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_genesis_iso_transport_verification.json.",
        "missing_mutation": "Mutation: Extend the 29 statement mutants in tests/test_genesis_iso_transport_mutations.py with mutants that drop each remaining hypothesis in turn.",
    },
    "DER-136": {
        "soundness": "Verified across 27 Lean theorems in WitnessedDifference.StakeDemandInertia under propext and Quot.sound, no Classical.choice (axiom tally {\"none\": 1, \"{Quot.sound, propext}\": 17, \"{propext}\": 9}). Main statements: demand_depends_only_on_label, demand_inert_step, demands_replay_inert, first_demand_index_zero, demand_iff_apart_of_no_insts, apart_demand_of_no_forms, no_demand_is_first_under_an_inert_run. Independent adversarial review: 4 findings (0 high, 1 medium, 3 low), addressed in a fix round and rechecked; final status PLAUSIBLE.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: Carrier and Demand are Omega's RungRegime and RungIso.Demand, not the sealed kernel restated in the source; Inert-run theorem is stated for accepted histories (replayRung h b = some r) because an inert event can be refused; the source reads a total kernel; Impose inertness is stated for the accepted stepRung event through same-core regimes, needing no wf; demand_iff_apart_of_no_insts needs only insts = []; rules may be present since a rule makes every reading independent of the datum; no_demand_is_first_under_an_inert_run is stated in the source's form; no_first_demand_under_inert_run and first_demand_index_zero are related statements about the first-demand index, not a sharpening.",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host, M2_indexed_context_family, M3_step_history_dynamics, chosen carrier RungRegime with Nat-indexed data and List components, declared two-sided stake WdpBatch10.Stake, supplied and not an event, diagonal not read, InertEvent as chosen predicate for supply, impose, admitForm, hypothesis wf of the base regime, chosen readout derivableRung at well-formed contexts. Not carried or left open: collapsed_of_not_separable and demand_needs_label are cited from RungIso, not restated; non-inertness of datum, rule and instance admission is by one finite witness each, not for every stake or regime; whether datum or rule admission can be inert at some regime and stake is not stated; no class-matched histories or isomorphism statements (RungIso has them).",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of StakeDemandInertia; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting DER-106 to DER-136.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_stake_demand_inertia_verification.json.",
        "missing_mutation": "Mutation: Extend the 22 statement mutants in tests/test_stake_demand_inertia_mutations.py with mutants that drop each remaining hypothesis in turn.",
    },
    "DER-137": {
        "soundness": "Verified across 36 Lean theorems in WitnessedDifference.TwoNessFloor under propext and Quot.sound, no Classical.choice (axiom tally {\"{Quot.sound, propext}\": 31, \"{propext}\": 5}). Main statements: holdsTwo_parts, twoness_needs_four, twoness_floor_attained, holdsTwo_step_keep, twoness_lost_by_inst, reps_iso, bool_floor. Independent adversarial review: 4 findings (0 high, 2 medium, 2 low), addressed in a fix round and rechecked; final status VERIFIED.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: Kernel and Iso come from RungIso and WdpBatch9 instead of a sealed copy; The step bound is stated for two measures (parts and formInst); the source has one; twoness_lost_by_rule is stated on the fixture twoPoint and generalised to every one-form regime; the general statement is false with two forms (rule_loss_needs_single_form); holdsTwo_iso is cited from RungIso, not restated; reps_of_no_insts takes a hypothesis 0 < data that the source states as an argument of the same form; with no data the list [0] is not admitted.",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host, M2_indexed_context_family, M3_step_history_dynamics, S5_additive_cost_target, chosen carrier RungRegime with Nat-indexed data, DecidableEq through insertNew, chosen readout derivableRung at a plugged context, supplied Iso in reps_iso, potential functions parts and formInst chosen by the module. Not carried or left open: counting observational classes as a number; floors for other bases or event sets; histories with rejected events; converse of holdsTwoBool_to_holdsTwo (false).",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of TwoNessFloor; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting DER-106 to DER-137.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_two_ness_floor_verification.json.",
        "missing_mutation": "Mutation: Extend the 27 statement mutants in tests/test_two_ness_floor_mutations.py with mutants that drop each remaining hypothesis in turn.",
    },
    "DER-138": {
        "soundness": "Verified across 17 Lean theorems in WitnessedDifference.SeparationNeedsMention under propext and Quot.sound, no Classical.choice (axiom tally {\"none\": 1, \"{Quot.sound, propext}\": 14, \"{propext}\": 2}). Main statements: separation_needs_mention, collapse_needs_mention_or_rule, collapsed_step_keep, derivable_inst_unmentioned, one_inst_moves_two_pairs, response_collapses_a_pair, separation_needs_wf. Independent adversarial review: 3 findings (0 high, 1 medium, 2 low), addressed in a fix round and rechecked; final status PLAUSIBLE.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: step_wf is cited as RungIso.wf_step, not restated, because RungIso already states it; collapsed_inst_unmentioned is derived from separable_inst_unmentioned through collapsed_iff_not_separable; separation_needs_inst (one-line corollary) is not carried; Statements are over Omega's RungRegime, whose wf also asks ordered requirements and arity at least one; the proofs do not use those clauses.",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host, M2_indexed_context_family, M3_step_history_dynamics, chosen carrier RungRegime, chosen readout derivableRung at plugged contexts, DecidableEq through insertNew, wf of the base as hypothesis, supplied history. Not carried or left open: OWE-07: how a mentioning instance is acquired is not addressed; the result is a necessary condition only; separation_needs_inst corollary not carried; no statement about which instance a responder chooses, cost or minima.",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of SeparationNeedsMention; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting DER-106 to DER-138.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_separation_needs_mention_verification.json.",
        "missing_mutation": "Mutation: Extend the 16 statement mutants in tests/test_separation_needs_mention_mutations.py with mutants that drop each remaining hypothesis in turn.",
    },
    "DER-139": {
        "soundness": "Verified across 17 Lean theorems in WitnessedDifference.RungSuccessionCount under propext and Quot.sound, no Classical.choice (axiom tally {\"{Quot.sound, propext}\": 10, \"{propext}\": 7}). Main statements: changes_eq_size_sub, changes_le_admitting_le_every, every_not_given_base, admitting_not_given_base, changing_not_of_regime, no_return. Independent adversarial review: 2 findings (0 high, 0 medium, 2 low), addressed in a fix round and rechecked; final status PLAUSIBLE.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: The legacy Nat changes is RungRoundCounts.changes; WdpBatch11.changingCount (Option) is tied by changingCount_eq_changes (RungRoundCounts) and changingCount_eq_size_diff; The exact law is cited from RungRoundCounts, not restated; Non-definability is stated as negative existentials over every F of the stated arguments, not as the concrete equalities of WdpBatch11.rung6; no_return is derived from the exact law, not from the class-level statement; it needs no Clean hypothesis.",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host, M3_step_history_dynamics, S5_additive_cost_target, chosen reading of a round: CHANGING (regime differs), chosen carrier RungRegime with rungElems counting list entries as listed, DecidableEq RungRegime derived in WdpBatch9, non-definability excludes only functions of the stated arguments. Not carried or left open: size_step and size_replay_mono are cited duplicates, not restated; no growth and rest split here (RungRoundCounts); no minimum or lower bound is stated.",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of RungSuccessionCount; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting DER-106 to DER-139.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_rung_succession_count_verification.json.",
        "missing_mutation": "Mutation: Extend the 15 statement mutants in tests/test_rung_succession_count_mutations.py with mutants that drop each remaining hypothesis in turn.",
    },
    "DER-140": {
        "soundness": "Verified across 24 Lean theorems in WitnessedDifference.BinaryVisibility under propext and Quot.sound, no Classical.choice (axiom tally {\"none\": 1, \"{Quot.sound, propext}\": 21, \"{propext}\": 2}). Main statements: wfCtx_binary, separable_iff_visible, collapsed_iff_not_visible, visible_iff_rows_columns, A_separable, unary_form_not_visible, ternary_form_not_visible. Independent adversarial review: 5 findings (0 high, 1 medium, 4 low), addressed in a fix round and rechecked; final status PLAUSIBLE.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: Exhibits are stated on RungRegime with a chosen link and self-instance rather than on the legacy encoded finite setting; the encoding is not carried; collapsed_iff_not_visible is derived from RungIso collapsed_iff_not_separable to stay constructive; Engine statements (Fire, IsMin, validResponse, seed_embeds) of the legacy file are left out as the spec asks.",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host, M2_indexed_context_family, chosen carrier RungRegime on Nat data, arity hypothesis Binary (every form has arity two), well-formed context grammar wfCtx of RungIso, two-point exhibit regimes chosen and decided. Not carried or left open: Magnification-dependent engine minima and seed embedding of the legacy file; legacy encode of a finite setting and the A / W predicates of its primitive core; A_no_fire (engine statement); selfOnly_visible, linkOnly_visible, selfAndLink_visible (encoded-setting exhibits of the legacy Visible.lean): not carried, since the encoding of a finite setting is not carried.",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of BinaryVisibility; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting DER-106 to DER-140.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_binary_visibility_verification.json.",
        "missing_mutation": "Mutation: Extend the 21 statement mutants in tests/test_binary_visibility_mutations.py with mutants that drop each remaining hypothesis in turn.",
    },
    "DER-141": {
        "soundness": "Verified across 67 Lean theorems in WitnessedDifference.RungAutomorphismMeet under propext and Quot.sound, no Classical.choice (axiom tally {\"none\": 5, \"{Quot.sound, propext}\": 35, \"{propext}\": 27}). Main statements: inst_meet, rule_meet, req_meet, inst_meet_after, rule_meet_after, req_meet_after, datum_lift, form_lift. Independent adversarial review: 7 findings (0 high, 4 medium, 3 low), addressed in a fix round and rechecked; final status VERIFIED.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: Iso, isoRefl and sortPair are cited from RungIso, not redefined (the legacy IsoKernel is a copy of the sealed one); Each kind has two iff statements (before: survives iff fixes; after: fixes iff same maps as an automorphism before) and an agreement core, in place of the legacy three one-direction facts per kind; Loss and gain witnesses use Agrees (maps equal on admitted data and forms only), which excludes more cases than the legacy SameMaps; gained is stated as: an automorphism of the regime after that no automorphism before agrees with; supply_keeps is true by the definition of stepRung (the step returns r); kept as a short lemma tied to the step, not counted as a result; datum_lift and form_lift take a stepRung hypothesis in place of the legacy addDatum and addForm, and conclude an extension that agrees with the given automorphism and fixes the new index; The meet hypotheses are admitted form and arguments (the stepRung guard minus the arity equation, which no proof reads); the meet before needs no wf of r, the meet after needs wf r; The lifts and the three meet-after theorems take exactly the clauses read (instance arguments and requirement bounds; form in range or no arguments; one or two clauses per meet-after), with _of_wf corollaries for wf r. The lifts also state the untouched maps equal as functions, as in the source; Fixtures isolate each clause that is read; wf's arity clause and forms >= 1 clause are read by no theorem.",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host, M2_indexed_context_family, M3_step_history_dynamics, chosen carrier RungRegime with Nat indices and list components, DecidableEq on instances, rules and requirements through insertNew, supplied Iso values (built here only from fixers, from automorphisms after, by extFix, and in fixtures), chosen readout of fixes: instImg e = e, fmap f = f, sortPair image q = q, survival read as equal four maps; agreement read as equal maps on admitted ranges, stepRung guards read for the lifts and the add-regime lemmas. Not carried or left open: counts of automorphisms (only WdpBatch10 S3 count exists for admitInst); composition of several events along a history; the arity equation of the admitInst guard is not read by any proof here.",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of RungAutomorphismMeet; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting DER-106 to DER-141.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_rung_automorphism_meet_verification.json.",
        "missing_mutation": "Mutation: Extend the 33 statement mutants in tests/test_rung_automorphism_meet_mutations.py with mutants that drop each remaining hypothesis in turn.",
    },
    "DER-142": {
        "soundness": "Verified across 13 Lean theorems in WitnessedDifference.LawfulDiagonal under propext and Quot.sound, no Classical.choice (axiom tally {\"{Quot.sound, propext}\": 11, \"{propext}\": 2}). Main statements: tower_persists_operational, opDiag_not_lawful, lawful_escape_iff, lawful_no_escape, diagEvent_supp_agrees_with_step. Independent adversarial review: 4 findings (1 high, 2 medium, 1 low), addressed in a fix round and rechecked; final status VERIFIED.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: opDiag_not_lawful holds for every code list and evaluator; the legacy needs a code at index 0, and the empty list is handled because the identity on worlds is not lawful (step admits a token); indexWorld is built on genesis from InternalMetatheory instead of the legacy record; The diagEvent lemma is stated as diagEvent_supp_agrees_with_step, a rfl-level lemma kept because the unit asks for it; it states only the agreement of diagEvent with step in supp at that point.",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host, Lawful: chosen readout supp, support agreement with the declared step, chosen carrier indexWorld i with data List.range i, supplied code type C and evaluators ev, chosen appended datum 0 in opDiag. Not carried or left open: no_closed_self_interpreter, diag_not_member, membership_vs_knowledge: duplicates of DER-17, legacy Institution carriers absent; DiagonalFlip not imported: the support difference is a pointwise length comparison, not a row inequality; the open denotational bridge stays OPEN.",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of LawfulDiagonal; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting DER-17 to DER-142.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_lawful_diagonal_verification.json.",
        "missing_mutation": "Mutation: Extend the 11 statement mutants in tests/test_lawful_diagonal_mutations.py with mutants that drop each remaining hypothesis in turn.",
    },
    "DER-143": {
        "soundness": "Verified across 46 Lean theorems in InterpreterVerdict under propext and Quot.sound, no Classical.choice (axiom tally {\"none\": 5, \"{Quot.sound, propext}\": 41}). Main statements: interp_not_step, supp_ne_of_quiescent_ne, lawful_unique_at, rstep_not_lift, vsep_cotrans, vsep_uncoded, collapse_obstructed, coded_pair_not_vsep. Independent adversarial review: 5 findings (0 high, 2 medium, 3 low), addressed in a fix round and rechecked; final status PLAUSIBLE.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: aligned_coded_equals_uncoded and aligned_no_verdict are definitional (rfl) and not carried; vsep_uncoded_iff and aligned_trajectory are carried instead; FidelityObstruction, obstruction_under_irrefl, Cotrans and WF are defined here since Omega has none; obstruction_under_irrefl is a thin wrapper of PrimitiveDifference.identified_witness_violates_irrefl; lawful_unique_at is conditional on the admitted laws Interprets and Quotes; lawful_unique adds funext; guardsPass for refuse also includes the refusals duplicate test, so codes_agree_of_guardsPass holds for it; wf_interpStep is derived directly for the require case because Omega has no wf_step; Added the link to LawfulDiagonal: interp_kernel_lawful and lawful_interp_forces_guard relate verdict separation to support-lawfulness; The sealed PrimitiveCore setting (boundary_A to boundary_F, declared_le_derived), the closure-family verdict (nextFamily, twoWorld) and Reading-based identification statements are not carried; vsep_uncoded_iff is the unfolding of VSep at meaning none; the conjunct k != m is automatic (docstring says so).",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host, laws Interprets and Quotes as admitted definitions (uniqueness is conditional on them), funext for the function form of the uniqueness, chosen carrier Option ConstitutionDesc and RWorld, quiescence as the only verdict read, chosen collection guardsPass, chosen invariant WF, chosen concrete accWorld and its 5-event history, quantifier over step functions is a metatheory schema. Not carried or left open: rstep_self_description (cited: InternalMetatheory.interp_describe); PrimitiveCore setting candidates A Bs Bc D F and declared_le_derived (sealed module absent from Omega); closure-family verdict nextFamily_blind_at_genesis, family_reads_guard, interp_not_step_family; identification_changes_quiescence and identification_with_step_changes_quiescence (content is rstep_not_lift); single-guard decided facts accWorld_kernel_rejects, accWorld_guard_decides, accWorld_step_fixed, genesis_witness_guard_decides; locatedness of VSep; evaluators of other types; the open denotational bridge.",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of InterpreterVerdict; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting DER-17 to DER-143.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/interpreter_verdict_verification.json.",
        "missing_mutation": "Mutation: Extend the 30 statement mutants in tests/test_interpreter_verdict_mutations.py with mutants that drop each remaining hypothesis in turn.",
    },
    "DER-144": {
        "soundness": "Verified across 56 Lean theorems in WitnessedDifference.FeedbackRecordCost under propext and Quot.sound, no Classical.choice (axiom tally {\"none\": 16, \"{Quot.sound, propext}\": 32, \"{propext}\": 8}). Main statements: step16_proj, step16_potential_step, fewest_changes16, no_fall_on_shortest, admission_not_cheaper, size_is_cost_iff_empty_record, remove_admit_same, exchange_symmetry. Independent adversarial review: 6 findings (0 high, 1 medium, 5 low), addressed in a fix round and rechecked; final status VERIFIED.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: Record is a list of pairs (count = occurrences) instead of a Nat-valued function with Finset support; the order of lists is data, so statements are about states with exactly those lists; Potential, parity and the no-fall statements need no WF hypothesis here, because the list constructors carry the membership they need; WF is used for the projection, preservation and the upper bound; remove_admit_same is stated up to List.Perm (Alike), since the removed atom need not be at the head of the list; the source states an equality of multiplicity functions; The source's fewest_changes16_of_empty_record becomes an iff over well-formed states (size_is_cost_iff_empty_record); admission_costs_three is reworded per the verifier: no statement says costs three; ara16 costs 2 and the four-change route ends in an admission; Relations are the two-constructor Rel of PairExcessCost instead of Bool; The projection targets the ninth Step (PairExcessCost.Step), as in the source, not AdmissionCount.Step; remove_admit_other_ne_direct is carried as remove_admit_other_not_direct_after (compared after the removal, no hypothesis); the start-state comparison remove_admit_other_not_direct needs a in A and is an extra statement.",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host, S5_additive_cost_target, M3_step_history_dynamics, record reading C-R1: a per-pair count carried on the state, chosen as a list of pairs with finite support given by the list, admission typed as a fourth kind of assertion addition with precondition that the pair is recorded, sum reading of identification applied to the record (every recorded pair kept after gluing), two relations encoded as the two-constructor type Rel, DecidableEq on RSt, list order is data; Alike compares up to List.Perm, cost measure: number of changes (Reach16 index). Not carried or left open: A map from RSt to the aggregate totals of AdmissionCount (its Step, potential_is_exact_aggregate_minimum) is new mathematics and is not carried; AdmissionCount is not imported; Source results after the minimum are not carried: has_term_criterion_fails16, one_way16, cycles, admit_remove_unbounded, reach16_admit_all, results_pair16, reach16_empty_iff, first_change_adds_term16, identify_addTerm16; Source clearing_is_a_kind16, admitted_leftover_is_the_assertion, record_moved_only_by_removal_and_admission, twoBoth16 are not carried.",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of FeedbackRecordCost; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting DER-99 to DER-144.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_feedback_record_cost_verification.json.",
        "missing_mutation": "Mutation: Extend the 22 statement mutants in tests/test_feedback_record_cost_mutations.py with mutants that drop each remaining hypothesis in turn.",
    },
    "DER-145": {
        "soundness": "Verified across 31 Lean theorems in WitnessedDifference.FeedbackRecordReach under propext and Quot.sound, no Classical.choice (axiom tally {\"none\": 7, \"{Quot.sound, propext}\": 20, \"{propext}\": 4}). Main statements: one_way16, has_term_criterion_fails16, cycle2_term, cycle2_assert, unbounded_term, unbounded_assert, add_remove_ne16, no_cycle_at_empty16. Independent adversarial review: 2 findings (0 high, 2 medium, 0 low), addressed in a fix round and rechecked; final status PLAUSIBLE.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: The mass and result16_iff statements are cited from FeedbackRecordCost instead of restated, since that module already states them; cycle2_assert is stated for a state whose assertion list has a head, with exact return to the same state; every state with an assertion has a head, so this covers all of them (cycle2_of_assertion). For a non-head assertion the return is only up to list order (remove_admit_same of FeedbackRecordCost); results_pair16 is stated with two lists of pairs on the same n terms instead of two multiplicity maps with equal term sets; admit_remove_unbounded is the case ara16 of unbounded_assert (ara16_cycles); The empty-state facts (no_cycle_at_empty16, no_return_to_empty16) are added; they are not in the source file; The source's cycle2_16 needs WF; cycle2_term drops it (other routes cover non-well-formed states); the add-term route cycle2_term_route keeps WF and term_cycle_route_needs_wf shows only that route needs it.",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host, M3_step_history_dynamics, S0_lean_core_host, M3_step_history_dynamics, record as a list of pairs, count by occurrences (reading C-R1), admission typed as a fourth kind of assertion addition with the pair recorded, sum reading of identification on the record, relations as the type Rel, DecidableEq on RSt and list order as data. Not carried or left open: reach16_admit_all, reach16_swap, result16_swap are not carried; No map to AdmissionCount totals is carried and AdmissionCount is not imported; results_pair16 is not stated over multiplicity maps.",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of FeedbackRecordReach; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting DER-70 to DER-145.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_feedback_record_reach_verification.json.",
        "missing_mutation": "Mutation: Extend the 17 statement mutants in tests/test_feedback_record_reach_mutations.py with mutants that drop each remaining hypothesis in turn.",
    },
    "DER-146": {
        "soundness": "Verified across 33 Lean theorems in WitnessedDifference.IdentificationUndo under propext and Quot.sound, no Classical.choice (axiom tally {\"none\": 6, \"{Quot.sound, propext}\": 25, \"{propext}\": 2}). Main statements: undone_identify_iff_bare, identify_clearable_iff, identify_uncleared_iff, removal_clearable, twoEmpty_identify_restored, twoBetween_not_undone. Independent adversarial review: 8 findings (0 high, 0 medium, 8 low), addressed in a fix round and rechecked; final status PLAUSIBLE.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: Multiplicity functions become lists of atoms; Renaming ignores list order and renames terms by a bijection of 0..n-1 with explicit inverse, in place of Equiv.Perm of all terms; The criterion is stated without well-formedness of the start state (the proof does not use it); removal_clearable does use it and removal_needs_wf is its decided countermodel; The proof of the direction undone implies bare counts distinct terms of the endpoint list instead of the legacy bare-count invariant; the statement is the same; The legacy noncomputable classifier leftoverOf is a relation Leftover.holds; totality is not stated because it needs excluded middle on Undone; identify_twoEmpty_restored is exact in the legacy as here; the Equiv.refl is in leftover_identify_twoEmpty; For states with terms outside 0..n-1 the bijection of Renaming constrains only 0..n-1.",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host, M3_step_history_dynamics, reading C-L1: cleared means undone by one later change (chosen), chosen carrier St of PairExcessCost with DecidableEq, chosen renaming: bijection of 0..n-1 with supplied inverse, any assertion order, sum reading of identification inherited from PairExcessCost. Not carried or left open: totality of the leftover classification as a function; legacy open item O2 (swap invariance of the classification); comparison of the legacy program bare_criterion with the criterion is not run here; restoration by two or more changes; IMG-09 irreversibility reading, mentioned in text only.",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of IdentificationUndo; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting DER-99 to DER-146.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_identification_undo_verification.json.",
        "missing_mutation": "Mutation: Extend the 19 statement mutants in tests/test_identification_undo_mutations.py with mutants that drop each remaining hypothesis in turn.",
    },
    "DER-147": {
        "soundness": "Verified across 25 Lean theorems in WitnessedDifference.CarryingMapObstruction under propext and Quot.sound, no Classical.choice (axiom tally {\"none\": 4, \"{Quot.sound, propext}\": 21}). Main statements: Reach.carries, obstruction_persists, identify_images_obstructed, Step3.ne_remove, removal_answer_unreachable, split_mono, least_split_mono. Independent adversarial review: 7 findings (0 high, 4 medium, 3 low), addressed in a fix round and rechecked; final status VERIFIED.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: Finite sets are replaced by lists and the removal of an assertion by a membership relation (Removes), so list order and repetition do not matter; Reach carries no step count; the legacy index is dropped because no statement uses it; Step3.ne_remove is stated for every removed pair p, as the source does, over the extensional Removes; removal_answer_unreachable takes the removal outcome as an existential over an extensional removal, a slightly more general form than the source's concrete removal; The start-legal hypothesis of identify_images_obstructed and removal_answer_unreachable is dropped (never read); identify_images_obstructed concludes an Image loop on t.Rel; equality of states is used only for the removal outcome; Legality along a sequence is stated as an iff (Reach.legal_iff), added to make the removal-only repair content explicit; The least split number is stated through a lower-bound statement (LeastSplit, least_split_mono) with no search; the source only has the existence form.",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host, M3_step_history_dynamics, chosen carrier: term list, assertion list of Nat pairs, two names, DecidableEq Nat inside merge, Step3 and Reach as the declared change system, colouring of all of Nat (c : Nat -> Fin k), not only of the terms present, removal stated extensionally by membership. Not carried or left open: names_apart, arb_persists, bra_persists, two_terms, Reach3.legal/wf/nonempty and Step3.toStep of the source are not carried; well-formedness and legality inheritance of Step3.wf is not carried beyond legality; a lower bound on the split number by clique size is OPEN; no step count in Reach.",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of CarryingMapObstruction; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting DER-87 to DER-147.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_carrying_map_obstruction_verification.json.",
        "missing_mutation": "Mutation: Extend the 17 statement mutants in tests/test_carrying_map_obstruction_mutations.py with mutants that drop each remaining hypothesis in turn.",
    },
    "DER-148": {
        "soundness": "Verified across 103 Lean theorems in WitnessedDifference.FilledMarkCost under propext and Quot.sound, no Classical.choice (axiom tally {\"none\": 15, \"{Quot.sound, propext}\": 71, \"{propext}\": 17}). Main statements: fcost_eq, tcost_eq, identify_two_filled_even, parity_fails, told_iff, not_told_cases, filled_persists, filled_reach_iff. Independent adversarial review: 5 findings (0 high, 2 medium, 3 low), addressed in a fix round and rechecked; final status PLAUSIBLE.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: told_iff is stated through WdpBatch4.TermBalances24 of the excess table, not the source's balRec on atom counts; not_told_cases is stated with the named disjunction ThreeKinds; its first kind also says one filling tells (the source's told_after_fill) and its last two say no filling tells (the source's never_told_of_loops_zero); FSame and TSame read the sameness of marks on the present terms, as GaugeCostDistance does for Same3; WdpBatch4.same24_balances_iff ranges over whole excess functions and is cited, not applied; seed23_criterion_fails_iff states the failure of the seed-23 criterion as an iff; the source twentythird_criterion_fails is the single instance oneFilled_not_reach; i2_unfills states the filled set after identifying under reading C-I2 beside the C-I1 value; there is no C-I2 change relation, and reading C-I3 is not carried; Seed 25 fill is given a triple already written from its least term (as Source25PairTransport.stepWith enables fillings); the source normalises at filling. Cost and reach statements are unchanged; Terms are named as given: the source's renaming of terms is not read or carried, so 'every writing' means every state of the result with term numbers fixed; Seed 25 states are on the PairExcessCost carrier with Tri and dedup, not on Source25PairTransport.State; its carry matches C-I1 in dropping degenerate triples; fcost_eq, fcost_exists, fcost_bare, fill_cost are stated with only the assertions half of well-formedness (marks beyond the terms are invisible); fcost_eq_of_wf keeps the full form.",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host, S5_additive_cost_target, M3_step_history_dynamics, chosen carrier PairExcessCost.St extended by a Bool predicate on terms (seed 24) or a list of triples Tri (seed 25), reading C-inh (ninth seed states and changes), via GaugeCostDistance, reading C-F1: filling marks a term (or triple) and asserts nothing, reading C-O1: a filled triple is written from its least term; fill is given it so, reading C-I1: identification carries the marks (merged term filled if either was; degenerate triples dropped, duplicates merged), chosen readout: the integer excess of a loop; Told defined from it, DecidableEq on atoms and on Tri, well-formedness (FSt.WF, TSt.WF, or P.st.WF for the cost of filled terms) as standing hypotheses. Not carried or left open: OWED: the carrier translation between the GaugeCostDistance least shift sum over ordered pairs and Phi_1 on edge cochains; neither assumed nor stated here; Step24.cost_le, Step25.cost_le, shortest24, Step24.not_same24, Step25.not_same, Cost24.congr, Cost25.congr, Same24.fill, Same25.fill; rewriting of the terms (Twentyfourth/Rename.lean, Twentyfifth/Rename.lean) and the exchange of the two relations; seed-25 Balance, Blind, Map and Record files; cost25_embed_iff; reach25_mutual; reading C-I3 (never filled) and a C-I2 change relation; no fixture for the marks half of the target in filled_reach_iff, nor the triples half of the target in triple_reach_iff.",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of FilledMarkCost; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting DER-97 to DER-148.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_filled_mark_cost_verification.json.",
        "missing_mutation": "Mutation: Extend the 28 statement mutants in tests/test_filled_mark_cost_mutations.py with mutants that drop each remaining hypothesis in turn.",
    },
    "DER-149": {
        "soundness": "Verified across 84 Lean theorems in WitnessedDifference.AdditiveReachContainment under propext and Quot.sound, no Classical.choice (axiom tally {\"none\": 25, \"{Quot.sound, propext}\": 57, \"{propext}\": 2}). Main statements: reach_iff_contains, exact_length, reach_no_return, reach4_iff_contains, exact_length4, reach4_iff_reach. Independent adversarial review: 7 findings (0 high, 2 medium, 5 low), addressed in a fix round and rechecked; final status PLAUSIBLE.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: Finset and Equiv.Perm carrier restated as Bool and Nat valued functions with an explicit bound N on support, so equality of reached states is real equality; Legacy WF is split: closure kept, name clauses dropped (unused), bound clause added (needed, big_term_unreachable); The source WF hypothesis of reach4_iff is dropped: size here sums over the whole bounded grid; restricted_size_jump shows the legacy-style size needs it; No hypothesis on the source is used in any iff; the legacy third seed needs none either; reach4_iff_reach asks simplicity of source and target, legality and closure of the target; Counted raise may repeat an assertion already present (as in the legacy); the third seed requires a new assertion; reach4_iff_reach adds Legal4 and Wf4 on the target over the legacy reach4_iff_reach2.",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host, M1_carrier_multiplicity, M3_step_history_dynamics, S5_additive_cost_target, chosen carrier Bool and Nat valued functions with explicit bound N, size measure as bounded structural sums, DecidableEq on Nat, M1_carrier_multiplicity: multiplicities on assertions in the counted seed, M3_step_history_dynamics: step sequences with step counts. Not carried or left open: up to writing iff some embedding (legacy Rename.lean): needs a renaming notion, NOT_CARRIED; OWE-04 (M1 carrier multiplicity) is not discharged; worked example only; name clause of the legacy WF; unbounded support (the carrier is bounded by N).",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of AdditiveReachContainment; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting DER-18 to DER-149.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_additive_reach_containment_verification.json.",
        "missing_mutation": "Mutation: Extend the 34 statement mutants in tests/test_additive_reach_containment_mutations.py with mutants that drop each remaining hypothesis in turn.",
    },
}

_LEGACY_WAVE3_ADV2 = {
    "DER-122": {
        "id": "DER-122",
        "code": "L57-PROBE-ACQUISITION-COST-EXACT",
        "layer": "3_POST_SEAL_SEPARATION_AND_RETENTION",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Probe Acquisition: Exact n(n-1)/2 Worst-Case Cost, Lower Bound and Complete-Table Sufficiency",
        "current_coverage": {
            "lean_theorems_count": 32,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_probe_acquisition_mutations.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 4,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of ProbeAcquisition in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-101.",
            "Receipt integration tests on docs/wdp_probe_acquisition_verification.json.",
            "Admission integration tests for S0_lean_core_host, S5_additive_cost_target.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_probe_acquisition_mutations.py.",
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of ProbeAcquisition.",
            "Lean theorem removal tests on WitnessedDifference.ProbeAcquisition.",
            "Fixture table perturbation tests.",
        ],
    },
    "DER-123": {
        "id": "DER-123",
        "code": "L57-SCOPED-AUTHORIZATION-ASSERT-DEMUR",
        "layer": "6_WDP_CANONICAL_CHAPTER",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Assert Or Demur Policy, Scoped Authorization, Determination Not Truth and Pair Claim Outcomes",
        "current_coverage": {
            "lean_theorems_count": 35,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_scoped_authorization_mutations.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 4,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of ScopedAuthorization in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-101.",
            "Receipt integration tests on docs/wdp_scoped_authorization_verification.json.",
            "Admission integration tests for S0_lean_core_host.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_scoped_authorization_mutations.py.",
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of ScopedAuthorization.",
            "Lean theorem removal tests on WitnessedDifference.ScopedAuthorization.",
            "Fixture table perturbation tests.",
        ],
    },
    "DER-124": {
        "id": "DER-124",
        "code": "L57-REGIME4-UNCOLLAPSE-MENTION-FLOOR",
        "layer": "3_POST_SEAL_SEPARATION_AND_RETENTION",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Regime4 Uncollapse by Mention, Re-collapse Against Requirements, Family Criterion and Genesis Two-Item Floor",
        "current_coverage": {
            "lean_theorems_count": 49,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_regime4_uncollapse_mutations.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 7,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of Regime4Uncollapse in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-105.",
            "Receipt integration tests on docs/wdp_regime4_uncollapse_verification.json.",
            "Admission integration tests for S0_lean_core_host, M2_indexed_context_family, S5_additive_cost_target.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_regime4_uncollapse_mutations.py.",
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of Regime4Uncollapse.",
            "Lean theorem removal tests on WitnessedDifference.Regime4Uncollapse.",
            "Fixture table perturbation tests.",
        ],
    },
    "DER-125": {
        "id": "DER-125",
        "code": "L57-PATH-DEPENDENT-COST-ADDITIVE-VS-EXACT",
        "layer": "6_WDP_CANONICAL_CHAPTER",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Additive Versus Exact Costs, Commit-Span Countermodel, and a Minimal Closed-Not-Exact Passage Machine",
        "current_coverage": {
            "lean_theorems_count": 35,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_path_dependent_cost_mutations.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 3,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of PathDependentCost in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from TFQ-0699.",
            "Receipt integration tests on docs/wdp_path_dependent_cost_verification.json.",
            "Admission integration tests for S0_lean_core_host, S5_additive_cost_target.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_path_dependent_cost_mutations.py.",
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of PathDependentCost.",
            "Lean theorem removal tests on WitnessedDifference.PathDependentCost.",
            "Fixture table perturbation tests.",
        ],
    },
    "DER-126": {
        "id": "DER-126",
        "code": "L57-PREFIX-THREADS-TWIN-QUOTIENT-ORBIT-PERIODICITY",
        "layer": "6_WDP_CANONICAL_REPLAY_AND_BRIDGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Prefix Threads, Even Subsystem, Twin Quotient and Orbit Eventual Periodicity",
        "current_coverage": {
            "lean_theorems_count": 43,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_prefix_threads_mutations.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 5,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of PrefixThreads in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from TFQ-0553.",
            "Receipt integration tests on docs/wdp_prefix_threads_verification.json.",
            "Admission integration tests for S0_lean_core_host, S5_additive_cost_target.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_prefix_threads_mutations.py.",
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of PrefixThreads.",
            "Lean theorem removal tests on WitnessedDifference.PrefixThreads.",
            "Fixture table perturbation tests.",
        ],
    },
    "DER-127": {
        "id": "DER-127",
        "code": "L57-SIMULATION-CYCLE-COLLAPSE-COUNTER-ENCODING",
        "layer": "6_WDP_CANONICAL_REPLAY_AND_BRIDGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Simulation Into a Monotone Host: Cycle Core Collapse, Register Counter-Encoding and Observation Constancy",
        "current_coverage": {
            "lean_theorems_count": 41,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_simulation_cycle_collapse_mutations.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 4,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of SimulationCycleCollapse in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-18.",
            "Receipt integration tests on docs/wdp_simulation_cycle_collapse_verification.json.",
            "Admission integration tests for S0_lean_core_host, M3_step_history_dynamics.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_simulation_cycle_collapse_mutations.py.",
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of SimulationCycleCollapse.",
            "Lean theorem removal tests on WitnessedDifference.SimulationCycleCollapse.",
            "Fixture table perturbation tests.",
        ],
    },
    "DER-128": {
        "id": "DER-128",
        "code": "L57-FOOTPRINT-COMMUTATION-ADAPTER",
        "layer": "4_LOCAL_GLOBAL_AND_L1_GEOMETRY",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Footprint-Derived Commuting Squares, Their Failure on the Tape, and the Adapter to Guarded Swap",
        "current_coverage": {
            "lean_theorems_count": 52,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_footprint_commutation_mutations.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 4,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of FootprintCommutation in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-42.",
            "Receipt integration tests on docs/wdp_footprint_commutation_verification.json.",
            "Admission integration tests for S0_lean_core_host, M3_step_history_dynamics.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_footprint_commutation_mutations.py.",
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of FootprintCommutation.",
            "Lean theorem removal tests on WitnessedDifference.FootprintCommutation.",
            "Fixture table perturbation tests.",
        ],
    },
    "DER-129": {
        "id": "DER-129",
        "code": "L57-CANCELLATION-CERTIFICATE-DOMINATION",
        "layer": "6_WDP_CANONICAL_REPLAY_AND_BRIDGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Cancellation Certificate on Integer Lists Exists Exactly When Per-Magnitude Domination Holds",
        "current_coverage": {
            "lean_theorems_count": 28,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_cancellation_certificate_mutations.py",
                "scripts/check_certificate_refusal.py",
                "tests/test_check_certificate_refusal.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 3,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of CancellationCertificate in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-71.",
            "Receipt integration tests on docs/wdp_cancellation_certificate_verification.json.",
            "Admission integration tests for S0_lean_core_host.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_cancellation_certificate_mutations.py.",
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of CancellationCertificate.",
            "Lean theorem removal tests on WitnessedDifference.CancellationCertificate.",
            "Fixture table perturbation tests.",
        ],
    },
    "DER-130": {
        "id": "DER-130",
        "code": "L57-FAMILY-CLOSURE-NATURALITY-BASE",
        "layer": "4_LOCAL_GLOBAL_AND_L1_GEOMETRY",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Family Closure Leaves the Natural-Section Obligation Unchanged, With the Presentation-Family Base",
        "current_coverage": {
            "lean_theorems_count": 28,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_family_closure_naturality_mutations.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 2,
            "outgoing_edge_count": 2,
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of FamilyClosureNaturality in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-15.",
            "Receipt integration tests on docs/wdp_family_closure_naturality_verification.json.",
            "Admission integration tests for S0_lean_core_host.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_family_closure_naturality_mutations.py.",
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of FamilyClosureNaturality.",
            "Lean theorem removal tests on WitnessedDifference.FamilyClosureNaturality.",
            "Fixture table perturbation tests.",
        ],
    },
    "DER-131": {
        "id": "DER-131",
        "code": "L57-FAMILY-EMBEDDING-SECTION-IFF",
        "layer": "4_LOCAL_GLOBAL_AND_L1_GEOMETRY",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Flat Family Embeds Into Heterogeneous Family With Natural-Section Existence Preserved Both Ways",
        "current_coverage": {
            "lean_theorems_count": 13,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_family_embedding_mutations.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 3,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of FamilyEmbedding in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-15.",
            "Receipt integration tests on docs/wdp_family_embedding_verification.json.",
            "Admission integration tests for S0_lean_core_host.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_family_embedding_mutations.py.",
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of FamilyEmbedding.",
            "Lean theorem removal tests on WitnessedDifference.FamilyEmbedding.",
            "Fixture table perturbation tests.",
        ],
    },
    "DER-132": {
        "id": "DER-132",
        "code": "L57-NATURAL-SECTION-HOLONOMY-FOREST-CRITERION",
        "layer": "4_LOCAL_GLOBAL_AND_L1_GEOMETRY",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Many-Object Natural Sections: Walk Transport, Forest Generator Criterion and Holonomy Criterion with Hop Fixtures",
        "current_coverage": {
            "lean_theorems_count": 49,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_natural_section_holonomy_mutations.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 4,
            "outgoing_edge_count": 1,
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of NaturalSectionHolonomy in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-15.",
            "Receipt integration tests on docs/wdp_natural_section_holonomy_verification.json.",
            "Admission integration tests for S0_lean_core_host.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_natural_section_holonomy_mutations.py.",
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of NaturalSectionHolonomy.",
            "Lean theorem removal tests on WitnessedDifference.NaturalSectionHolonomy.",
            "Fixture table perturbation tests.",
        ],
    },
    "DER-133": {
        "id": "DER-133",
        "code": "L57-CHORD-SQUARE-REPAIR-PRICE",
        "layer": "4_LOCAL_GLOBAL_AND_L1_GEOMETRY",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Chord Square Natural Section Iff Both Faces Flat, Outer-Blind Countermodel, and the Support-Mass Repair Price 0 / 1 / 2",
        "current_coverage": {
            "lean_theorems_count": 53,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_chord_square_repair_price_mutations.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 5,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of ChordSquareRepairPrice in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-51.",
            "Receipt integration tests on docs/wdp_chord_square_repair_price_verification.json.",
            "Admission integration tests for S0_lean_core_host, S5_additive_cost_target.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_chord_square_repair_price_mutations.py.",
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of ChordSquareRepairPrice.",
            "Lean theorem removal tests on WitnessedDifference.ChordSquareRepairPrice.",
            "Fixture table perturbation tests.",
        ],
    },
    "DER-134": {
        "id": "DER-134",
        "code": "L57-RUNG-ROUND-COUNTS-GROWTH-REST-SPLIT",
        "layer": "6_WDP_CANONICAL_REPLAY_AND_BRIDGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "RungRegime History Round Counts: Growth and Rest Split, No Return and Recurrence on a Clean Base, Naming Bounds",
        "current_coverage": {
            "lean_theorems_count": 51,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_rung_round_counts_mutations.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 4,
            "outgoing_edge_count": 1,
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of RungRoundCounts in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-106.",
            "Receipt integration tests on docs/wdp_rung_round_counts_verification.json.",
            "Admission integration tests for S0_lean_core_host, M2_indexed_context_family, M3_step_history_dynamics.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_rung_round_counts_mutations.py.",
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of RungRoundCounts.",
            "Lean theorem removal tests on WitnessedDifference.RungRoundCounts.",
            "Fixture table perturbation tests.",
        ],
    },
    "DER-135": {
        "id": "DER-135",
        "code": "L57-GENESIS-ISO-TRANSPORT-ORBIT-READINGS",
        "layer": "6_WDP_CANONICAL_REPLAY_AND_BRIDGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Orbit and Requirement Readings Carried Along the Regime Isomorphism: E1, E3, E4, E8 Invariance and the Genesis Pair of Reading L",
        "current_coverage": {
            "lean_theorems_count": 34,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_genesis_iso_transport_mutations.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 5,
            "outgoing_edge_count": 1,
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of GenesisIsoTransport in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-106.",
            "Receipt integration tests on docs/wdp_genesis_iso_transport_verification.json.",
            "Admission integration tests for S0_lean_core_host, M2_indexed_context_family.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_genesis_iso_transport_mutations.py.",
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of GenesisIsoTransport.",
            "Lean theorem removal tests on WitnessedDifference.GenesisIsoTransport.",
            "Fixture table perturbation tests.",
        ],
    },
    "DER-136": {
        "id": "DER-136",
        "code": "L57-STAKE-DEMAND-INERTIA-WF-CONTEXTS",
        "layer": "6_WDP_CANONICAL_REPLAY_AND_BRIDGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Stake Demand Locality and Inertia of Supply, Impose and Form Admission over Well-Formed Contexts, with Inert-Run First-Demand Index",
        "current_coverage": {
            "lean_theorems_count": 27,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_stake_demand_inertia_mutations.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 4,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of StakeDemandInertia in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-106.",
            "Receipt integration tests on docs/wdp_stake_demand_inertia_verification.json.",
            "Admission integration tests for S0_lean_core_host, M2_indexed_context_family, M3_step_history_dynamics.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_stake_demand_inertia_mutations.py.",
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of StakeDemandInertia.",
            "Lean theorem removal tests on WitnessedDifference.StakeDemandInertia.",
            "Fixture table perturbation tests.",
        ],
    },
    "DER-137": {
        "id": "DER-137",
        "code": "L57-TWO-NESS-FLOOR-AND-STEP-KEEP",
        "layer": "6_WDP_CANONICAL_REPLAY_AND_BRIDGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Two-Ness Floor of Four Events Over All Accepted Histories, Step Keep and Loss, and Representative Lists",
        "current_coverage": {
            "lean_theorems_count": 36,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_two_ness_floor_mutations.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 5,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of TwoNessFloor in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-106.",
            "Receipt integration tests on docs/wdp_two_ness_floor_verification.json.",
            "Admission integration tests for S0_lean_core_host, M2_indexed_context_family, M3_step_history_dynamics, S5_additive_cost_target.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_two_ness_floor_mutations.py.",
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of TwoNessFloor.",
            "Lean theorem removal tests on WitnessedDifference.TwoNessFloor.",
            "Fixture table perturbation tests.",
        ],
    },
    "DER-138": {
        "id": "DER-138",
        "code": "L57-SEPARATION-NEEDS-MENTIONING-INSTANCE",
        "layer": "6_WDP_CANONICAL_REPLAY_AND_BRIDGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Separation Needs a Mentioning Instance: Collapsed Pairs Stay Collapsed Under Non-Instance Events on Well-Formed RungRegimes",
        "current_coverage": {
            "lean_theorems_count": 17,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_separation_needs_mention_mutations.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 4,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of SeparationNeedsMention in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-106.",
            "Receipt integration tests on docs/wdp_separation_needs_mention_verification.json.",
            "Admission integration tests for S0_lean_core_host, M2_indexed_context_family, M3_step_history_dynamics.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_separation_needs_mention_mutations.py.",
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of SeparationNeedsMention.",
            "Lean theorem removal tests on WitnessedDifference.SeparationNeedsMention.",
            "Fixture table perturbation tests.",
        ],
    },
    "DER-139": {
        "id": "DER-139",
        "code": "L57-RUNG-SUCCESSION-COUNT-EXACT-CHANGING",
        "layer": "6_WDP_CANONICAL_REPLAY_AND_BRIDGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Changing-Count Succession on RungRegime: Element Difference, Path-Freeness, Order, Non-Definability and Regime No-Return",
        "current_coverage": {
            "lean_theorems_count": 17,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_rung_succession_count_mutations.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 6,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of RungSuccessionCount in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-106.",
            "Receipt integration tests on docs/wdp_rung_succession_count_verification.json.",
            "Admission integration tests for S0_lean_core_host, M3_step_history_dynamics, S5_additive_cost_target.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_rung_succession_count_mutations.py.",
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of RungSuccessionCount.",
            "Lean theorem removal tests on WitnessedDifference.RungSuccessionCount.",
            "Fixture table perturbation tests.",
        ],
    },
    "DER-140": {
        "id": "DER-140",
        "code": "L57-BINARY-VISIBILITY-ROWS-COLUMNS",
        "layer": "6_WDP_CANONICAL_REPLAY_AND_BRIDGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Binary RungRegime: Well-Formed Contexts, Separability as Row and Column Visibility, and Two-Point Exhibits",
        "current_coverage": {
            "lean_theorems_count": 24,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_binary_visibility_mutations.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 5,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of BinaryVisibility in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-106.",
            "Receipt integration tests on docs/wdp_binary_visibility_verification.json.",
            "Admission integration tests for S0_lean_core_host, M2_indexed_context_family.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_binary_visibility_mutations.py.",
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of BinaryVisibility.",
            "Lean theorem removal tests on WitnessedDifference.BinaryVisibility.",
            "Fixture table perturbation tests.",
        ],
    },
    "DER-141": {
        "id": "DER-141",
        "code": "L57-RUNG-AUTOMORPHISM-MEET-ADDING-EVENTS",
        "layer": "6_WDP_CANONICAL_REPLAY_AND_BRIDGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Which Automorphisms of a Rung Regime Survive an Adding Event: Fixer Meet for Instances, Rules and Requirements, Datum and Form Lifts, and Six Loss and Gain Witnesses",
        "current_coverage": {
            "lean_theorems_count": 67,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_rung_automorphism_meet_mutations.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 5,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of RungAutomorphismMeet in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-106.",
            "Receipt integration tests on docs/wdp_rung_automorphism_meet_verification.json.",
            "Admission integration tests for S0_lean_core_host, M2_indexed_context_family, M3_step_history_dynamics.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_rung_automorphism_meet_mutations.py.",
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of RungAutomorphismMeet.",
            "Lean theorem removal tests on WitnessedDifference.RungAutomorphismMeet.",
            "Fixture table perturbation tests.",
        ],
    },
    "DER-142": {
        "id": "DER-142",
        "code": "L57-LAWFUL-DIAGONAL-SUPPORT-ESCAPE",
        "layer": "5_INTERNAL_METATHEORY",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Support-Lawful Diagonal and Lawful Escape Criterion over the InternalMetatheory World",
        "current_coverage": {
            "lean_theorems_count": 13,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_lawful_diagonal_mutations.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 2,
            "outgoing_edge_count": 1,
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of LawfulDiagonal in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-17.",
            "Receipt integration tests on docs/wdp_lawful_diagonal_verification.json.",
            "Admission integration tests for S0_lean_core_host.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_lawful_diagonal_mutations.py.",
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of LawfulDiagonal.",
            "Lean theorem removal tests on WitnessedDifference.LawfulDiagonal.",
            "Fixture table perturbation tests.",
        ],
    },
    "DER-143": {
        "id": "DER-143",
        "code": "L57-INTERPRETER-VERDICT-BOUNDARY",
        "layer": "5_INTERNAL_METATHEORY",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Verdict-Level Interpreter Boundary, Derived Apartness, and Well-Formed Reachable Separation Witness",
        "current_coverage": {
            "lean_theorems_count": 46,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_interpreter_verdict_mutations.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 5,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of InterpreterVerdict in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-17.",
            "Receipt integration tests on docs/interpreter_verdict_verification.json.",
            "Admission integration tests for S0_lean_core_host.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_interpreter_verdict_mutations.py.",
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of InterpreterVerdict.",
            "Lean theorem removal tests on InterpreterVerdict.",
            "Fixture table perturbation tests.",
        ],
    },
    "DER-144": {
        "id": "DER-144",
        "code": "H3V-FEEDBACK-RECORD-COST",
        "layer": "6_WDP_CANONICAL_REPLAY_AND_BRIDGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Pair-Level Feedback Cost with a Record of Leftovers: Potential Parity, Exact Change Minimum, No Fall on Shortest Runs and Exchange Symmetry",
        "current_coverage": {
            "lean_theorems_count": 56,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_feedback_record_cost_mutations.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 5,
            "outgoing_edge_count": 1,
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of FeedbackRecordCost in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-99.",
            "Receipt integration tests on docs/wdp_feedback_record_cost_verification.json.",
            "Admission integration tests for S0_lean_core_host, S5_additive_cost_target, M3_step_history_dynamics.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_feedback_record_cost_mutations.py.",
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of FeedbackRecordCost.",
            "Lean theorem removal tests on WitnessedDifference.FeedbackRecordCost.",
            "Fixture table perturbation tests.",
        ],
    },
    "DER-145": {
        "id": "DER-145",
        "code": "H3V-FEEDBACK-RECORD-REACH",
        "layer": "6_WDP_CANONICAL_REPLAY_AND_BRIDGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Feedback Record Reachability: One-Way Fixtures, Two-Change Cycles with Unbounded Runs, and Results Free of the Record",
        "current_coverage": {
            "lean_theorems_count": 31,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_feedback_record_reach_mutations.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 4,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of FeedbackRecordReach in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-70.",
            "Receipt integration tests on docs/wdp_feedback_record_reach_verification.json.",
            "Admission integration tests for S0_lean_core_host, M3_step_history_dynamics.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_feedback_record_reach_mutations.py.",
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of FeedbackRecordReach.",
            "Lean theorem removal tests on WitnessedDifference.FeedbackRecordReach.",
            "Fixture table perturbation tests.",
        ],
    },
    "DER-146": {
        "id": "DER-146",
        "code": "H3V-IDENTIFICATION-UNDO-BARE-CRITERION",
        "layer": "6_WDP_CANONICAL_REPLAY_AND_BRIDGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Identification Is Undone by One Change Up to Renaming Exactly When a Term Is Bare",
        "current_coverage": {
            "lean_theorems_count": 33,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_identification_undo_mutations.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 5,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of IdentificationUndo in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-99.",
            "Receipt integration tests on docs/wdp_identification_undo_verification.json.",
            "Admission integration tests for S0_lean_core_host, M3_step_history_dynamics.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_identification_undo_mutations.py.",
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of IdentificationUndo.",
            "Lean theorem removal tests on WitnessedDifference.IdentificationUndo.",
            "Fixture table perturbation tests.",
        ],
    },
    "DER-147": {
        "id": "DER-147",
        "code": "H3V-CARRYING-MAP-OBSTRUCTION-SPLIT-MONO",
        "layer": "1_MINIMAL_CHAIN_CORE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Carrying Maps Along Changes Without Removal, Persisting Obstructions, and the Split Number",
        "current_coverage": {
            "lean_theorems_count": 25,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_carrying_map_obstruction_mutations.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 5,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of CarryingMapObstruction in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-87.",
            "Receipt integration tests on docs/wdp_carrying_map_obstruction_verification.json.",
            "Admission integration tests for S0_lean_core_host, M3_step_history_dynamics.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_carrying_map_obstruction_mutations.py.",
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of CarryingMapObstruction.",
            "Lean theorem removal tests on WitnessedDifference.CarryingMapObstruction.",
            "Fixture table perturbation tests.",
        ],
    },
    "DER-148": {
        "id": "DER-148",
        "code": "H3V-FILLED-MARK-COST",
        "layer": "6_WDP_CANONICAL_REPLAY_AND_BRIDGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Filled Marks: Additive Seed-23 Cost Plus Fills, Parity Failure, Told Classification and Identify-Dependent Reachability (Seeds 24 and 25)",
        "current_coverage": {
            "lean_theorems_count": 103,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_filled_mark_cost_mutations.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 6,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of FilledMarkCost in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-97.",
            "Receipt integration tests on docs/wdp_filled_mark_cost_verification.json.",
            "Admission integration tests for S0_lean_core_host, S5_additive_cost_target, M3_step_history_dynamics.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_filled_mark_cost_mutations.py.",
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of FilledMarkCost.",
            "Lean theorem removal tests on WitnessedDifference.FilledMarkCost.",
            "Fixture table perturbation tests.",
        ],
    },
    "DER-149": {
        "id": "DER-149",
        "code": "H3V-ADDITIVE-REACH-CONTAINMENT",
        "layer": "5_INTERNAL_METATHEORY",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Additions-Only Reachability Is Containment, With Unique Length and No Return",
        "current_coverage": {
            "lean_theorems_count": 84,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_additive_reach_containment_mutations.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 4,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of AdditiveReachContainment in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-18.",
            "Receipt integration tests on docs/wdp_additive_reach_containment_verification.json.",
            "Admission integration tests for S0_lean_core_host, M1_carrier_multiplicity, M3_step_history_dynamics, S5_additive_cost_target.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_additive_reach_containment_mutations.py.",
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of AdditiveReachContainment.",
            "Lean theorem removal tests on WitnessedDifference.AdditiveReachContainment.",
            "Fixture table perturbation tests.",
        ],
    },
}
ADV1_WDP_CRITIQUES.update(_LEGACY_WAVE3_ADV1)
ADV2_WDP_NODES.update(_LEGACY_WAVE3_ADV2)


# LGGR/PFP/CW integration wave B (DER-150 through DER-164).
_LEGACY_WAVEB_ADV1 = {
    "DER-150": {
        "soundness": "Verified across 28 Lean theorems in ProjectionObstruction.DualWitness.CertificateCountermodels under propext and Quot.sound, no Classical.choice (axiom tally {\"none\": 7, \"{Quot.sound, propext}\": 19, \"{propext}\": 2}). Main statements: box_and_zero_gap_do_not_certify, zero_gap_without_balance, integrality_no_certificate, triSys_lower_bound, diamond_optimum, triangle_211_optimum_not_divergence_free, overlap_optimum, triangle_coboundary_0_1_2. Adversarial review verdict VERIFIED; its findings were fixed or recorded in the wave B report.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: Primal and dual values are recomputed from gauge and witness, not caller-supplied; The legacy mut fixture and priceMatches are dropped (two clauses; no Omega field); Integrality is over Int gauges only; the rational gauge giving 0 is prose; The legacy d0* of a cycle is stated as is_cocycle form dot c (M gamma) = 0; KKT optimal is carried as box, cocycle and zero gap at gauge 0.",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host; Int scaling of rational data; chosen carrier Fin m -> Int with explicit coboundary maps; chosen readout primalObjective; weights as stated in each fixture. Not carried or left open: mut two-clause fixture; priceMatches; LP strong duality (ExactSimplexSolver statement); Python validator and Rust bridge.",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of CertificateCountermodels; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting DER-115 to DER-150.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/po_dual_witness_certificate_countermodels_verification.json.",
        "missing_mutation": "Mutation: Extend the 27 statement mutants in tests/test_po_dual_witness_certificate_countermodels_mutations.py with mutants that drop each remaining hypothesis in turn.",
    },
    "DER-151": {
        "soundness": "Verified across 20 Lean theorems in WitnessedDifference.ObserverCoverage under propext and Quot.sound, no Classical.choice (axiom tally {\"none\": 1, \"{Quot.sound, propext}\": 14, \"{propext}\": 5}). Main statements: bundle_relative_non_tearing, bundle_non_tearing_unit_bound, blind_transfer_admitted, adequate_bundle_rejects_transfer, max_bounds_each, quotient_residual_bounds_no_raw_coordinate. Adversarial review verdict VERIFIED; its findings were fixed or recorded in the wave B report.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: Coordinates read with l[k]? and observers carry no name field; The python-checked quotient-vs-raw claim is a theorem over Int for all t, with a supplied potential and no residual minimisation; Bounds are stated for existence of a covering observer, as in the source; The legacy Prop 4.3 statement left the weight untied; the conclusion here carries o.weights[k]? = some w; The legacy ceiling_bounds_each is restated from the ceiling alone as max_bounds_each.",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host; Nat weights and Int cochains as lists (Int scaling of rational data); weighted norm truncates to the shorter list; raw weighted input norm, no quotient minimisation; declared 3-coordinate bundle with zero tolerances; hand-supplied one-edge incidence map and potential. Not carried or left open: covered-transfer-and-drift prose (documentation); LP observer and floats; SemiringTransport dependency (not needed).",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of ObserverCoverage; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting DER-69 to DER-151.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_observer_coverage_verification.json.",
        "missing_mutation": "Mutation: Extend the 17 statement mutants in tests/test_observer_coverage_mutations.py with mutants that drop each remaining hypothesis in turn.",
    },
    "DER-152": {
        "soundness": "Verified across 17 Lean theorems in WitnessedDifference.AdaptiveQueryBudget under propext and Quot.sound, no Classical.choice (axiom tally {\"none\": 7, \"{Quot.sound, propext}\": 7, \"{propext}\": 3}). Main statements: possible_iff_bounded_plan, rejected_budget_excludes_plan, leaf_sound, leaf_identifies, adaptive_minimum_two, fixed_panel_minimum_three, fixture_empty_allowed_refuses. Adversarial review verdict VERIFIED; its findings were fixed or recorded in the wave B report.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: Lists replace Mathlib Finset; no decidable equality on worlds or queries is used; fixture_no_allowed_query_refuses is the EMPTY allowed list at budget 4, named so here (verifier correction); checked_leaf_error (real-valued) is replaced by leaf_sound for a supplied leaf property; informative_branch_card_lt is not carried; The fixed-panel minimum is stated for every list of at most two declared queries, not only ordered pairs.",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host; fixtureObserve default-else: queries >= 2 alias query 2; the a < 3 bounds only scope the theorems; chosen carrier (Nat worlds 0..3, queries 0..2 in the fixture); Boolean deterministic non-destructive queries; done predicate supplied (length at most 1 in the fixture); beliefs as lists. Not carried or left open: tolerance and the Python optimal_queries optimizer; unavailable-query refusal check (REFERENCE); real-valued checked_leaf_error; informative_branch_card_lt.",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of AdaptiveQueryBudget; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting DER-117 to DER-152.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_adaptive_query_budget_verification.json.",
        "missing_mutation": "Mutation: Extend the 21 statement mutants in tests/test_adaptive_query_budget_mutations.py with mutants that drop each remaining hypothesis in turn.",
    },
    "DER-153": {
        "soundness": "Verified across 35 Lean theorems in WitnessedDifference.FiberMinimaxAcceptor under propext and Quot.sound, no Classical.choice (axiom tally {\"none\": 18, \"{Quot.sound, propext}\": 17}). Main statements: sound_iff_le_wholeFiber, pointwise_correct_strictly_larger, verdict_ceiling, hitCount_eq_length, distinct_error_states, shared_state_countermodel, pair_floor, attained_fiber_minimax, recursion_pair_floor. Adversarial review verdict VERIFIED; its findings were fixed or recorded in the wave B report.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: Real-valued legacy midpoint results become Int targets with decoder values read at scale 2; The unused disjointness hypothesis of the legacy two-pair theorem is dropped from the hit count and used only for the distinct-state count, with a countermodel; Two pairs become a list of k pairs; Only deterministic recursion over finite list histories is carried; the randomized floor is not; The minimax lower half is applied from ComponentReports.fiber_diameter_le, not re-derived; refinement_cannot_increase_minimax (minimax values) is carried as transfer of decoder error profiles, with no infimum; attained_fiber_minimax is per fibre, given an attaining pair, not one global radius; no minimum over all decoders is computed; The legacy spread >= 0 conjunct of the streaming monotonicity is dropped.",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host; DecidableEq on the verdict type; Decidable (Collision p q) instance (collision_of_not_fiber_constant); report-only evaluator as agreement on equal reports; correctness predicate supplied; fibre bounds supplied; attaining pair supplied; factoring map supplied; Int scaling of rational data (decoder read at scale 2); finite lists for pairs, traces and histories. Not carried or left open: randomized decoders and randomized recursion; infimum over all decoders on a finite history set equals half the maximal width; Python fixture with radius 31/2 (check slice); LggrVII two-point minimax (duplicates fiber_diameter_le).",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of FiberMinimaxAcceptor; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting TFQ-0660 to DER-153.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_fiber_minimax_acceptor_verification.json.",
        "missing_mutation": "Mutation: Extend the 24 statement mutants in tests/test_fiber_minimax_acceptor_mutations.py with mutants that drop each remaining hypothesis in turn.",
    },
    "DER-154": {
        "soundness": "Verified across 14 Lean theorems in ReportGroundedImprovement under propext and Quot.sound, no Classical.choice (axiom tally {\"{Quot.sound, propext}\": 14}). Main statements: chain_dominates, report_collision, finite_carrier_bound, finite_carrier_bound_sharp, budget_horizon, charged_horizon, charged_horizon_sharp, grounding_necessary. Adversarial review verdict VERIFIED; its findings were fixed or recorded in the wave B report.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: Finite-prefix form replaces the legacy infinite trajectory over a DecidableEq carrier list; The legacy bound k <= card is not sharp; the sharp form k < n is carried and its sharpness is shown; Every improvement is charged directly to the budget (no purification predicate); the budget part is k <= B 0; the monotone-budget hypothesis belongs to the omitted lift_budget lemmas; The charged horizon is a fresh core-only statement; the source text is unelaborated Mathlib.",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host; State type, strict dominance and report map supplied; Report-grounding of dominance as hypothesis; Charging of improvements to a Nat budget as hypothesis; Report carrier {0..n-1} in Nat (chosen readout). Not carried or left open: Purification-event count (lift_budget_invariant, lift_budget_exhaustion): reference result; NodupL lemma: duplicate of pigeonhole_inj_le; Finite alphabet is not finite history: prose only; succ_is_structurally_aligned: alignment countermodel for RelationallyAligned, not carried; grounding_necessary corresponds to growing_trajectory_is_not_report_grounded.",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of ReportGroundedImprovement; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting DER-26 to DER-154.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/report_grounded_improvement_verification.json.",
        "missing_mutation": "Mutation: Extend the 16 statement mutants in tests/test_report_grounded_improvement_mutations.py with mutants that drop each remaining hypothesis in turn.",
    },
    "DER-155": {
        "soundness": "Verified across 43 Lean theorems in WitnessedDifference.SignedGraphBalance under propext and Quot.sound, no Classical.choice (axiom tally {\"none\": 11, \"{Quot.sound, propext}\": 20, \"{propext}\": 12}). Main statements: gauge_walk_parity, odd_closed_walk_no_gauge, gauge_or_odd_closed_walk, gauge_iff_even_closed, cycle_parity_iff, cycle_gauge_iff_xor, tri_residual_ge_one, tri_minimiser_count, tfi_identity_gauge. Adversarial review verdict VERIFIED; its findings were fixed or recorded in the wave B report.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: classify_sign_gauge (BFS, simple cycle) becomes the statement gauge_or_odd_closed_walk with supplied root paths and a not-necessarily-simple odd closed walk; WF9 cycle iff is stated for every label list, no n >= 1 hypothesis needed; the minimal-repair argmin is not carried; The F2 minimiser count 6 of 8 is decided; the two constant assignments have weight 3; The TFI table is carried on Int scaled by 2; the 16-entry assertion is replaced by symmetry, off-diagonal sign and the identity gauge on labels [H_ij > 0]; The iff gauge_iff_even_closed is under RootPaths, which supplies a root and walks for every component; it is not a construction of those walks.",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host; Bool carrier, Nat vertices, finite edge lists; RootPaths: supplied root map and root walks per component (no spanning-forest construction, no connectivity proof); DecidableEq on edge and step records; chosen readout: (i+1) mod n, right-fold xor, Int scaling by 2 of the TFI table. Not carried or left open: frustration index and minimal repair argmin; spanning-forest construction and connectivity; general gauge-or-odd-cycle algorithm; WF18 triangle (duplicate of FoundationalBridges.frustrated_spin_cycle_no_joint_assignment); seven original controls of the TFI demo.",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of SignedGraphBalance; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting DER-13 to DER-155.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_signed_graph_balance_verification.json.",
        "missing_mutation": "Mutation: Extend the 20 statement mutants in tests/test_signed_graph_balance_mutations.py with mutants that drop each remaining hypothesis in turn.",
    },
    "DER-156": {
        "soundness": "Verified across 25 Lean theorems in WitnessedDifference.InvolutionCancellation under propext and Quot.sound, no Classical.choice (axiom tally {\"none\": 2, \"{Quot.sound, propext}\": 17, \"{propext}\": 6}). Main statements: sign_reversing_not_fixed, signed_sum_zero, signed_sum_survivors, pairing_gate_sound, pns_verified, pns_identity_refused, two_minus_one_minus_one_no_pairing, two_minus_one_minus_one_no_partial_certificate. Adversarial review verdict VERIFIED; its findings were fixed or recorded in the wave B report.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: Fixed-point-freeness is derived from sign reversal with a two-valued sign and is not a hypothesis; The legacy single-pair cancellation becomes a whole-sum statement over an arbitrary duplicate-free list; Weights are Int, more general than the legacy Nat weights; Survivor disjointness from the paired part is not needed for the sum identity and is not assumed; The legacy Python gate becomes a decided Boolean check that also decides duplicate-freeness, with a soundness theorem.",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host; arbitrary duplicate-free List carrier with DecidableEq; sign set by construction (Bool read as +1/-1); pairing map and survivor list supplied; Int scaling of rational data. Not carried or left open: The Python gate code and the search-frontier text of the paper; Rational weights beyond Int scaling; Construction of the involution (it is supplied); The legacy negative_coverage check as a separate Boolean (it corresponds to the survivor hypothesis).",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of InvolutionCancellation; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting DER-91 to DER-156.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_involution_cancellation_verification.json.",
        "missing_mutation": "Mutation: Extend the 21 statement mutants in tests/test_involution_cancellation_mutations.py with mutants that drop each remaining hypothesis in turn.",
    },
    "DER-157": {
        "soundness": "Verified across 42 Lean theorems in WitnessedDifference.DetectorAdmissionLemmas under propext and Quot.sound, no Classical.choice (axiom tally {\"none\": 22, \"{Quot.sound, propext}\": 14, \"{propext}\": 6}). Main statements: sound_all_iff, never_rejects_all_iff, both_all_iff, tables_differ_iff, lemma_a_reach_current, lemma_a_reach_baseline, hill_iff_difference, hill_half_iff, hill_half_bounded_count. Adversarial review verdict VERIFIED; its findings were fixed or recorded in the wave B report.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: Both the Paper 003 A.1 table (superseded baseline) and the current gate are defined and their difference is located exactly; Lemma A part 2 is carried for the baseline as stated and, for the current table, with the low or medium restriction dropped; The bare statement that the decision depends on m alone is replaced by the explicit function of m with reachability iffs; Lemma B is cleared-denominator natural-number form for integer n >= 1, not the real-valued inequality; Signal 2 is Option Severity (five values), carried for every function on Nat, not the 13-value enumeration; The bounded-sensor count is over positive entries and is a lower bound with attainment at t = 1/2; for other thresholds only the sum bound T <= posCount * u is carried.",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host; Bool-valued screened and executed predicates supplied; panels as lists; supplied four-value severity scale, Signal 2 as Option Severity; match count as Nat; Nat scaling of thresholds p/q (q > 0 intended; q = 0 admitted by the statements); natural exponent n >= 1 only. Not carried or left open: Exponent 5/2 and every non-integer exponent (prose claim); Real-valued Hill threshold K (t/(1-t))^(1/n); Signal 2 independence check, danger-kind registry, producer whitelist; Python enumerations (28,561 functions; 4,096 predicate pairs); Lemma B part 2 second half ((n,K,t) gate equals (1,theta*,1/2) gate; needs roots); Exact ceiling form ceil(theta*/u) of the bounded-sensor count for t != 1/2 (T <= posCount * u and attainment at t = 1/2 are carried).",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of DetectorAdmissionLemmas; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting DER-41 to DER-157.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_detector_admission_lemmas_verification.json.",
        "missing_mutation": "Mutation: Extend the 35 statement mutants in tests/test_detector_admission_lemmas_mutations.py with mutants that drop each remaining hypothesis in turn.",
    },
    "DER-158": {
        "soundness": "Verified across 20 Lean theorems in WitnessedDifference.KernelJoin under propext and Quot.sound, no Classical.choice (axiom tally {\"none\": 4, \"{Quot.sound, propext}\": 5, \"{Quot.sound}\": 1, \"{propext}\": 10}). Main statements: join_is_least_upper_bound, common_invariant_const_on_join, nonconstant_common_iff_join_not_total, fin3_common_invariant_constant, fin4_misaligned_pair_fails, kernel_le_not_identifiable_from_left_alone, kernel_le_not_identifiable_misaligned, kernel_le_decided_aligned. Adversarial review verdict VERIFIED; its findings were fixed or recorded in the wave B report.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: Common invariants are observers under ObserverResolution.KernelLe instead of maps with a second KerLE; Join has refl, symm, trans constructors; legacy derives symmetry in a where block; The legacy gives the two directions as separate theorems and cites universes; here they are one iff on observers; The quotient is also shown to be the least upper bound of O and P in the kernel order; The aligned decision is a Bool function agreeing with KernelLe for all Fin 3 Bool readouts, not two instances; An aligned control is added to the Fin 4 misalignment fixture; Fin 3 readouts are local (classes {0,1}|{2}, {0}|{1,2}); OccurrenceLadder mergeA/mergeB are the same up to relabelling but are not imported; Carrier and report types are in Type (legacy is universe-polymorphic); this restriction, inherited from ObserverResolution.Observer, is what allows the single iff.",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host; observers as report maps on a fixed carrier; carriers Fin 3, Fin 4, Bool; chosen partitions and Bool readouts; occurrence alignment supplied; tau surjective; propext and Quot.sound (quotient). Not carried or left open: Factorization obstruction, translation and parity/half mutual-loss theorems of the same legacy file; code/obs_factor.py check; aligned_decides_neg as a separate theorem (covered by r3A_not_le_r3B).",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of KernelJoin; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting TFQ-0553 to DER-158.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_kernel_join_verification.json.",
        "missing_mutation": "Mutation: Extend the 14 statement mutants in tests/test_kernel_join_mutations.py with mutants that drop each remaining hypothesis in turn.",
    },
    "DER-159": {
        "soundness": "Verified across 20 Lean theorems in WitnessedDifference.AnnulusRepairMinimum under propext and Quot.sound, no Classical.choice (axiom tally {\"none\": 4, \"{Quot.sound, propext}\": 10, \"{propext}\": 6}). Main statements: delta_closed, circulation_delta, delta_not_exact, dual_annihilates, residual_lower_bound, residual_minimum, residual_minimum_value, scaled_dual_leaves_box. Adversarial review verdict VERIFIED; its findings were fixed or recorded in the wave B report.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: Minimum is over Int potentials, not rational ones; Closure is a decided face-by-face statement on the declared complex; Solver replay verify_exact_l1_repair is not re-derived; only the weak-duality instance is carried.",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host; declared complex and cochain; unit edge weights; Int potentials only (not rational); supplied dual and primal, not searched. Not carried or left open: floating-point candidate search; exact rational replay; rational or real potential optimum.",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of AnnulusRepairMinimum; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting DER-51 to DER-159.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_annulus_repair_minimum_verification.json.",
        "missing_mutation": "Mutation: Extend the 18 statement mutants in tests/test_annulus_repair_minimum_mutations.py with mutants that drop each remaining hypothesis in turn.",
    },
    "DER-160": {
        "soundness": "Verified across 15 Lean theorems in WitnessedDifference.RecordDetermination under propext and Quot.sound, no Classical.choice (axiom tally {\"none\": 15}). Main statements: determined_eq_allAlong, determined_factive, determined_positive_introspection, own_record_determined, determined_refinement, refinement_of_preservation, gate_sound_determined. Adversarial review verdict VERIFIED; its findings were fixed or recorded in the wave B report.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: Types are universe-polymorphic instead of Type; The gate statement is derived from allAlong_maximal rather than re-derived; The converse refinement_of_preservation is added; it is true, and strictness of the forward direction is the fixture finer_determines_more.",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host; record map and propositions supplied; no procedure to enumerate a fiber; Prop-valued, no decidability. Not carried or left open: none recorded.",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of RecordDetermination; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting DER-118 to DER-160.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_record_determination_verification.json.",
        "missing_mutation": "Mutation: Extend the 16 statement mutants in tests/test_record_determination_mutations.py with mutants that drop each remaining hypothesis in turn.",
    },
    "DER-161": {
        "soundness": "Verified across 25 Lean theorems in WitnessedDifference.TseitinParity under propext and Quot.sound, no Classical.choice (axiom tally {\"{Quot.sound, propext}\": 18, \"{propext}\": 7}). Main statements: incidence_allEven, handshake_total_even, handshake_xor, tseitin_odd_unsat, tseitin_c3_odd_unsat, tseitin_c5_even_sat, disconnected_even_unsat. Adversarial review verdict VERIFIED; its findings were fixed or recorded in the wave B report.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: Only odd total charge implies unsatisfiable is carried (no connectivity needed); the legacy CHALLENGE.md/TASK.md claim is UNSAT iff odd charge on connected graphs and the converse is not derived; SAT/DRAT checking is replaced by explicit witnesses (even cases) and the general theorem (odd cases); The legacy limits (connected, degree at most 4, at most 60 vertices) are dropped for the forward direction; multi-edges and self-loops are covered; Endpoint well-formedness is an explicit hypothesis, shown necessary by out_of_range_edge_sat.",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host; chosen carrier (Nat vertices, Nat-pair edges, Nat to Bool assignments); F2 charges as Bool; vertex constraint read as parity of the sum of incident 0/1 edge values; well-formed endpoints (all below n); DecidableEq on Nat. Not carried or left open: converse: even total charge on a connected graph is satisfiable (legacy specification, not derived); connectivity is not encoded; DRAT certificates; cases outside 25-32.",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of TseitinParity; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting DER-116 to DER-161.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_tseitin_parity_verification.json.",
        "missing_mutation": "Mutation: Extend the 19 statement mutants in tests/test_tseitin_parity_mutations.py with mutants that drop each remaining hypothesis in turn.",
    },
    "DER-162": {
        "soundness": "Verified across 56 Lean theorems in WitnessedDifference.EvaluatorGluingDefect under propext and Quot.sound, no Classical.choice (axiom tally {\"none\": 42, \"{Quot.sound, propext}\": 13, \"{propext}\": 1}). Main statements: delta_trichotomy, sumDelta_eq_pgd_minus_ngd, egd_add_sumDelta, failures_eq_ngd_add_lrgr, delta_plus_local_determines_global, no_bool_key_exact, key4_exact, green_mixed_forces_negative_defect, green_mixed_strict_pass_gap. Adversarial review verdict VERIFIED; its findings were fixed or recorded in the wave B report.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: Legacy Primitive-Difference quotient factorisation is stated as equality of explicit classifiers (diagClass, kindOf), with no quotient type; The Bool-key claim is sharpened: four diagnostic classes occur, so 3 key values also fail and 4 suffice (key4_exact); the legacy stated three distinct classes; Legacy proofs using Classical.choice or simp are replaced by constructive proofs by cases and omega; Dashboard statements are over named sample lists (fixtures), not general results; Part B keeps every legacy hypothesis; the joint-class equality is used to transport local greenness, and to place the forced trace in the class; the carrier maps are arbitrary; Tier 07 and 13 dashboard conjuncts (equal length; EGD, NGD, PGD, ZDR differences) are all carried on the chosen sample pairs.",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host; Bool to Int embedding b2i; EvalTriple record, List samples, structural counts; DecidableEq through decide; supplied carrier and verdict maps (Part B); key comparison class Bool, Fin 3, Fin 4. Not carried or left open: Primitive-Difference ResidualQuotient and classOf packaging; real-weighted evaluated-mass inequality (only the finite counting form); legacy tiers beyond those listed in the assignment.",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of EvaluatorGluingDefect; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting DER-05 to DER-162.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_evaluator_gluing_defect_verification.json.",
        "missing_mutation": "Mutation: Extend the 27 statement mutants in tests/test_evaluator_gluing_defect_mutations.py with mutants that drop each remaining hypothesis in turn.",
    },
    "DER-163": {
        "soundness": "Verified across 22 Lean theorems in WitnessedDifference.CompletionRelativeObstruction under propext and Quot.sound, no Classical.choice (axiom tally {\"none\": 3, \"{Quot.sound, propext}\": 8, \"{propext}\": 11}). Main statements: thread_identity, stage_solvable, stage_compatible, no_integral_solution, local_solvable_global_unsolvable, stage_factors_iff, moving_witness_below, moving_witness_all, collision_blocks_factor. Adversarial review verdict VERIFIED; its findings were fixed or recorded in the wave B report.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: A bounded-stage form (stages i < m) is added beside the legacy form over every i : Nat; Thread compatibility is stated as 2^n | x (n+1) - x n; The decoder is built by an explicit search over the state list, so no choice is used.",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host; Int carrier (2-adic limit prose only); complete enumeration xs; default output y0; DecidableEq on target; Nat-coded stages; stage bound by given m. Not carried or left open: The 2-adic limit -1/3 (completion is prose); Claim P1, no completion laundering, as a general principle (documentation); not_FinDesc_iff: unfolding of the definition, absorbed into moving_witness_all; reflection_descent_criterion: an rfl restatement of its definition; finite_chain_limit_nonempty and overlap_dual_residual: other topics (pulled-back threads, overlap duals), not part of this slice; stage_collision_witness is carried as collision_blocks_factor.",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of CompletionRelativeObstruction; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting TFQ-0645 to DER-163.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_completion_relative_obstruction_verification.json.",
        "missing_mutation": "Mutation: Extend the 17 statement mutants in tests/test_completion_relative_obstruction_mutations.py with mutants that drop each remaining hypothesis in turn.",
    },
    "DER-164": {
        "soundness": "Verified across 33 Lean theorems in WitnessedDifference.CfNegativeMassFixtures under propext and Quot.sound, no Classical.choice (axiom tally {\"{Quot.sound, propext}\": 21, \"{propext}\": 12}). Main statements: packing_weak_duality, nmin_weak_duality, pstar_packing_optimum, pstar_nmin_optimum, q58_packing_optimum, q58_nmin_optimum, pstar_cf_gt_twice_nmin, ranking_reversal. Adversarial review verdict VERIFIED; its findings were fixed or recorded in the wave B report.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: Optima are over rational points (Int vectors at every positive scale), not over Real as in the Mathlib legacy; Values 45/64, 3/4, 25/256, 1/8 are derived from explicit certificates through general weak-duality lemmas, not hard-coded as in the LggrVII statement; Common scale is 768, not 256, because p* has entries with denominator 768; The legacy CF <= 7 N_min remark for p* is not carried.",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host; Int scaling of rational data (common scale 768); Nat-indexed assignments and cells with bit arithmetic; certificate vectors supplied as literals from the Python replay, checked by decision; decide +kernel for the 64-term checks; no-signalling only; quantum realisability not established. Not carried or left open: CF <= 7 N_min for p*; five-setting 5x5 and chained 3x3 tables; isotropic and family lines CF = max(0, 2v-1), N_min = max(0, v-1/2); real-valued optimality; quantum realisability of either table.",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of CfNegativeMassFixtures; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting DER-94 to DER-164.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_cf_negative_mass_fixtures_verification.json.",
        "missing_mutation": "Mutation: Extend the 20 statement mutants in tests/test_cf_negative_mass_fixtures_mutations.py with mutants that drop each remaining hypothesis in turn.",
    },
}
_LEGACY_WAVEB_ADV2 = {
    "DER-150": {
        "id": "DER-150",
        "code": "PFP-DUAL-WITNESS-CERTIFICATE-COUNTERMODELS",
        "layer": "3_FINITE_OBSTRUCTION_AND_GAUGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Countermodels to Weakened Dual-Witness Certificate Checks, Integrality Gap and Two Positive Certificates",
        "current_coverage": {
            "lean_theorems_count": 28,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_po_dual_witness_certificate_countermodels_mutations.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 5,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of CertificateCountermodels in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-115.",
            "Receipt integration tests on docs/po_dual_witness_certificate_countermodels_verification.json.",
            "Admission integration tests for S0_lean_core_host.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_po_dual_witness_certificate_countermodels_mutations.py.",
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of CertificateCountermodels.",
            "Lean theorem removal tests on ProjectionObstruction.DualWitness.CertificateCountermodels.",
            "Fixture table perturbation tests.",
        ],
    },
    "DER-151": {
        "id": "DER-151",
        "code": "LGGR-OBSERVER-COVERAGE-BOUND-BLIND-MODE-COUNTERMODELS",
        "layer": "4_LOCAL_GLOBAL_AND_L1_GEOMETRY",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Observer-Bundle Coverage Bound, Blind-Mode Countermodels and Quotient-Versus-Raw Fixture",
        "current_coverage": {
            "lean_theorems_count": 20,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_observer_coverage_mutations.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 3,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of ObserverCoverage in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-69.",
            "Receipt integration tests on docs/wdp_observer_coverage_verification.json.",
            "Admission integration tests for S0_lean_core_host.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_observer_coverage_mutations.py.",
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of ObserverCoverage.",
            "Lean theorem removal tests on WitnessedDifference.ObserverCoverage.",
            "Fixture table perturbation tests.",
        ],
    },
    "DER-152": {
        "id": "DER-152",
        "code": "CW-ADAPTIVE-QUERY-BUDGET-DEPTH-2-VERSUS-FIXED-3",
        "layer": "3_POST_SEAL_SEPARATION_AND_RETENTION",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Adaptive Query Budget: Exact Plan Depth, Leaf Soundness, and Depth 2 versus Fixed Panel 3 on One Fixture",
        "current_coverage": {
            "lean_theorems_count": 17,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_adaptive_query_budget_mutations.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 3,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of AdaptiveQueryBudget in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-117.",
            "Receipt integration tests on docs/wdp_adaptive_query_budget_verification.json.",
            "Admission integration tests for S0_lean_core_host.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_adaptive_query_budget_mutations.py.",
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of AdaptiveQueryBudget.",
            "Lean theorem removal tests on WitnessedDifference.AdaptiveQueryBudget.",
            "Fixture table perturbation tests.",
        ],
    },
    "DER-153": {
        "id": "DER-153",
        "code": "CW-LGGR-FIBER-MINIMAX-GREATEST-SOUND-ACCEPTOR-K-PAIR-FLOOR",
        "layer": "3_FINITE_OBSTRUCTION_AND_GAUGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Greatest Sound Report-Only Acceptor, Verdict Ceiling and k-Pair Error Floor",
        "current_coverage": {
            "lean_theorems_count": 35,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_fiber_minimax_acceptor_mutations.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 4,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of FiberMinimaxAcceptor in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from TFQ-0660.",
            "Receipt integration tests on docs/wdp_fiber_minimax_acceptor_verification.json.",
            "Admission integration tests for S0_lean_core_host.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_fiber_minimax_acceptor_mutations.py.",
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of FiberMinimaxAcceptor.",
            "Lean theorem removal tests on WitnessedDifference.FiberMinimaxAcceptor.",
            "Fixture table perturbation tests.",
        ],
    },
    "DER-154": {
        "id": "DER-154",
        "code": "CW-REPORT-GROUNDED-IMPROVEMENT-CHARGED-HORIZON",
        "layer": "3_POST_SEAL_SEPARATION_AND_RETENTION",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Report-Grounded Strict Improvement: Collision, Finite-Carrier Bound and Charged Horizon",
        "current_coverage": {
            "lean_theorems_count": 14,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_report_grounded_improvement_mutations.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 2,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of ReportGroundedImprovement in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-26.",
            "Receipt integration tests on docs/report_grounded_improvement_verification.json.",
            "Admission integration tests for S0_lean_core_host.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_report_grounded_improvement_mutations.py.",
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of ReportGroundedImprovement.",
            "Lean theorem removal tests on ReportGroundedImprovement.",
            "Fixture table perturbation tests.",
        ],
    },
    "DER-155": {
        "id": "DER-155",
        "code": "PFP-SIGNED-GRAPH-BALANCE-CYCLE-PARITY-F2-TRIANGLE-MINIMUM",
        "layer": "3_FINITE_OBSTRUCTION_AND_GAUGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Signed-Graph Balance, n-Cycle Parity and the F2 Triangle Minimum",
        "current_coverage": {
            "lean_theorems_count": 43,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_signed_graph_balance_mutations.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 5,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of SignedGraphBalance in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-13.",
            "Receipt integration tests on docs/wdp_signed_graph_balance_verification.json.",
            "Admission integration tests for S0_lean_core_host.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_signed_graph_balance_mutations.py.",
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of SignedGraphBalance.",
            "Lean theorem removal tests on WitnessedDifference.SignedGraphBalance.",
            "Fixture table perturbation tests.",
        ],
    },
    "DER-156": {
        "id": "DER-156",
        "code": "PFP-SIGN-REVERSING-INVOLUTION-CANCELLATION-SURVIVORS",
        "layer": "4_LOCAL_GLOBAL_AND_L1_GEOMETRY",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Sign-Reversing Involution Cancellation of a Signed Sum, with Survivors and Countermodels",
        "current_coverage": {
            "lean_theorems_count": 25,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_involution_cancellation_mutations.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 2,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of InvolutionCancellation in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-91.",
            "Receipt integration tests on docs/wdp_involution_cancellation_verification.json.",
            "Admission integration tests for S0_lean_core_host.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_involution_cancellation_mutations.py.",
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of InvolutionCancellation.",
            "Lean theorem removal tests on WitnessedDifference.InvolutionCancellation.",
            "Fixture table perturbation tests.",
        ],
    },
    "DER-157": {
        "id": "DER-157",
        "code": "PFP-DETECTOR-ADMISSION-LEMMAS-A-B-C",
        "layer": "6_WDP_CANONICAL_REPLAY_AND_BRIDGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Detector Admission Lemmas: Panel Screening, Two-Signal Tables and the Cleared-Denominator Hill Gate",
        "current_coverage": {
            "lean_theorems_count": 42,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_detector_admission_lemmas_mutations.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 3,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of DetectorAdmissionLemmas in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-41.",
            "Receipt integration tests on docs/wdp_detector_admission_lemmas_verification.json.",
            "Admission integration tests for S0_lean_core_host.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_detector_admission_lemmas_mutations.py.",
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of DetectorAdmissionLemmas.",
            "Lean theorem removal tests on WitnessedDifference.DetectorAdmissionLemmas.",
            "Fixture table perturbation tests.",
        ],
    },
    "DER-158": {
        "id": "DER-158",
        "code": "CW-KERNEL-JOIN-COMMON-INVARIANT-ALIGNMENT",
        "layer": "5_INTERNAL_METATHEORY",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Kernel Join of Two Observers, Common Invariants, Fin 3 Countermodel, and Alignment",
        "current_coverage": {
            "lean_theorems_count": 20,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_kernel_join_mutations.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 3,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of KernelJoin in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from TFQ-0553.",
            "Receipt integration tests on docs/wdp_kernel_join_verification.json.",
            "Admission integration tests for S0_lean_core_host.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_kernel_join_mutations.py.",
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of KernelJoin.",
            "Lean theorem removal tests on WitnessedDifference.KernelJoin.",
            "Fixture table perturbation tests.",
        ],
    },
    "DER-159": {
        "id": "DER-159",
        "code": "WDP-ANNULUS-REPAIR-MINIMUM",
        "layer": "3_FINITE_OBSTRUCTION_AND_GAUGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Annulus: closed but not exact, minimum L1 repair 9",
        "current_coverage": {
            "lean_theorems_count": 20,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_annulus_repair_minimum_mutations.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 4,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of AnnulusRepairMinimum in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-51.",
            "Receipt integration tests on docs/wdp_annulus_repair_minimum_verification.json.",
            "Admission integration tests for S0_lean_core_host.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_annulus_repair_minimum_mutations.py.",
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of AnnulusRepairMinimum.",
            "Lean theorem removal tests on WitnessedDifference.AnnulusRepairMinimum.",
            "Fixture table perturbation tests.",
        ],
    },
    "DER-160": {
        "id": "DER-160",
        "code": "CW-RECORD-RELATIVE-DETERMINATION-OPERATOR",
        "layer": "6_WDP_CANONICAL_CHAPTER",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Record-Relative Determination Operator: Factivity, Introspection, Refinement and Sound Gates",
        "current_coverage": {
            "lean_theorems_count": 15,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_record_determination_mutations.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 4,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of RecordDetermination in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-118.",
            "Receipt integration tests on docs/wdp_record_determination_verification.json.",
            "Admission integration tests for S0_lean_core_host.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_record_determination_mutations.py.",
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of RecordDetermination.",
            "Lean theorem removal tests on WitnessedDifference.RecordDetermination.",
            "Fixture table perturbation tests.",
        ],
    },
    "DER-161": {
        "id": "DER-161",
        "code": "WDP-TSEITIN-HANDSHAKE-PARITY",
        "layer": "3_FINITE_OBSTRUCTION_AND_GAUGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Tseitin Handshake Parity on Edge Lists: Odd Total Charge Is Infeasible",
        "current_coverage": {
            "lean_theorems_count": 25,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_tseitin_parity_mutations.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 3,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of TseitinParity in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-116.",
            "Receipt integration tests on docs/wdp_tseitin_parity_verification.json.",
            "Admission integration tests for S0_lean_core_host.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_tseitin_parity_mutations.py.",
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of TseitinParity.",
            "Lean theorem removal tests on WitnessedDifference.TseitinParity.",
            "Fixture table perturbation tests.",
        ],
    },
    "DER-162": {
        "id": "DER-162",
        "code": "LGGR-EVALUATOR-GLUING-DEFECT-BOOL-CORE-AND-CARRIER-MIXING",
        "layer": "4_LOCAL_GLOBAL_AND_L1_GEOMETRY",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Evaluator Gluing Defect: Trichotomy, Count and Moment Identities, Dashboard Countermodels, Key Minimum, Carrier Mixing",
        "current_coverage": {
            "lean_theorems_count": 56,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_evaluator_gluing_defect_mutations.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 4,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of EvaluatorGluingDefect in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-05.",
            "Receipt integration tests on docs/wdp_evaluator_gluing_defect_verification.json.",
            "Admission integration tests for S0_lean_core_host.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_evaluator_gluing_defect_mutations.py.",
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of EvaluatorGluingDefect.",
            "Lean theorem removal tests on WitnessedDifference.EvaluatorGluingDefect.",
            "Fixture table perturbation tests.",
        ],
    },
    "DER-163": {
        "id": "DER-163",
        "code": "LGGR-COMPLETION-RELATIVE-2ADIC-OBSTRUCTION-MOVING-WITNESS",
        "layer": "3_FINITE_OBSTRUCTION_AND_GAUGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Completion-Relative 2-Adic Obstruction and the Stagewise Moving-Witness Equivalence",
        "current_coverage": {
            "lean_theorems_count": 22,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_completion_relative_obstruction_mutations.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 2,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of CompletionRelativeObstruction in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from TFQ-0645.",
            "Receipt integration tests on docs/wdp_completion_relative_obstruction_verification.json.",
            "Admission integration tests for S0_lean_core_host.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_completion_relative_obstruction_mutations.py.",
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of CompletionRelativeObstruction.",
            "Lean theorem removal tests on WitnessedDifference.CompletionRelativeObstruction.",
            "Fixture table perturbation tests.",
        ],
    },
    "DER-164": {
        "id": "DER-164",
        "code": "CW-LGGR-CF-NEGATIVE-MASS-MERMIN-PSTAR-Q58-FIXTURES",
        "layer": "4_LOCAL_GLOBAL_AND_L1_GEOMETRY",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Contextual Fraction Against Minimal Negative Mass on the Mermin p* and Q_{5/8} Tables, Decided on an Int Scale",
        "current_coverage": {
            "lean_theorems_count": 33,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_cf_negative_mass_fixtures_mutations.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 4,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of CfNegativeMassFixtures in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-94.",
            "Receipt integration tests on docs/wdp_cf_negative_mass_fixtures_verification.json.",
            "Admission integration tests for S0_lean_core_host.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_cf_negative_mass_fixtures_mutations.py.",
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of CfNegativeMassFixtures.",
            "Lean theorem removal tests on WitnessedDifference.CfNegativeMassFixtures.",
            "Fixture table perturbation tests.",
        ],
    },
}
ADV1_WDP_CRITIQUES.update(_LEGACY_WAVEB_ADV1)
ADV2_WDP_NODES.update(_LEGACY_WAVEB_ADV2)

# Legacy integration wave 4 (19L57G1@217130a, H3V7N5QF@e38945d): OWED nodes and bounded check ports, no Lean.
# Generated from the wave records at integration time.
_LEGACY_WAVE4_ADV1 = {
    "DER-165": {
        "soundness": "Finite computation in scripts/check_obstruction_readings_census.py with exact integers at the stated bound (at most 3 terms; class closures 6 rounds, written closures 12 rounds; M1/M2 census over all labelled states with 1 to 3 terms). It instantiates 9 Lean statements of DER-95 and extends none of them beyond the bound. Cost measure: (state, change) pairs examined in the first census (M1/M2 on every labelled state) and in the breadth-first closures (class, written and control closures); canonical-form, orbit-stabilizer, enumeration and depth-table verification work is not counted, so the number is not a bound on running time. Independent adversarial review with separately written recount code: 6 findings (0 high, 2 medium, 4 low); every medium and high finding was fixed and the fix reread against the script; status VERIFIED.",
        "prose_vs_code": "Node statement quotes the counts that the script compares against its expected table; every quoted count is a leaf of that table, so a changed count fails the run and the test. Differences from the Lean objects: Lean state is a listing of terms and pairs with names a, b always present; the script numbers terms 0..n-1, keeps pairs as a set, and also runs a names-forgotten convention. The counts 201, 1188, 137, 109, 69, 20 and the orbit-stabilizer count have no Lean statement.",
        "boundaries_assumptions": "Admissions: S0_lean_core_host, S5_additive_cost_target, M3_step_history_dynamics. Nothing is stated above the bound. Negative cases refused by the run: wrong reading (identification counted in one direction only) must disagree with M2 on a named loop-free instance; census comparison run with that wrong reading in place of M2 on states with at most 2 terms must report a disagreement on loop-free states; corrupted depth table refused by the verifier.",
        "missing_unit": "Unit: (1) a second recount of the tables of check_obstruction_readings_census by a different enumeration order; (2) the same counts one step above the bound, recorded as a new bounded statement.",
        "missing_integration": "Integration: Seam test connecting DER-95 to DER-165 on the instantiated statements.",
        "missing_e2e": "End-to-End: DAG validation run with checks covering scripts/check_obstruction_readings_census.py and tests/test_check_obstruction_readings_census.py.",
        "missing_mutation": "Mutation: Extend the expected-count mutations in tests/test_check_obstruction_readings_census.py with mutations of the enumeration itself (a dropped case, a widened class).",
    },
    "DER-166": {
        "soundness": "Finite computation in scripts/check_exchange_sign_index.py with exact integers at the stated bound (simple labelled graphs on 2..5 sites (2+8+64+1024 = 1098), two occupants, diagonal +1/-1 rephasing; no isomorphism quotient). It instantiates 2 Lean statements of DER-155 and extends none of them beyond the bound. Cost measure: graphs examined (enumeration count; not a bound on search work). Independent adversarial review with separately written recount code: 3 findings (0 high, 1 medium, 2 low); every medium and high finding was fixed and the fix reread against the script; status VERIFIED.",
        "prose_vs_code": "Node statement quotes the counts that the script compares against its expected table; every quoted count is a leaf of that table, so a changed count fails the run and the test. Differences from the Lean objects: Encoding matches the module: an edge is (u, v, c) with c a Bool, a gauge has alpha u xor alpha v = c on every edge, a step is an edge with a direction, parity is the xor of labels. The two-occupant configuration graph (configurations, hop amplitudes from the ordered-occupancy convention) is not in the Lean module and is built in the script. The module admits loops and repeated edges; configuration graphs here have neither. The breadth-first search is not the module's RootPaths construction and RootPaths is not verified here. even_of_gauge is instantiated at 330 closed walks only: the fundamental closed walks (tree path out, one non-tree edge, tree path back) of every rephasable graph, with the gauge hypothesis checked edge by edge and parity false evaluated per walk; it is not evaluated on every closed walk. The legacy odd-loop certificate is a simple cycle of length at least 4, while this script accepts any nonempty closed walk with odd label xor, so the counts are counts of this script's certificate.",
        "boundaries_assumptions": "Admissions: S0_lean_core_host. Nothing is stated above the bound. Negative cases refused by the run: rephasing with one value flipped is refused; odd walk with any one step removed is refused (all positions); bipartite alone says rephasable on the 4-site star, search says obstructed; no assignment of the square's configurations passes verify_gauge (square rebuilt inside the case); the square's odd walk is refused as an even certificate; even out-and-back walk refused as an odd certificate.",
        "missing_unit": "Unit: (1) a second recount of the tables of check_exchange_sign_index by a different enumeration order; (2) the same counts one step above the bound, recorded as a new bounded statement.",
        "missing_integration": "Integration: Seam test connecting DER-155 to DER-166 on the instantiated statements.",
        "missing_e2e": "End-to-End: DAG validation run with checks covering scripts/check_exchange_sign_index.py and tests/test_check_exchange_sign_index.py.",
        "missing_mutation": "Mutation: Extend the expected-count mutations in tests/test_check_exchange_sign_index.py with mutations of the enumeration itself (a dropped case, a widened class).",
    },
    "DER-167": {
        "soundness": "Finite computation in scripts/check_sharp_observer_census.py with exact integers at the stated bound (carriers of 3 and 4 points; 1-2 views; all tables; families of <= 2 from a pool of 4; (k, d) with k <= 4, d <= 2; forced collision for k^n <= 4096). It instantiates 10 Lean statements of DER-101 and extends none of them beyond the bound. Cost measure: observer-by-actor, family-by-question and colouring cases examined, plus interior windows checked (a count of cases, not a bound on work). Independent adversarial review with separately written recount code: 4 findings (0 high, 0 medium, 4 low); every medium and high finding was fixed and the fix reread against the script; status VERIFIED.",
        "prose_vs_code": "Node statement quotes the counts that the script compares against its expected table; every quoted count is a leaf of that table, so a changed count fails the run and the test. Differences from the Lean objects: Lean Knows/information are over a List Nat carrier and Nat -> Nat presentations for all inputs; the census uses carriers of 3 and 4 points, tables into range(n) and a pool of four questions. The sharp, absolute and sufficient view-list observers of Part 1 have no merged Lean counterpart found (grep -rn 'def Sharp' lean4/ finds only WitnessedDifference/ProbeAcquisition.lean, an evaluator read as a same-class verdict, not a view list; grep -rln 'absolute' lean4/ finds identity_not_absolute in ScopedAuthorization.lean, a different notion; grep -rn 'sharp_iff_sufficient\\|sharpObserver\\|bitObserver\\|sufficient_not_sharp' lean4 found only a mention of sharpObserver as OPEN in the ProbeAcquisition.lean docstring (line 52)). The capacity counts (Part 3) instantiate DER-100 instead.",
        "boundaries_assumptions": "Admissions: S0_lean_core_host. Nothing is stated above the bound. Negative cases refused by the run: colouring (2,1) with one position changed so that exactly one window repeats is refused by the checker; every constructed colouring extended by one position is refused (one more window than k^(2d+1)); one-view observer holding {0} on the 3-point carrier is refused by the absoluteness test (merges 1 and 2); the wrong criterion 'some pair is separated' accepts it and so disagrees on that instance; exhaustive search at n = k^(2d+1)+2d+2 finds no window-distinct colouring for 7 pairs (k,d).",
        "missing_unit": "Unit: (1) a second recount of the tables of check_sharp_observer_census by a different enumeration order; (2) the same counts one step above the bound, recorded as a new bounded statement.",
        "missing_integration": "Integration: Seam test connecting DER-101 to DER-167 on the instantiated statements.",
        "missing_e2e": "End-to-End: DAG validation run with checks covering scripts/check_sharp_observer_census.py and tests/test_check_sharp_observer_census.py.",
        "missing_mutation": "Mutation: Extend the expected-count mutations in tests/test_check_sharp_observer_census.py with mutations of the enumeration itself (a dropped case, a widened class).",
    },
    "DER-168": {
        "soundness": "Finite computation in scripts/check_orbit_periodicity_census.py with exact integers at the stated bound (census A: carrier 3, 3 operations, 192 runs at fuel 12; census B: all n^n functions on n points, n = 1..5, 16739 runs). It instantiates 4 Lean statements of DER-126 and extends none of them beyond the bound. Cost measure: runs examined (orbits computed); not a bound on work. Independent adversarial review with separately written recount code: 3 findings (0 high, 1 medium, 2 low); every medium and high finding was fixed and the fix reread against the script; status VERIFIED.",
        "prose_vs_code": "Node statement quotes the counts that the script compares against its expected table; every quoted count is a leaf of that table, so a changed count fails the run and the test. Differences from the Lean objects: Same orbit (orbit g x 0 = x, orbit g x (t+1) = g (orbit g x t)) on values below n. The Lean allows any g mapping [0,n) into itself; the script enumerates all such g for n <= 5 and, in the recorded setting, builds g from a program (the datum is kept where no operation is enabled and the run halts). The tape check has no Lean counterpart. Operations are listed in sorted order (setting_json.ops); the legacy runs use index order; the census over all programs does not depend on the labelling, and the control (1,1,1) is the legacy forever program under the sorted labelling. The cycle_period_sum_ge instance checks all admissible (i,k) with i,k <= 2n on a window of 3n steps, not the all-t hypothesis.",
        "boundaries_assumptions": "Admissions: S0_lean_core_host, S5_additive_cost_target. Nothing is stated above the bound. Negative cases refused by the run: period halved on named run (choice (1,0,-1), start 0, period 2 -> 1) refused by tape check; period 3 claimed as 1 on named run (choice (1,1,0), start 0) refused by tape check; claimed bound preperiod + period <= n - 1 (task: repetition in the orbit of x under g; class: every g on [0,n), x < n, all admissible (i,k); cost: i + k) refuted by the n-cycle for n = 1..5, every admissible pair with i,k <= 2n checked.",
        "missing_unit": "Unit: (1) a second recount of the tables of check_orbit_periodicity_census by a different enumeration order; (2) the same counts one step above the bound, recorded as a new bounded statement.",
        "missing_integration": "Integration: Seam test connecting DER-126 to DER-168 on the instantiated statements.",
        "missing_e2e": "End-to-End: DAG validation run with checks covering scripts/check_orbit_periodicity_census.py and tests/test_check_orbit_periodicity_census.py.",
        "missing_mutation": "Mutation: Extend the expected-count mutations in tests/test_check_orbit_periodicity_census.py with mutations of the enumeration itself (a dropped case, a widened class).",
    },
    "DER-169": {
        "soundness": "Finite computation in scripts/check_natural_section_holonomy_census.py with exact integers at the stated bound (Part A k=2,3: P2-P6, triangle, square, star, ladder; k=4: P2-P4, triangle, square, star. Part B: nine graphs at k=2,3,4 plus square_plus_edge at k=4.). It instantiates 8 Lean statements of DER-132 and extends none of them beyond the bound. Cost measure: transport assignments examined (Part A) plus (graph, k) configuration graphs analysed (Part B); an item count, not a bound on work. Independent adversarial review with separately written recount code: 5 findings (0 high, 2 medium, 3 low); every medium and high finding was fixed and the fix reread against the script; status PLAUSIBLE.",
        "prose_vs_code": "Node statement quotes the counts that the script compares against its expected table; every quoted count is a leaf of that table, so a changed count fails the run and the test. Differences from the Lean objects: Every census instance is a connected graph (or, in the hop fixtures, a graph of configurations split into components) with the root fixed per component, so the constant-roots hypothesis hroot of section_iff_loops_fixed holds for every instance; the forest is a breadth-first tree and the generator of a non-tree arrow is its closure through the tree (section_iff_generators shape). The Lean module works over HFamily with a pair bundle (a section picks an admissible pair); the arrow-assignment census uses a single fibre point per object and permutations of k points, while the hop-fixture part uses ordered pairs of distinct indices as in the module. The module's star and square statements concern the hop fixtures (flip map), not the arbitrary-assignment census; the counts are finite checks at the stated bound and do not carry the criterion without hroot or for any other graph, k or family.",
        "boundaries_assumptions": "Admissions: S0_lean_core_host. Nothing is stated above the bound. Negative cases refused by the run: square k=2 with one swapped arrow: the claimed section (0,0,0,0) is refused by the verifier, and the unswapped square accepts it; arrow-wise criterion on P2 (swap, p=0) says no section through 0 while the search finds one; parity criterion says clean on the k=3 hard-core square while the search finds no section.",
        "missing_unit": "Unit: (1) a second recount of the tables of check_natural_section_holonomy_census by a different enumeration order; (2) the same counts one step above the bound, recorded as a new bounded statement.",
        "missing_integration": "Integration: Seam test connecting DER-132 to DER-169 on the instantiated statements.",
        "missing_e2e": "End-to-End: DAG validation run with checks covering scripts/check_natural_section_holonomy_census.py and tests/test_check_natural_section_holonomy_census.py.",
        "missing_mutation": "Mutation: Extend the expected-count mutations in tests/test_check_natural_section_holonomy_census.py with mutations of the enumeration itself (a dropped case, a widened class).",
    },
    "DER-170": {
        "soundness": "Finite computation in scripts/check_chord_square_repair_census.py with exact integers at the stated bound (N in {2,3,4}; all N^5 assignments, N^4 labellings, N^5 targets each). It instantiates 11 Lean statements of DER-133 and extends none of them beyond the bound. Cost measure: work units: labelling checks plus assignment-target comparisons. Independent adversarial review with separately written recount code: 3 findings (0 high, 1 medium, 2 low); every medium and high finding was fixed and the fix reread against the script; status VERIFIED.",
        "prose_vs_code": "Node statement quotes the counts that the script compares against its expected table; every quoted count is a leaf of that table, so a changed count fails the run and the test. Differences from the Lean objects: Same arrow order, orientations, faces and chord (e03). Lean: any group structure, phase family of hops, price over gauge repairs w - d0 theta. Here: Z_N, section as potential, price over all N^5 targets (same set, since flat assignments are coboundaries: coboundary_of_flat, flux1_d0, flux2_d0).",
        "boundaries_assumptions": "Admissions: S0_lean_core_host, S5_additive_cost_target. Nothing is stated above the bound. Negative cases refused by the run: outer-blind criterion on (0,0,0,0,1) in Z_3 says flat, search says no section (must disagree); price-2 assignment (1,0,1,0,0) in Z_3: all 10 one-arrow repair claims refused; an honest 2-arrow repair accepted.",
        "missing_unit": "Unit: (1) a second recount of the tables of check_chord_square_repair_census by a different enumeration order; (2) the same counts one step above the bound, recorded as a new bounded statement.",
        "missing_integration": "Integration: Seam test connecting DER-133 to DER-170 on the instantiated statements.",
        "missing_e2e": "End-to-End: DAG validation run with checks covering scripts/check_chord_square_repair_census.py and tests/test_check_chord_square_repair_census.py.",
        "missing_mutation": "Mutation: Extend the expected-count mutations in tests/test_check_chord_square_repair_census.py with mutations of the enumeration itself (a dropped case, a widened class).",
    },
    "DER-171": {
        "soundness": "Finite computation in scripts/check_probe_acquisition_census.py with exact integers at the stated bound (n <= 6 points for the minimax over consistent-partition sets; n <= 5 for the transcript recursion; negative cases at n <= 4). It instantiates 3 Lean statements of DER-122 and extends none of them beyond the bound. Cost measure: consistent-family states visited by the bitmask minimax summed over all families and n (not a bound on probe count). Independent adversarial review with separately written recount code: 5 findings (1 high, 2 medium, 2 low); every medium and high finding was fixed and the fix reread against the script; status VERIFIED.",
        "prose_vs_code": "Node statement quotes the counts that the script compares against its expected table; every quoted count is a leaf of that table, so a changed count fails the run and the test. Differences from the Lean objects: Module: Sharp evaluators computed by a rule from a protocol's transcript, actors any function Nat -> Nat; the module records the converse from fixing to an evaluator as open. Script: the actor is its induced partition, acquisition means at most one consistent partition in the family. The module decides n = N = 2 only for the promised count; n = N = 3..6 and all family values other than all-partitions are finite observations here.",
        "boundaries_assumptions": "Admissions: S0_lean_core_host, S5_additive_cost_target. Nothing is stated above the bound. Negative cases refused by the run: complete table one probe short at n=3,4 leaves two partitions (named witness pair); all fixed probe orders of length 0..2 at n=3 refused with merge-partition witness; value 3 not 2; fixed family {all apart, merge 0 1} at n=2,4 needs 1 probe not 0; at n=4 cheaper than 6; empty transcript at n=2 does not acquire; diagonal n = N = 2..6: value 0 while the promised count N(N-1)/2 is positive.",
        "missing_unit": "Unit: (1) a second recount of the tables of check_probe_acquisition_census by a different enumeration order; (2) the same counts one step above the bound, recorded as a new bounded statement.",
        "missing_integration": "Integration: Seam test connecting DER-122 to DER-171 on the instantiated statements.",
        "missing_e2e": "End-to-End: DAG validation run with checks covering scripts/check_probe_acquisition_census.py and tests/test_check_probe_acquisition_census.py.",
        "missing_mutation": "Mutation: Extend the expected-count mutations in tests/test_check_probe_acquisition_census.py with mutations of the enumeration itself (a dropped case, a widened class).",
    },
    "DER-172": {
        "soundness": "Finite computation in scripts/check_identification_undo_census.py with exact integers at the stated bound (n <= 4 terms, <= 3 assertions, relations r and s, ordered pairs u != v). It instantiates 11 Lean statements of DER-146 and extends none of them beyond the bound. Cost measure: single changes examined by the exhaustive search. Independent adversarial review with separately written recount code: 3 findings (0 high, 1 medium, 2 low); every medium and high finding was fixed and the fix reread against the script; status VERIFIED.",
        "prose_vs_code": "Node statement quotes the counts that the script compares against its expected table; every quoted count is a leaf of that table, so a changed count fails the run and the test. Differences from the Lean objects: Census states are multisets of well-formed atoms (terms below n); St allows any list. Renaming is a bijection of 0..n-1 with order ignored, as in Renaming. Changes are the four Step kinds. Legacy used reachable states with multiplicity functions and permutations of all terms.",
        "boundaries_assumptions": "Admissions: S0_lean_core_host, M3_step_history_dynamics. Nothing is stated above the bound. Negative cases refused by the run: wrong criterion both terms bare disagrees with search on (2 terms, [r 0 0]) pair (0,1); claimed restoration (2,[r 0 0]) of (2,[r 0 1]) refused for every renaming; non-bijective witness [0,0] refused.",
        "missing_unit": "Unit: (1) a second recount of the tables of check_identification_undo_census by a different enumeration order; (2) the same counts one step above the bound, recorded as a new bounded statement.",
        "missing_integration": "Integration: Seam test connecting DER-146 to DER-172 on the instantiated statements.",
        "missing_e2e": "End-to-End: DAG validation run with checks covering scripts/check_identification_undo_census.py and tests/test_check_identification_undo_census.py.",
        "missing_mutation": "Mutation: Extend the expected-count mutations in tests/test_check_identification_undo_census.py with mutations of the enumeration itself (a dropped case, a widened class).",
    },
    "OWE-18": {
        "soundness": "Open bridge obligation (0 Lean theorems, no Python check). The node states what is owed and claims no result. Vulnerability: the admission transcript_evaluator_converse_admission stays a named hypothesis until the discharge condition is met.",
        "prose_vs_code": "Prose names the source, the carried neighbours, the admission and the discharge. Code tracks the node as OWED with motivates_bridge edges from DER-122 and no outgoing edge.",
        "boundaries_assumptions": "Admission: Sharpness of a transcript-computed evaluator on every partition-fixing probe transcript is admitted as a hypothesis; only the necessity half and the complete-table case are carried. Discharge: A Lean rule R : Tr -> Eval with axiom report within propext and Quot.sound such that, for all n and T, Fixes n T implies R T is Sharp on 0..n-1 for every actor consistent with T; or a carried countermodel for the candidate rule.",
        "missing_unit": "Unit: (1) a Lean statement of the owed item at its smallest instance; (2) a Python check of that instance where the item is finite.",
        "missing_integration": "Integration: Seam test from DER-122 to OWE-18 confirming that the carried statements named in the node exist in their receipts.",
        "missing_e2e": "End-to-End: DAG validation plus tripartite audit run confirming the node stays NON_PERFECTED while open.",
        "missing_mutation": "Mutation: Reclassify OWE-18 as DERIVED without Lean theorems; verify DAG validation fails closed.",
    },
    "OWE-19": {
        "soundness": "Open bridge obligation (0 Lean theorems, no Python check). The node states what is owed and claims no result. Vulnerability: the admission at_most_n_probe_count_admission stays a named hypothesis until the discharge condition is met.",
        "prose_vs_code": "Prose names the source, the carried neighbours, the admission and the discharge. Code tracks the node as OWED with motivates_bridge edges from DER-122, DER-101 and no outgoing edge.",
        "boundaries_assumptions": "Admission: The probe count under a class-count promise is admitted as a hypothesis for n and N beyond the finite game model, with the protocol and rule supplied as external functions. Discharge: A core-only Lean theorem for every n and N equating the worst-case probe cost over actors with at most N classes to N(N-1)/2+(n-N)(N-1), or a carried countermodel at one pair (n, N).",
        "missing_unit": "Unit: (1) a Lean statement of the owed item at its smallest instance; (2) a Python check of that instance where the item is finite.",
        "missing_integration": "Integration: Seam test from DER-122 to OWE-19 confirming that the carried statements named in the node exist in their receipts.",
        "missing_e2e": "End-to-End: DAG validation plus tripartite audit run confirming the node stays NON_PERFECTED while open.",
        "missing_mutation": "Mutation: Reclassify OWE-19 as DERIVED without Lean theorems; verify DAG validation fails closed.",
    },
    "OWE-20": {
        "soundness": "Open bridge obligation (0 Lean theorems, no Python check). The node states what is owed and claims no result. Vulnerability: the admission exchange_linear_forest_admission stays a named hypothesis until the discharge condition is met.",
        "prose_vs_code": "Prose names the source, the carried neighbours, the admission and the discharge. Code tracks the node as OWED with motivates_bridge edges from DER-155 and no outgoing edge.",
        "boundaries_assumptions": "Admission: The linear-forest criterion is admitted as a hypothesis outside the finite census (n <= 5), with root walks per configuration component supplied when the gauge criterion is used. Discharge: A core-only Lean theorem stating, for every finite graph, that the two-occupant exchange matrix is diagonally +-1 rephasable iff each component is a path or isolated vertex, or a carried countermodel graph.",
        "missing_unit": "Unit: (1) a Lean statement of the owed item at its smallest instance; (2) a Python check of that instance where the item is finite.",
        "missing_integration": "Integration: Seam test from DER-155 to OWE-20 confirming that the carried statements named in the node exist in their receipts.",
        "missing_e2e": "End-to-End: DAG validation plus tripartite audit run confirming the node stays NON_PERFECTED while open.",
        "missing_mutation": "Mutation: Reclassify OWE-20 as DERIVED without Lean theorems; verify DAG validation fails closed.",
    },
    "OWE-21": {
        "soundness": "Open bridge obligation (0 Lean theorems, no Python check). The node states what is owed and claims no result. Vulnerability: the admission demand_decidability_admission stays a named hypothesis until the discharge condition is met.",
        "prose_vs_code": "Prose names the source, the carried neighbours, the admission and the discharge. Code tracks the node as OWED with motivates_bridge edges from DER-136, DER-106 and no outgoing edge.",
        "boundaries_assumptions": "Admission: Decidability of HasDemand at a regime is admitted as an instance argument or excluded middle on HasDemand until an enumeration over well-formed contexts is carried. Discharge: A core-only Lean function demandDecide with a theorem demandDecide S r = true iff HasDemand S r for every declared Stake S and RungRegime r.",
        "missing_unit": "Unit: (1) a Lean statement of the owed item at its smallest instance; (2) a Python check of that instance where the item is finite.",
        "missing_integration": "Integration: Seam test from DER-136 to OWE-21 confirming that the carried statements named in the node exist in their receipts.",
        "missing_e2e": "End-to-End: DAG validation plus tripartite audit run confirming the node stays NON_PERFECTED while open.",
        "missing_mutation": "Mutation: Reclassify OWE-21 as DERIVED without Lean theorems; verify DAG validation fails closed.",
    },
    "OWE-22": {
        "soundness": "Open bridge obligation (0 Lean theorems, no Python check). The node states what is owed and claims no result. Vulnerability: the admission unary_check_converse_admission stays a named hypothesis until the discharge condition is met.",
        "prose_vs_code": "Prose names the source, the carried neighbours, the admission and the discharge. Code tracks the node as OWED with motivates_bridge edges from DER-106 and no outgoing edge.",
        "boundaries_assumptions": "Admission: The converse of the unary Boolean separation check is admitted only as a hypothesis for arity-one regimes until a Lean theorem carries it. Discharge: A core-only Lean theorem that for well-formed regimes with all forms of arity one, unarySeparatedBool r i j = true iff separable r i j, with collapse read as its negation.",
        "missing_unit": "Unit: (1) a Lean statement of the owed item at its smallest instance; (2) a Python check of that instance where the item is finite.",
        "missing_integration": "Integration: Seam test from DER-106 to OWE-22 confirming that the carried statements named in the node exist in their receipts.",
        "missing_e2e": "End-to-End: DAG validation plus tripartite audit run confirming the node stays NON_PERFECTED while open.",
        "missing_mutation": "Mutation: Reclassify OWE-22 as DERIVED without Lean theorems; verify DAG validation fails closed.",
    },
    "OWE-23": {
        "soundness": "Open bridge obligation (0 Lean theorems, no Python check). The node states what is owed and claims no result. Vulnerability: the admission stake_rule_readings_admission stays a named hypothesis until the discharge condition is met.",
        "prose_vs_code": "Prose names the source, the carried neighbours, the admission and the discharge. Code tracks the node as OWED with motivates_bridge edges from DER-135 and no outgoing edge.",
        "boundaries_assumptions": "Admission: The invariance of the readings of E2, E5, E6, E7 and E9 under regime isomorphism is admitted as a hypothesis with a chosen rule-to-reading table and supplied profile-size and class-count readouts. Discharge: Core-only Lean readings of E2, E5, E6, E7 and E9 each with a theorem that the reading is carried under every Iso r s at admitted data, or a carried countermodel.",
        "missing_unit": "Unit: (1) a Lean statement of the owed item at its smallest instance; (2) a Python check of that instance where the item is finite.",
        "missing_integration": "Integration: Seam test from DER-135 to OWE-23 confirming that the carried statements named in the node exist in their receipts.",
        "missing_e2e": "End-to-End: DAG validation plus tripartite audit run confirming the node stays NON_PERFECTED while open.",
        "missing_mutation": "Mutation: Reclassify OWE-23 as DERIVED without Lean theorems; verify DAG validation fails closed.",
    },
    "OWE-24": {
        "soundness": "Open bridge obligation (0 Lean theorems, no Python check). The node states what is owed and claims no result. Vulnerability: the admission engine_simulation_morphism_admission stays a named hypothesis until the discharge condition is met.",
        "prose_vs_code": "Prose names the source, the carried neighbours, the admission and the discharge. Code tracks the node as OWED with motivates_bridge edges from DER-74 and no outgoing edge.",
        "boundaries_assumptions": "Admission: A behavioural simulation relation and run semantics for engine declarations are admitted as supplied choices until a Lean definition and a decided initial-member statement are carried. Discharge: A core-only Lean simulation order on EngineDecl with run semantics and a decided theorem that allEngines has, or has not, an initial member under it.",
        "missing_unit": "Unit: (1) a Lean statement of the owed item at its smallest instance; (2) a Python check of that instance where the item is finite.",
        "missing_integration": "Integration: Seam test from DER-74 to OWE-24 confirming that the carried statements named in the node exist in their receipts.",
        "missing_e2e": "End-to-End: DAG validation plus tripartite audit run confirming the node stays NON_PERFECTED while open.",
        "missing_mutation": "Mutation: Reclassify OWE-24 as DERIVED without Lean theorems; verify DAG validation fails closed.",
    },
    "OWE-25": {
        "soundness": "Open bridge obligation (0 Lean theorems, no Python check). The node states what is owed and claims no result. Vulnerability: the admission rule_label_map_capability_admission stays a named hypothesis until the discharge condition is met.",
        "prose_vs_code": "Prose names the source, the carried neighbours, the admission and the discharge. Code tracks the node as OWED with motivates_bridge edges from DER-135, DER-74 and no outgoing edge.",
        "boundaries_assumptions": "Admission: The refined capability list per stake rule is a chosen declaration, and any minimum over engines built from it needs its class and cost measure stated. Discharge: A core-only Lean definition of the refined list with its label-map entry computed from the rule's reading, a theorem that E3 and E4 receive different lists, and the least refined count over allEngines stated with task, class and cost measure.",
        "missing_unit": "Unit: (1) a Lean statement of the owed item at its smallest instance; (2) a Python check of that instance where the item is finite.",
        "missing_integration": "Integration: Seam test from DER-135 to OWE-25 confirming that the carried statements named in the node exist in their receipts.",
        "missing_e2e": "End-to-End: DAG validation plus tripartite audit run confirming the node stays NON_PERFECTED while open.",
        "missing_mutation": "Mutation: Reclassify OWE-25 as DERIVED without Lean theorems; verify DAG validation fails closed.",
    },
    "OWE-26": {
        "soundness": "Open bridge obligation (0 Lean theorems, no Python check). The node states what is owed and claims no result. Vulnerability: the admission carrying_criterion_sufficiency_admission stays a named hypothesis until the discharge condition is met.",
        "prose_vs_code": "Prose names the source, the carried neighbours, the admission and the discharge. Code tracks the node as OWED with motivates_bridge edges from DER-145, DER-144 and no outgoing edge.",
        "boundaries_assumptions": "Admission: The existence of a carrying map from g to h enters as a hypothesis on the pair of states, under the record reading by occurrence count and admission typed as an assertion addition. Discharge: A core-only Lean theorem that a carrying map from g to h yields Reach16 g h k for some k, or a carried countermodel.",
        "missing_unit": "Unit: (1) a Lean statement of the owed item at its smallest instance; (2) a Python check of that instance where the item is finite.",
        "missing_integration": "Integration: Seam test from DER-145 to OWE-26 confirming that the carried statements named in the node exist in their receipts.",
        "missing_e2e": "End-to-End: DAG validation plus tripartite audit run confirming the node stays NON_PERFECTED while open.",
        "missing_mutation": "Mutation: Reclassify OWE-26 as DERIVED without Lean theorems; verify DAG validation fails closed.",
    },
    "OWE-27": {
        "soundness": "Open bridge obligation (0 Lean theorems, no Python check). The node states what is owed and claims no result. Vulnerability: the admission class_count_representative_length_admission stays a named hypothesis until the discharge condition is met.",
        "prose_vs_code": "Prose names the source, the carried neighbours, the admission and the discharge. Code tracks the node as OWED with motivates_bridge edges from DER-137, DER-106 and no outgoing edge.",
        "boundaries_assumptions": "Admission: Equal length of two representative lists of one regime is used only through excluded middle on collapse over every well formed context, or a supplied decision of collapse. Discharge: A core-only Lean theorem that any two representative lists of one RungRegime have equal length, or a carried regime with two such lists of different lengths.",
        "missing_unit": "Unit: (1) a Lean statement of the owed item at its smallest instance; (2) a Python check of that instance where the item is finite.",
        "missing_integration": "Integration: Seam test from DER-137 to OWE-27 confirming that the carried statements named in the node exist in their receipts.",
        "missing_e2e": "End-to-End: DAG validation plus tripartite audit run confirming the node stays NON_PERFECTED while open.",
        "missing_mutation": "Mutation: Reclassify OWE-27 as DERIVED without Lean theorems; verify DAG validation fails closed.",
    },
    "OWE-28": {
        "soundness": "Open bridge obligation (0 Lean theorems, no Python check). The node states what is owed and claims no result. Vulnerability: the admission holonomy_root_choice_admission stays a named hypothesis until the discharge condition is met.",
        "prose_vs_code": "Prose names the source, the carried neighbours, the admission and the discharge. Code tracks the node as OWED with motivates_bridge edges from DER-132 and no outgoing edge.",
        "boundaries_assumptions": "Admission: A choice of one base root per walk-component of the forest (Classical.choice), needed to state the holonomy criterion without the constant-roots hypothesis. Discharge: A core-only Lean derivation of the holonomy criterion for every Forest without hroot.",
        "missing_unit": "Unit: (1) a Lean statement of the owed item at its smallest instance; (2) a Python check of that instance where the item is finite.",
        "missing_integration": "Integration: Seam test from DER-132 to OWE-28 confirming that the carried statements named in the node exist in their receipts.",
        "missing_e2e": "End-to-End: DAG validation plus tripartite audit run confirming the node stays NON_PERFECTED while open.",
        "missing_mutation": "Mutation: Reclassify OWE-28 as DERIVED without Lean theorems; verify DAG validation fails closed.",
    },
    "OWE-29": {
        "soundness": "Open bridge obligation (0 Lean theorems, no Python check). The node states what is owed and claims no result. Vulnerability: the admission heterogeneous_crossing_carrier_admission stays a named hypothesis until the discharge condition is met.",
        "prose_vs_code": "Prose names the source, the carried neighbours, the admission and the discharge. Code tracks the node as OWED with motivates_bridge edges from DER-131, DER-132 and no outgoing edge.",
        "boundaries_assumptions": "Admission: A supplied presentation isomorphism with explicit inverse on each crossing arrow between objects of different carrier types. Discharge: A core-only Lean fixture for a heterogeneous family with two distinct carrier types and an inhabited crossing arrow, deciding natural-section existence, or a core-only statement relating the flat-family embedding to such families.",
        "missing_unit": "Unit: (1) a Lean statement of the owed item at its smallest instance; (2) a Python check of that instance where the item is finite.",
        "missing_integration": "Integration: Seam test from DER-131 to OWE-29 confirming that the carried statements named in the node exist in their receipts.",
        "missing_e2e": "End-to-End: DAG validation plus tripartite audit run confirming the node stays NON_PERFECTED while open.",
        "missing_mutation": "Mutation: Reclassify OWE-29 as DERIVED without Lean theorems; verify DAG validation fails closed.",
    },
    "OWE-30": {
        "soundness": "Open bridge obligation (0 Lean theorems, no Python check). The node states what is owed and claims no result. Vulnerability: the admission presentation_record_equality_admission stays a named hypothesis until the discharge condition is met.",
        "prose_vs_code": "Prose names the source, the carried neighbours, the admission and the discharge. Code tracks the node as OWED with motivates_bridge edges from DER-130 and no outgoing edge.",
        "boundaries_assumptions": "Admission: The operation laws on presentation isomorphisms are read on the transported pair map, not as equalities of records. Discharge: Core-only Lean theorems of the PresIso record equalities for refl, symm and trans, or a carried countermodel.",
        "missing_unit": "Unit: (1) a Lean statement of the owed item at its smallest instance; (2) a Python check of that instance where the item is finite.",
        "missing_integration": "Integration: Seam test from DER-130 to OWE-30 confirming that the carried statements named in the node exist in their receipts.",
        "missing_e2e": "End-to-End: DAG validation plus tripartite audit run confirming the node stays NON_PERFECTED while open.",
        "missing_mutation": "Mutation: Reclassify OWE-30 as DERIVED without Lean theorems; verify DAG validation fails closed.",
    },
    "OWE-31": {
        "soundness": "Open bridge obligation (0 Lean theorems, no Python check). The node states what is owed and claims no result. Vulnerability: the admission family_arrow_relations_admission stays a named hypothesis until the discharge condition is met.",
        "prose_vs_code": "Prose names the source, the carried neighbours, the admission and the discharge. Code tracks the node as OWED with motivates_bridge edges from DER-130 and no outgoing edge.",
        "boundaries_assumptions": "Admission: Arrows of a declared family are free generators; a relation among arrows is a supplied equation where one is used. Discharge: A core-only Lean definition of families with relations among arrows with the naturality equivalence for the closure, or a carried countermodel.",
        "missing_unit": "Unit: (1) a Lean statement of the owed item at its smallest instance; (2) a Python check of that instance where the item is finite.",
        "missing_integration": "Integration: Seam test from DER-130 to OWE-31 confirming that the carried statements named in the node exist in their receipts.",
        "missing_e2e": "End-to-End: DAG validation plus tripartite audit run confirming the node stays NON_PERFECTED while open.",
        "missing_mutation": "Mutation: Reclassify OWE-31 as DERIVED without Lean theorems; verify DAG validation fails closed.",
    },
    "OWE-32": {
        "soundness": "Open bridge obligation (0 Lean theorems, no Python check). The node states what is owed and claims no result. Vulnerability: the admission heterogeneous_family_closure_admission stays a named hypothesis until the discharge condition is met.",
        "prose_vs_code": "Prose names the source, the carried neighbours, the admission and the discharge. Code tracks the node as OWED with motivates_bridge edges from DER-130 and no outgoing edge.",
        "boundaries_assumptions": "Admission: Closure under inverses and composites is defined on flat families only; a closed heterogeneous family is supplied. Discharge: A core-only Lean definition of the closure of an HFamily with the naturality equivalence, or a carried countermodel.",
        "missing_unit": "Unit: (1) a Lean statement of the owed item at its smallest instance; (2) a Python check of that instance where the item is finite.",
        "missing_integration": "Integration: Seam test from DER-130 to OWE-32 confirming that the carried statements named in the node exist in their receipts.",
        "missing_e2e": "End-to-End: DAG validation plus tripartite audit run confirming the node stays NON_PERFECTED while open.",
        "missing_mutation": "Mutation: Reclassify OWE-32 as DERIVED without Lean theorems; verify DAG validation fails closed.",
    },
    "OWE-33": {
        "soundness": "Open bridge obligation (0 Lean theorems, no Python check). The node states what is owed and claims no result. Vulnerability: the admission obstruction_witness_under_closure_admission stays a named hypothesis until the discharge condition is met.",
        "prose_vs_code": "Prose names the source, the carried neighbours, the admission and the discharge. Code tracks the node as OWED with motivates_bridge edges from DER-130 and no outgoing edge.",
        "boundaries_assumptions": "Admission: The fixed-point obstruction witness is read on the declared family before closing. Discharge: A core-only Lean theorem relating the obstruction witness of a family to that of its closure, or a carried family whose witness data differs after closing.",
        "missing_unit": "Unit: (1) a Lean statement of the owed item at its smallest instance; (2) a Python check of that instance where the item is finite.",
        "missing_integration": "Integration: Seam test from DER-130 to OWE-33 confirming that the carried statements named in the node exist in their receipts.",
        "missing_e2e": "End-to-End: DAG validation plus tripartite audit run confirming the node stays NON_PERFECTED while open.",
        "missing_mutation": "Mutation: Reclassify OWE-33 as DERIVED without Lean theorems; verify DAG validation fails closed.",
    },
    "OWE-34": {
        "soundness": "Open bridge obligation (0 Lean theorems, no Python check). The node states what is owed and claims no result. Vulnerability: the admission translation_event_list_selection_admission stays a named hypothesis until the discharge condition is met.",
        "prose_vs_code": "Prose names the source, the carried neighbours, the admission and the discharge. Code tracks the node as OWED with motivates_bridge edges from DER-127 and no outgoing edge.",
        "boundaries_assumptions": "Admission: The target event lists of a translation between step systems are supplied by its author, not selected by a rule. Discharge: A core-only Lean selection construction for a stated class of source systems, or a carried countermodel showing that the lists are not determined by the source.",
        "missing_unit": "Unit: (1) a Lean statement of the owed item at its smallest instance; (2) a Python check of that instance where the item is finite.",
        "missing_integration": "Integration: Seam test from DER-127 to OWE-34 confirming that the carried statements named in the node exist in their receipts.",
        "missing_e2e": "End-to-End: DAG validation plus tripartite audit run confirming the node stays NON_PERFECTED while open.",
        "missing_mutation": "Mutation: Reclassify OWE-34 as DERIVED without Lean theorems; verify DAG validation fails closed.",
    },
    "OWE-35": {
        "soundness": "Open bridge obligation (0 Lean theorems, no Python check). The node states what is owed and claims no result. Vulnerability: the admission record_totals_map_admission stays a named hypothesis until the discharge condition is met.",
        "prose_vs_code": "Prose names the source, the carried neighbours, the admission and the discharge. Code tracks the node as OWED with motivates_bridge edges from DER-144, DER-145 and no outgoing edge.",
        "boundaries_assumptions": "Admission: The pair-level record change system and the aggregate totals change system are declared separately, and their identification through a totals map is a chosen reading. Discharge: A core-only Lean totals map from the record state with a theorem that record changes map to aggregate changes with equal potentials, or a decided case where they do not.",
        "missing_unit": "Unit: (1) a Lean statement of the owed item at its smallest instance; (2) a Python check of that instance where the item is finite.",
        "missing_integration": "Integration: Seam test from DER-144 to OWE-35 confirming that the carried statements named in the node exist in their receipts.",
        "missing_e2e": "End-to-End: DAG validation plus tripartite audit run confirming the node stays NON_PERFECTED while open.",
        "missing_mutation": "Mutation: Reclassify OWE-35 as DERIVED without Lean theorems; verify DAG validation fails closed.",
    },
    "OWE-36": {
        "soundness": "Open bridge obligation (0 Lean theorems, no Python check). The node states what is owed and claims no result. Vulnerability: the admission undone_excluded_middle_admission stays a named hypothesis until the discharge condition is met.",
        "prose_vs_code": "Prose names the source, the carried neighbours, the admission and the discharge. Code tracks the node as OWED with motivates_bridge edges from DER-146 and no outgoing edge.",
        "boundaries_assumptions": "Admission: Excluded middle on the proposition Undone G H (decidability of whether one later change restores G up to renaming). Discharge: A core-only Lean theorem of totality of the leftover classification, for example through a decision procedure for Undone over the finitely many successors of H.",
        "missing_unit": "Unit: (1) a Lean statement of the owed item at its smallest instance; (2) a Python check of that instance where the item is finite.",
        "missing_integration": "Integration: Seam test from DER-146 to OWE-36 confirming that the carried statements named in the node exist in their receipts.",
        "missing_e2e": "End-to-End: DAG validation plus tripartite audit run confirming the node stays NON_PERFECTED while open.",
        "missing_mutation": "Mutation: Reclassify OWE-36 as DERIVED without Lean theorems; verify DAG validation fails closed.",
    },
    "OWE-37": {
        "soundness": "Open bridge obligation (0 Lean theorems, no Python check). The node states what is owed and claims no result. Vulnerability: the admission ordered_pair_edge_cochain_translation_admission stays a named hypothesis until the discharge condition is met.",
        "prose_vs_code": "Prose names the source, the carried neighbours, the admission and the discharge. Code tracks the node as OWED with motivates_bridge edges from DER-97, DER-148, DER-114 and no outgoing edge.",
        "boundaries_assumptions": "Admission: A chosen presentation of the ordered pairs of a state, loops included, as oriented weighted edges of a declared complex for the cochain problem. Discharge: A core-only Lean theorem relating the least shift sum to Phi_1 for a stated class of tables, or a carried statement of the matching of weights and orientations with the exact residual no shift moves.",
        "missing_unit": "Unit: (1) a Lean statement of the owed item at its smallest instance; (2) a Python check of that instance where the item is finite.",
        "missing_integration": "Integration: Seam test from DER-97 to OWE-37 confirming that the carried statements named in the node exist in their receipts.",
        "missing_e2e": "End-to-End: DAG validation plus tripartite audit run confirming the node stays NON_PERFECTED while open.",
        "missing_mutation": "Mutation: Reclassify OWE-37 as DERIVED without Lean theorems; verify DAG validation fails closed.",
    },
    "OWE-38": {
        "soundness": "Open bridge obligation (0 Lean theorems, no Python check). The node states what is owed and claims no result. Vulnerability: the admission split_colouring_domain_admission stays a named hypothesis until the discharge condition is met.",
        "prose_vs_code": "Prose names the source, the carried neighbours, the admission and the discharge. Code tracks the node as OWED with motivates_bridge edges from DER-147 and no outgoing edge.",
        "boundaries_assumptions": "Admission: The colouring is defined on all of Nat and only the endpoints of asserted pairs are tested. Discharge: A core-only Lean theorem that the least split number is at least the size of any clique of asserted pairs, with a fixture where the bound is strict.",
        "missing_unit": "Unit: (1) a Lean statement of the owed item at its smallest instance; (2) a Python check of that instance where the item is finite.",
        "missing_integration": "Integration: Seam test from DER-147 to OWE-38 confirming that the carried statements named in the node exist in their receipts.",
        "missing_e2e": "End-to-End: DAG validation plus tripartite audit run confirming the node stays NON_PERFECTED while open.",
        "missing_mutation": "Mutation: Reclassify OWE-38 as DERIVED without Lean theorems; verify DAG validation fails closed.",
    },
    "OWE-39": {
        "soundness": "Open bridge obligation (0 Lean theorems, no Python check). The node states what is owed and claims no result. Vulnerability: the admission stake_weaker_than_uniform_admission stays a named hypothesis until the discharge condition is met.",
        "prose_vs_code": "Prose names the source, the carried neighbours, the admission and the discharge. Code tracks the node as OWED with motivates_bridge edges from DER-106 and no outgoing edge.",
        "boundaries_assumptions": "Admission: A chosen condition on the declared stake, weaker than Uniform, used as a hypothesis for two-way demand transport along an Iso. Discharge: A core-only Lean theorem that two-way demand transport along every Iso implies Uniform S, or a carried non-uniform stake with that transport.",
        "missing_unit": "Unit: (1) a Lean statement of the owed item at its smallest instance; (2) a Python check of that instance where the item is finite.",
        "missing_integration": "Integration: Seam test from DER-106 to OWE-39 confirming that the carried statements named in the node exist in their receipts.",
        "missing_e2e": "End-to-End: DAG validation plus tripartite audit run confirming the node stays NON_PERFECTED while open.",
        "missing_mutation": "Mutation: Reclassify OWE-39 as DERIVED without Lean theorems; verify DAG validation fails closed.",
    },
    "OWE-40": {
        "soundness": "Open bridge obligation (0 Lean theorems, no Python check). The node states what is owed and claims no result. Vulnerability: the admission exhaustion_step_keep_admission stays a named hypothesis until the discharge condition is met.",
        "prose_vs_code": "Prose names the source, the carried neighbours, the admission and the discharge. Code tracks the node as OWED with motivates_bridge edges from DER-106 and no outgoing edge.",
        "boundaries_assumptions": "Admission: An event-by-event analysis of Exhausted and Distinguishes on RungRegime, taken as a hypothesis where used. Discharge: Core-only Lean theorems on RungRegime for the two step-keep statements, the fresh-form statement, the two genesis statements and the four begin and end exhibits, or a carried fixture showing a legacy form fails on RungRegime with the corrected statement.",
        "missing_unit": "Unit: (1) a Lean statement of the owed item at its smallest instance; (2) a Python check of that instance where the item is finite.",
        "missing_integration": "Integration: Seam test from DER-106 to OWE-40 confirming that the carried statements named in the node exist in their receipts.",
        "missing_e2e": "End-to-End: DAG validation plus tripartite audit run confirming the node stays NON_PERFECTED while open.",
        "missing_mutation": "Mutation: Reclassify OWE-40 as DERIVED without Lean theorems; verify DAG validation fails closed.",
    },
    "OWE-41": {
        "soundness": "Open bridge obligation (0 Lean theorems, no Python check). The node states what is owed and claims no result. Vulnerability: the admission cost_bound_attainment_admission stays a named hypothesis until the discharge condition is met.",
        "prose_vs_code": "Prose names the source, the carried neighbours, the admission and the discharge. Code tracks the node as OWED with motivates_bridge edges from DER-95 and no outgoing edge.",
        "boundaries_assumptions": "Admission: Attainment of the unobstructed change-count bound at a target, taken as a hypothesis per target where used. Discharge: A core-only Lean theorem giving, for each loop-free well-formed target with a = 0 and b in {0,1}, a Reach17 sequence of n changes with n + 3 = costA g and n + 4 = costB g.",
        "missing_unit": "Unit: (1) a Lean statement of the owed item at its smallest instance; (2) a Python check of that instance where the item is finite.",
        "missing_integration": "Integration: Seam test from DER-95 to OWE-41 confirming that the carried statements named in the node exist in their receipts.",
        "missing_e2e": "End-to-End: DAG validation plus tripartite audit run confirming the node stays NON_PERFECTED while open.",
        "missing_mutation": "Mutation: Reclassify OWE-41 as DERIVED without Lean theorems; verify DAG validation fails closed.",
    },
    "OWE-42": {
        "soundness": "Open bridge obligation (0 Lean theorems, no Python check). The node states what is owed and claims no result. Vulnerability: the admission eighth_seed_named_forms_admission stays a named hypothesis until the discharge condition is met.",
        "prose_vs_code": "Prose names the source, the carried neighbours, the admission and the discharge. Code tracks the node as OWED with motivates_bridge edges from DER-99 and no outgoing edge.",
        "boundaries_assumptions": "Admission: A two-relation carrier with two named terms and a destroyed-given cost, chosen where the named forms of additivity and reachability are used. Discharge: Core-only Lean theorems for per-relation additivity of the destroyed-given cost and for reachability by the r part, on a two-relation carrier with two named terms.",
        "missing_unit": "Unit: (1) a Lean statement of the owed item at its smallest instance; (2) a Python check of that instance where the item is finite.",
        "missing_integration": "Integration: Seam test from DER-99 to OWE-42 confirming that the carried statements named in the node exist in their receipts.",
        "missing_e2e": "End-to-End: DAG validation plus tripartite audit run confirming the node stays NON_PERFECTED while open.",
        "missing_mutation": "Mutation: Reclassify OWE-42 as DERIVED without Lean theorems; verify DAG validation fails closed.",
    },
    "OWE-43": {
        "soundness": "Open bridge obligation (0 Lean theorems, no Python check). The node states what is owed and claims no result. Vulnerability: the admission de_bruijn_window_sequence_admission stays a named hypothesis until the discharge condition is met.",
        "prose_vs_code": "Prose names the source, the carried neighbours, the admission and the discharge. Code tracks the node as OWED with motivates_bridge edges from DER-100 and no outgoing edge.",
        "boundaries_assumptions": "Admission: Existence of a linear sequence over k symbols whose windows of length 2d+1 are pairwise distinct and exhaust the k^(2d+1) words, for every k and d, is admitted as an external classical theorem; it is carried in core Lean only at radius 0 and, for two colours, at radii 1 and 2. Discharge: A core-only Lean construction, for every k >= 1 and d >= 0, of a colouring below k on {0, ..., k^(2d+1)+2d+1} with pairwise distinct deep radius-d windows.",
        "missing_unit": "Unit: (1) a Lean statement of the owed item at its smallest instance; (2) a Python check of that instance where the item is finite.",
        "missing_integration": "Integration: Seam test from DER-100 to OWE-43 confirming that the carried statements named in the node exist in their receipts.",
        "missing_e2e": "End-to-End: DAG validation plus tripartite audit run confirming the node stays NON_PERFECTED while open.",
        "missing_mutation": "Mutation: Reclassify OWE-43 as DERIVED without Lean theorems; verify DAG validation fails closed.",
    },
    "OWE-44": {
        "soundness": "Open bridge obligation (0 Lean theorems, no Python check). The node states what is owed and claims no result. Vulnerability: the admission located_relation_admission stays a named hypothesis until the discharge condition is met.",
        "prose_vs_code": "Prose names the source, the carried neighbours, the admission and the discharge. Code tracks the node as OWED with motivates_bridge edges from DER-103, DER-90 and no outgoing edge.",
        "boundaries_assumptions": "Admission: A Boolean locating function for the relation of a Setting, supplied per use. Discharge: For each of the four cells, a core-only Lean derivation, a core-only Lean statement tying it to a named principle with carried status, or a carried countermodel.",
        "missing_unit": "Unit: (1) a Lean statement of the owed item at its smallest instance; (2) a Python check of that instance where the item is finite.",
        "missing_integration": "Integration: Seam test from DER-103 to OWE-44 confirming that the carried statements named in the node exist in their receipts.",
        "missing_e2e": "End-to-End: DAG validation plus tripartite audit run confirming the node stays NON_PERFECTED while open.",
        "missing_mutation": "Mutation: Reclassify OWE-44 as DERIVED without Lean theorems; verify DAG validation fails closed.",
    },
    "OWE-45": {
        "soundness": "Open bridge obligation (0 Lean theorems, no Python check). The node states what is owed and claims no result. Vulnerability: the admission decidable_carrier_equality_admission stays a named hypothesis until the discharge condition is met.",
        "prose_vs_code": "Prose names the source, the carried neighbours, the admission and the discharge. Code tracks the node as OWED with motivates_bridge edges from DER-112 and no outgoing edge.",
        "boundaries_assumptions": "Admission: Decidable equality on the carrier, supplied as an explicit instance argument. Discharge: A core-only Lean theorem of the converse without a DecidableEq instance, or a carried reduction of it to a named principle with carried status.",
        "missing_unit": "Unit: (1) a Lean statement of the owed item at its smallest instance; (2) a Python check of that instance where the item is finite.",
        "missing_integration": "Integration: Seam test from DER-112 to OWE-45 confirming that the carried statements named in the node exist in their receipts.",
        "missing_e2e": "End-to-End: DAG validation plus tripartite audit run confirming the node stays NON_PERFECTED while open.",
        "missing_mutation": "Mutation: Reclassify OWE-45 as DERIVED without Lean theorems; verify DAG validation fails closed.",
    },
    "OWE-46": {
        "soundness": "Open bridge obligation (0 Lean theorems, no Python check). The node states what is owed and claims no result. Vulnerability: the admission real_analysis_host_admission stays a named hypothesis until the discharge condition is met.",
        "prose_vs_code": "Prose names the source, the carried neighbours, the admission and the discharge. Code tracks the node as OWED with motivates_bridge edges from DER-107 and no outgoing edge.",
        "boundaries_assumptions": "Admission: A real-analysis host (reals, derivatives, differentiable weights, one-parameter groups) supplied as a declared admission. Discharge: A Lean theorem of the smooth statement over a declared analysis host with both premises shown needed.",
        "missing_unit": "Unit: (1) a Lean statement of the owed item at its smallest instance; (2) a Python check of that instance where the item is finite.",
        "missing_integration": "Integration: Seam test from DER-107 to OWE-46 confirming that the carried statements named in the node exist in their receipts.",
        "missing_e2e": "End-to-End: DAG validation plus tripartite audit run confirming the node stays NON_PERFECTED while open.",
        "missing_mutation": "Mutation: Reclassify OWE-46 as DERIVED without Lean theorems; verify DAG validation fails closed.",
    },
}

_LEGACY_WAVE4_ADV2 = {
    "DER-165": {
        "id": "DER-165",
        "code": "FINITE-COMPUTATION-OBSTRUCTION-READINGS-CENSUS",
        "layer": "3_POST_SEAL_SEPARATION_AND_RETENTION",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Bounded census (at most 3 terms): M1/M2 obstruction readings, refuse/perform closures, written vs class",
        "current_coverage": {
            "lean_theorems_count": 9,
            "python_checks": [
                "scripts/check_obstruction_readings_census.py",
                "tests/test_check_obstruction_readings_census.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 4,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests recounting the tables of check_obstruction_readings_census by an independent enumeration.",
            "Boundary unit tests at the smallest instance of each family in the bound.",
            "Property unit tests comparing each count with the closed form where one is carried.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-95.",
            "Integration tests that each instantiated Lean statement name is present in its receipt.",
            "Admission integration tests for S0_lean_core_host, S5_additive_cost_target, M3_step_history_dynamics.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end run of the script, its test and DAG validation with checks.",
            "Cross-facet correspondence tests against the legacy receipts named in the statement.",
            "Full expected-count mutation run via tests/test_check_obstruction_readings_census.py.",
        ],
        "missing_mutation_tests": [
            "Enumeration mutation tests (a dropped case must change a count).",
            "Negative-case mutation tests (an accepted wrong claim must fail the run).",
            "Bound mutation tests (a changed bound must change the cost count).",
        ],
    },
    "DER-166": {
        "id": "DER-166",
        "code": "FINITE-COMPUTATION-TWO-OCCUPANT-EXCHANGE-SIGN-INDEX",
        "layer": "3_FINITE_OBSTRUCTION_AND_GAUGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Bounded census: two-occupant exchange rephasing on all 1,098 labelled graphs with 2 to 5 sites",
        "current_coverage": {
            "lean_theorems_count": 2,
            "python_checks": [
                "scripts/check_exchange_sign_index.py",
                "tests/test_check_exchange_sign_index.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 2,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests recounting the tables of check_exchange_sign_index by an independent enumeration.",
            "Boundary unit tests at the smallest instance of each family in the bound.",
            "Property unit tests comparing each count with the closed form where one is carried.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-155.",
            "Integration tests that each instantiated Lean statement name is present in its receipt.",
            "Admission integration tests for S0_lean_core_host.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end run of the script, its test and DAG validation with checks.",
            "Cross-facet correspondence tests against the legacy receipts named in the statement.",
            "Full expected-count mutation run via tests/test_check_exchange_sign_index.py.",
        ],
        "missing_mutation_tests": [
            "Enumeration mutation tests (a dropped case must change a count).",
            "Negative-case mutation tests (an accepted wrong claim must fail the run).",
            "Bound mutation tests (a changed bound must change the cost count).",
        ],
    },
    "DER-167": {
        "id": "DER-167",
        "code": "FINITE-COMPUTATION-SHARP-OBSERVER-KNOWLEDGE-AND-WINDOW-CAPACITY-CENSUS",
        "layer": "3_POST_SEAL_SEPARATION_AND_RETENTION",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Bounded census: sharp observers, family knowledge on 3-4 points, window-distinct colourings for k<=4, d<=2",
        "current_coverage": {
            "lean_theorems_count": 10,
            "python_checks": [
                "scripts/check_sharp_observer_census.py",
                "tests/test_check_sharp_observer_census.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 3,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests recounting the tables of check_sharp_observer_census by an independent enumeration.",
            "Boundary unit tests at the smallest instance of each family in the bound.",
            "Property unit tests comparing each count with the closed form where one is carried.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-101.",
            "Integration tests that each instantiated Lean statement name is present in its receipt.",
            "Admission integration tests for S0_lean_core_host.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end run of the script, its test and DAG validation with checks.",
            "Cross-facet correspondence tests against the legacy receipts named in the statement.",
            "Full expected-count mutation run via tests/test_check_sharp_observer_census.py.",
        ],
        "missing_mutation_tests": [
            "Enumeration mutation tests (a dropped case must change a count).",
            "Negative-case mutation tests (an accepted wrong claim must fail the run).",
            "Bound mutation tests (a changed bound must change the cost count).",
        ],
    },
    "DER-168": {
        "id": "DER-168",
        "code": "FINITE-COMPUTATION-ORBIT-PERIODICITY-CENSUS",
        "layer": "6_WDP_CANONICAL_REPLAY_AND_BRIDGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Bounded census: orbit preperiod and period on a 3-datum setting (192 runs) and all maps on n <= 5 points",
        "current_coverage": {
            "lean_theorems_count": 4,
            "python_checks": [
                "scripts/check_orbit_periodicity_census.py",
                "tests/test_check_orbit_periodicity_census.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 3,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests recounting the tables of check_orbit_periodicity_census by an independent enumeration.",
            "Boundary unit tests at the smallest instance of each family in the bound.",
            "Property unit tests comparing each count with the closed form where one is carried.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-126.",
            "Integration tests that each instantiated Lean statement name is present in its receipt.",
            "Admission integration tests for S0_lean_core_host, S5_additive_cost_target.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end run of the script, its test and DAG validation with checks.",
            "Cross-facet correspondence tests against the legacy receipts named in the statement.",
            "Full expected-count mutation run via tests/test_check_orbit_periodicity_census.py.",
        ],
        "missing_mutation_tests": [
            "Enumeration mutation tests (a dropped case must change a count).",
            "Negative-case mutation tests (an accepted wrong claim must fail the run).",
            "Bound mutation tests (a changed bound must change the cost count).",
        ],
    },
    "DER-169": {
        "id": "DER-169",
        "code": "FINITE-COMPUTATION-NATURAL-SECTION-HOLONOMY-CENSUS",
        "layer": "4_LOCAL_GLOBAL_AND_L1_GEOMETRY",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Bounded census: natural sections, holonomy criterion vs section search, hop-fixture group orders",
        "current_coverage": {
            "lean_theorems_count": 8,
            "python_checks": [
                "scripts/check_natural_section_holonomy_census.py",
                "tests/test_check_natural_section_holonomy_census.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 2,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests recounting the tables of check_natural_section_holonomy_census by an independent enumeration.",
            "Boundary unit tests at the smallest instance of each family in the bound.",
            "Property unit tests comparing each count with the closed form where one is carried.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-132.",
            "Integration tests that each instantiated Lean statement name is present in its receipt.",
            "Admission integration tests for S0_lean_core_host.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end run of the script, its test and DAG validation with checks.",
            "Cross-facet correspondence tests against the legacy receipts named in the statement.",
            "Full expected-count mutation run via tests/test_check_natural_section_holonomy_census.py.",
        ],
        "missing_mutation_tests": [
            "Enumeration mutation tests (a dropped case must change a count).",
            "Negative-case mutation tests (an accepted wrong claim must fail the run).",
            "Bound mutation tests (a changed bound must change the cost count).",
        ],
    },
    "DER-170": {
        "id": "DER-170",
        "code": "FINITE-COMPUTATION-CHORD-SQUARE-REPAIR-CENSUS",
        "layer": "4_LOCAL_GLOBAL_AND_L1_GEOMETRY",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Bounded census: chord-square sections, outer-blind cases, gauge classes and repair price over Z_N, N <= 4",
        "current_coverage": {
            "lean_theorems_count": 11,
            "python_checks": [
                "scripts/check_chord_square_repair_census.py",
                "tests/test_check_chord_square_repair_census.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 3,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests recounting the tables of check_chord_square_repair_census by an independent enumeration.",
            "Boundary unit tests at the smallest instance of each family in the bound.",
            "Property unit tests comparing each count with the closed form where one is carried.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-133.",
            "Integration tests that each instantiated Lean statement name is present in its receipt.",
            "Admission integration tests for S0_lean_core_host, S5_additive_cost_target.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end run of the script, its test and DAG validation with checks.",
            "Cross-facet correspondence tests against the legacy receipts named in the statement.",
            "Full expected-count mutation run via tests/test_check_chord_square_repair_census.py.",
        ],
        "missing_mutation_tests": [
            "Enumeration mutation tests (a dropped case must change a count).",
            "Negative-case mutation tests (an accepted wrong claim must fail the run).",
            "Bound mutation tests (a changed bound must change the cost count).",
        ],
    },
    "DER-171": {
        "id": "DER-171",
        "code": "FINITE-COMPUTATION-PROBE-ACQUISITION-CENSUS",
        "layer": "3_POST_SEAL_SEPARATION_AND_RETENTION",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Bounded census (n <= 6): exact equality-probe game values for all, exactly-N and at-most-N class families",
        "current_coverage": {
            "lean_theorems_count": 3,
            "python_checks": [
                "scripts/check_probe_acquisition_census.py",
                "tests/test_check_probe_acquisition_census.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 3,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests recounting the tables of check_probe_acquisition_census by an independent enumeration.",
            "Boundary unit tests at the smallest instance of each family in the bound.",
            "Property unit tests comparing each count with the closed form where one is carried.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-122.",
            "Integration tests that each instantiated Lean statement name is present in its receipt.",
            "Admission integration tests for S0_lean_core_host, S5_additive_cost_target.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end run of the script, its test and DAG validation with checks.",
            "Cross-facet correspondence tests against the legacy receipts named in the statement.",
            "Full expected-count mutation run via tests/test_check_probe_acquisition_census.py.",
        ],
        "missing_mutation_tests": [
            "Enumeration mutation tests (a dropped case must change a count).",
            "Negative-case mutation tests (an accepted wrong claim must fail the run).",
            "Bound mutation tests (a changed bound must change the cost count).",
        ],
    },
    "DER-172": {
        "id": "DER-172",
        "code": "FINITE-COMPUTATION-IDENTIFICATION-UNDO-CENSUS",
        "layer": "6_WDP_CANONICAL_REPLAY_AND_BRIDGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Bounded census: identification undone by one change vs bare criterion, states n<=4, <=3 assertions",
        "current_coverage": {
            "lean_theorems_count": 11,
            "python_checks": [
                "scripts/check_identification_undo_census.py",
                "tests/test_check_identification_undo_census.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 3,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests recounting the tables of check_identification_undo_census by an independent enumeration.",
            "Boundary unit tests at the smallest instance of each family in the bound.",
            "Property unit tests comparing each count with the closed form where one is carried.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-146.",
            "Integration tests that each instantiated Lean statement name is present in its receipt.",
            "Admission integration tests for S0_lean_core_host, M3_step_history_dynamics.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end run of the script, its test and DAG validation with checks.",
            "Cross-facet correspondence tests against the legacy receipts named in the statement.",
            "Full expected-count mutation run via tests/test_check_identification_undo_census.py.",
        ],
        "missing_mutation_tests": [
            "Enumeration mutation tests (a dropped case must change a count).",
            "Negative-case mutation tests (an accepted wrong claim must fail the run).",
            "Bound mutation tests (a changed bound must change the cost count).",
        ],
    },
    "OWE-18": {
        "id": "OWE-18",
        "code": "PROBE-ACQUISITION-TRANSCRIPT-EVALUATOR-CONVERSE",
        "layer": "6_OWED_BRIDGES",
        "bucket": "OWED",
        "status_detail": "OPEN_PROOF_OBLIGATION",
        "title": "Evaluator computed from a partition-fixing probe transcript, sharp for every consistent actor",
        "current_coverage": {
            "lean_theorems_count": 0,
            "python_checks": [],
            "standalone_python_mechanization": False,
            "meta_validation_only": False,
            "incoming_edge_count": 1,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests of the owed statement at its smallest instance.",
            "Boundary unit tests on the carried neighbours the statement cites.",
            "Counterexample unit tests searching small instances for a countermodel.",
        ],
        "missing_integration_tests": [
            "Integration tests that OWE-18 is registered in admissions_catalog under transcript_evaluator_converse_admission.",
            "Upstream integration tests from DER-122.",
            "Tripartite audit integration tests that the node is classified NON_PERFECTED.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end ledger audit tracing the item from its legacy source row to the node.",
            "DAG validation end-to-end tests with the node present.",
            "Ledger consistency end-to-end tests between the node and the wave OWED table.",
        ],
        "missing_mutation_tests": [
            "Admission catalog mutation tests deleting transcript_evaluator_converse_admission.",
            "Edge kind mutation tests changing an incoming motivates_bridge edge to derives.",
            "Status mutation tests marking OWE-18 DERIVED without Lean formalization.",
        ],
    },
    "OWE-19": {
        "id": "OWE-19",
        "code": "PROBE-ACQUISITION-AT-MOST-N-CLASSES-COUNT",
        "layer": "6_OWED_BRIDGES",
        "bucket": "OWED",
        "status_detail": "OPEN_PROOF_OBLIGATION",
        "title": "Probe acquisition count under an at-most-N-classes promise: N(N-1)/2 + (n-N)(N-1) for every n and N",
        "current_coverage": {
            "lean_theorems_count": 0,
            "python_checks": [],
            "standalone_python_mechanization": False,
            "meta_validation_only": False,
            "incoming_edge_count": 2,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests of the owed statement at its smallest instance.",
            "Boundary unit tests on the carried neighbours the statement cites.",
            "Counterexample unit tests searching small instances for a countermodel.",
        ],
        "missing_integration_tests": [
            "Integration tests that OWE-19 is registered in admissions_catalog under at_most_n_probe_count_admission.",
            "Upstream integration tests from DER-122, DER-101.",
            "Tripartite audit integration tests that the node is classified NON_PERFECTED.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end ledger audit tracing the item from its legacy source row to the node.",
            "DAG validation end-to-end tests with the node present.",
            "Ledger consistency end-to-end tests between the node and the wave OWED table.",
        ],
        "missing_mutation_tests": [
            "Admission catalog mutation tests deleting at_most_n_probe_count_admission.",
            "Edge kind mutation tests changing an incoming motivates_bridge edge to derives.",
            "Status mutation tests marking OWE-19 DERIVED without Lean formalization.",
        ],
    },
    "OWE-20": {
        "id": "OWE-20",
        "code": "EXCHANGE-MATRIX-LINEAR-FOREST-REPHASING-CRITERION",
        "layer": "6_OWED_BRIDGES",
        "bucket": "OWED",
        "status_detail": "OPEN_PROOF_OBLIGATION",
        "title": "Two-occupant exchange matrix is diagonally sign-rephasable iff every component is a path or isolated vertex",
        "current_coverage": {
            "lean_theorems_count": 0,
            "python_checks": [],
            "standalone_python_mechanization": False,
            "meta_validation_only": False,
            "incoming_edge_count": 1,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests of the owed statement at its smallest instance.",
            "Boundary unit tests on the carried neighbours the statement cites.",
            "Counterexample unit tests searching small instances for a countermodel.",
        ],
        "missing_integration_tests": [
            "Integration tests that OWE-20 is registered in admissions_catalog under exchange_linear_forest_admission.",
            "Upstream integration tests from DER-155.",
            "Tripartite audit integration tests that the node is classified NON_PERFECTED.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end ledger audit tracing the item from its legacy source row to the node.",
            "DAG validation end-to-end tests with the node present.",
            "Ledger consistency end-to-end tests between the node and the wave OWED table.",
        ],
        "missing_mutation_tests": [
            "Admission catalog mutation tests deleting exchange_linear_forest_admission.",
            "Edge kind mutation tests changing an incoming motivates_bridge edge to derives.",
            "Status mutation tests marking OWE-20 DERIVED without Lean formalization.",
        ],
    },
    "OWE-21": {
        "id": "OWE-21",
        "code": "RUNG-REGIME-DEMAND-DECISION-PROCEDURE",
        "layer": "6_OWED_BRIDGES",
        "bucket": "OWED",
        "status_detail": "OPEN_PROOF_OBLIGATION",
        "title": "Decision procedure for a stake demand at a rung regime over its finitely many well-formed contexts",
        "current_coverage": {
            "lean_theorems_count": 0,
            "python_checks": [],
            "standalone_python_mechanization": False,
            "meta_validation_only": False,
            "incoming_edge_count": 2,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests of the owed statement at its smallest instance.",
            "Boundary unit tests on the carried neighbours the statement cites.",
            "Counterexample unit tests searching small instances for a countermodel.",
        ],
        "missing_integration_tests": [
            "Integration tests that OWE-21 is registered in admissions_catalog under demand_decidability_admission.",
            "Upstream integration tests from DER-136, DER-106.",
            "Tripartite audit integration tests that the node is classified NON_PERFECTED.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end ledger audit tracing the item from its legacy source row to the node.",
            "DAG validation end-to-end tests with the node present.",
            "Ledger consistency end-to-end tests between the node and the wave OWED table.",
        ],
        "missing_mutation_tests": [
            "Admission catalog mutation tests deleting demand_decidability_admission.",
            "Edge kind mutation tests changing an incoming motivates_bridge edge to derives.",
            "Status mutation tests marking OWE-21 DERIVED without Lean formalization.",
        ],
    },
    "OWE-22": {
        "id": "OWE-22",
        "code": "UNARY-BOOLEAN-SEPARATION-CONVERSE-ARITY-ONE",
        "layer": "6_OWED_BRIDGES",
        "bucket": "OWED",
        "status_detail": "OPEN_PROOF_OBLIGATION",
        "title": "Converse of the unary Boolean separation check for rung regimes whose forms all have arity one",
        "current_coverage": {
            "lean_theorems_count": 0,
            "python_checks": [],
            "standalone_python_mechanization": False,
            "meta_validation_only": False,
            "incoming_edge_count": 1,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests of the owed statement at its smallest instance.",
            "Boundary unit tests on the carried neighbours the statement cites.",
            "Counterexample unit tests searching small instances for a countermodel.",
        ],
        "missing_integration_tests": [
            "Integration tests that OWE-22 is registered in admissions_catalog under unary_check_converse_admission.",
            "Upstream integration tests from DER-106.",
            "Tripartite audit integration tests that the node is classified NON_PERFECTED.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end ledger audit tracing the item from its legacy source row to the node.",
            "DAG validation end-to-end tests with the node present.",
            "Ledger consistency end-to-end tests between the node and the wave OWED table.",
        ],
        "missing_mutation_tests": [
            "Admission catalog mutation tests deleting unary_check_converse_admission.",
            "Edge kind mutation tests changing an incoming motivates_bridge edge to derives.",
            "Status mutation tests marking OWE-22 DERIVED without Lean formalization.",
        ],
    },
    "OWE-23": {
        "id": "OWE-23",
        "code": "STAKE-RULES-E2-E5-E6-E7-E9-READINGS-ISO-INVARIANCE",
        "layer": "6_OWED_BRIDGES",
        "bucket": "OWED",
        "status_detail": "OPEN_PROOF_OBLIGATION",
        "title": "Readings of the stake rules E2, E5, E6, E7 and E9 and their invariance under regime isomorphism",
        "current_coverage": {
            "lean_theorems_count": 0,
            "python_checks": [],
            "standalone_python_mechanization": False,
            "meta_validation_only": False,
            "incoming_edge_count": 1,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests of the owed statement at its smallest instance.",
            "Boundary unit tests on the carried neighbours the statement cites.",
            "Counterexample unit tests searching small instances for a countermodel.",
        ],
        "missing_integration_tests": [
            "Integration tests that OWE-23 is registered in admissions_catalog under stake_rule_readings_admission.",
            "Upstream integration tests from DER-135.",
            "Tripartite audit integration tests that the node is classified NON_PERFECTED.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end ledger audit tracing the item from its legacy source row to the node.",
            "DAG validation end-to-end tests with the node present.",
            "Ledger consistency end-to-end tests between the node and the wave OWED table.",
        ],
        "missing_mutation_tests": [
            "Admission catalog mutation tests deleting stake_rule_readings_admission.",
            "Edge kind mutation tests changing an incoming motivates_bridge edge to derives.",
            "Status mutation tests marking OWE-23 DERIVED without Lean formalization.",
        ],
    },
    "OWE-24": {
        "id": "OWE-24",
        "code": "ENGINE-CLASS-SIMULATION-MORPHISM-INITIAL-MEMBER",
        "layer": "6_OWED_BRIDGES",
        "bucket": "OWED",
        "status_detail": "OPEN_PROOF_OBLIGATION",
        "title": "Behavioural simulation between engine declarations and whether the 144-member class has an initial member",
        "current_coverage": {
            "lean_theorems_count": 0,
            "python_checks": [],
            "standalone_python_mechanization": False,
            "meta_validation_only": False,
            "incoming_edge_count": 1,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests of the owed statement at its smallest instance.",
            "Boundary unit tests on the carried neighbours the statement cites.",
            "Counterexample unit tests searching small instances for a countermodel.",
        ],
        "missing_integration_tests": [
            "Integration tests that OWE-24 is registered in admissions_catalog under engine_simulation_morphism_admission.",
            "Upstream integration tests from DER-74.",
            "Tripartite audit integration tests that the node is classified NON_PERFECTED.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end ledger audit tracing the item from its legacy source row to the node.",
            "DAG validation end-to-end tests with the node present.",
            "Ledger consistency end-to-end tests between the node and the wave OWED table.",
        ],
        "missing_mutation_tests": [
            "Admission catalog mutation tests deleting engine_simulation_morphism_admission.",
            "Edge kind mutation tests changing an incoming motivates_bridge edge to derives.",
            "Status mutation tests marking OWE-24 DERIVED without Lean formalization.",
        ],
    },
    "OWE-25": {
        "id": "OWE-25",
        "code": "RULE-LABEL-MAP-CAPABILITY-FINER-COUNT",
        "layer": "6_OWED_BRIDGES",
        "bucket": "OWED",
        "status_detail": "OPEN_PROOF_OBLIGATION",
        "title": "Label-map capability separating stake rules that read one observable (finer capability count)",
        "current_coverage": {
            "lean_theorems_count": 0,
            "python_checks": [],
            "standalone_python_mechanization": False,
            "meta_validation_only": False,
            "incoming_edge_count": 2,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests of the owed statement at its smallest instance.",
            "Boundary unit tests on the carried neighbours the statement cites.",
            "Counterexample unit tests searching small instances for a countermodel.",
        ],
        "missing_integration_tests": [
            "Integration tests that OWE-25 is registered in admissions_catalog under rule_label_map_capability_admission.",
            "Upstream integration tests from DER-135, DER-74.",
            "Tripartite audit integration tests that the node is classified NON_PERFECTED.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end ledger audit tracing the item from its legacy source row to the node.",
            "DAG validation end-to-end tests with the node present.",
            "Ledger consistency end-to-end tests between the node and the wave OWED table.",
        ],
        "missing_mutation_tests": [
            "Admission catalog mutation tests deleting rule_label_map_capability_admission.",
            "Edge kind mutation tests changing an incoming motivates_bridge edge to derives.",
            "Status mutation tests marking OWE-25 DERIVED without Lean formalization.",
        ],
    },
    "OWE-26": {
        "id": "OWE-26",
        "code": "FEEDBACK-RECORD-CARRYING-CRITERION-SUFFICIENCY",
        "layer": "6_OWED_BRIDGES",
        "bucket": "OWED",
        "status_detail": "OPEN_PROOF_OBLIGATION",
        "title": "Sufficiency of the carrying criterion for reachability between feedback record states",
        "current_coverage": {
            "lean_theorems_count": 0,
            "python_checks": [],
            "standalone_python_mechanization": False,
            "meta_validation_only": False,
            "incoming_edge_count": 2,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests of the owed statement at its smallest instance.",
            "Boundary unit tests on the carried neighbours the statement cites.",
            "Counterexample unit tests searching small instances for a countermodel.",
        ],
        "missing_integration_tests": [
            "Integration tests that OWE-26 is registered in admissions_catalog under carrying_criterion_sufficiency_admission.",
            "Upstream integration tests from DER-145, DER-144.",
            "Tripartite audit integration tests that the node is classified NON_PERFECTED.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end ledger audit tracing the item from its legacy source row to the node.",
            "DAG validation end-to-end tests with the node present.",
            "Ledger consistency end-to-end tests between the node and the wave OWED table.",
        ],
        "missing_mutation_tests": [
            "Admission catalog mutation tests deleting carrying_criterion_sufficiency_admission.",
            "Edge kind mutation tests changing an incoming motivates_bridge edge to derives.",
            "Status mutation tests marking OWE-26 DERIVED without Lean formalization.",
        ],
    },
    "OWE-27": {
        "id": "OWE-27",
        "code": "RUNG-REGIME-CLASS-COUNT-REPRESENTATIVE-LIST-LENGTH",
        "layer": "6_OWED_BRIDGES",
        "bucket": "OWED",
        "status_detail": "OPEN_PROOF_OBLIGATION",
        "title": "Class count of a rung regime as a number: equal length of any two representative lists",
        "current_coverage": {
            "lean_theorems_count": 0,
            "python_checks": [],
            "standalone_python_mechanization": False,
            "meta_validation_only": False,
            "incoming_edge_count": 2,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests of the owed statement at its smallest instance.",
            "Boundary unit tests on the carried neighbours the statement cites.",
            "Counterexample unit tests searching small instances for a countermodel.",
        ],
        "missing_integration_tests": [
            "Integration tests that OWE-27 is registered in admissions_catalog under class_count_representative_length_admission.",
            "Upstream integration tests from DER-137, DER-106.",
            "Tripartite audit integration tests that the node is classified NON_PERFECTED.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end ledger audit tracing the item from its legacy source row to the node.",
            "DAG validation end-to-end tests with the node present.",
            "Ledger consistency end-to-end tests between the node and the wave OWED table.",
        ],
        "missing_mutation_tests": [
            "Admission catalog mutation tests deleting class_count_representative_length_admission.",
            "Edge kind mutation tests changing an incoming motivates_bridge edge to derives.",
            "Status mutation tests marking OWE-27 DERIVED without Lean formalization.",
        ],
    },
    "OWE-28": {
        "id": "OWE-28",
        "code": "NATURAL-SECTION-HOLONOMY-WITHOUT-ROOT-CHOICE",
        "layer": "6_OWED_BRIDGES",
        "bucket": "OWED",
        "status_detail": "OPEN_PROOF_OBLIGATION",
        "title": "Holonomy Criterion for Natural Sections Without the Constant-Roots Hypothesis (Choice-Priced)",
        "current_coverage": {
            "lean_theorems_count": 0,
            "python_checks": [],
            "standalone_python_mechanization": False,
            "meta_validation_only": False,
            "incoming_edge_count": 1,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests of the owed statement at its smallest instance.",
            "Boundary unit tests on the carried neighbours the statement cites.",
            "Counterexample unit tests searching small instances for a countermodel.",
        ],
        "missing_integration_tests": [
            "Integration tests that OWE-28 is registered in admissions_catalog under holonomy_root_choice_admission.",
            "Upstream integration tests from DER-132.",
            "Tripartite audit integration tests that the node is classified NON_PERFECTED.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end ledger audit tracing the item from its legacy source row to the node.",
            "DAG validation end-to-end tests with the node present.",
            "Ledger consistency end-to-end tests between the node and the wave OWED table.",
        ],
        "missing_mutation_tests": [
            "Admission catalog mutation tests deleting holonomy_root_choice_admission.",
            "Edge kind mutation tests changing an incoming motivates_bridge edge to derives.",
            "Status mutation tests marking OWE-28 DERIVED without Lean formalization.",
        ],
    },
    "OWE-29": {
        "id": "OWE-29",
        "code": "FAMILY-EMBEDDING-HETEROGENEOUS-CROSSING-CARRIERS",
        "layer": "6_OWED_BRIDGES",
        "bucket": "OWED",
        "status_detail": "OPEN_PROOF_OBLIGATION",
        "title": "Natural Sections Across Arrows Between Objects of Different Carrier Types (Heterogeneous Crossing)",
        "current_coverage": {
            "lean_theorems_count": 0,
            "python_checks": [],
            "standalone_python_mechanization": False,
            "meta_validation_only": False,
            "incoming_edge_count": 2,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests of the owed statement at its smallest instance.",
            "Boundary unit tests on the carried neighbours the statement cites.",
            "Counterexample unit tests searching small instances for a countermodel.",
        ],
        "missing_integration_tests": [
            "Integration tests that OWE-29 is registered in admissions_catalog under heterogeneous_crossing_carrier_admission.",
            "Upstream integration tests from DER-131, DER-132.",
            "Tripartite audit integration tests that the node is classified NON_PERFECTED.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end ledger audit tracing the item from its legacy source row to the node.",
            "DAG validation end-to-end tests with the node present.",
            "Ledger consistency end-to-end tests between the node and the wave OWED table.",
        ],
        "missing_mutation_tests": [
            "Admission catalog mutation tests deleting heterogeneous_crossing_carrier_admission.",
            "Edge kind mutation tests changing an incoming motivates_bridge edge to derives.",
            "Status mutation tests marking OWE-29 DERIVED without Lean formalization.",
        ],
    },
    "OWE-30": {
        "id": "OWE-30",
        "code": "FAMILY-CLOSURE-PRESISO-RECORD-EQUALITY-LAWS",
        "layer": "6_OWED_BRIDGES",
        "bucket": "OWED",
        "status_detail": "OPEN_PROOF_OBLIGATION",
        "title": "Record-level laws on presentation isomorphisms: equality of PresIso records for refl, symm and trans",
        "current_coverage": {
            "lean_theorems_count": 0,
            "python_checks": [],
            "standalone_python_mechanization": False,
            "meta_validation_only": False,
            "incoming_edge_count": 1,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests of the owed statement at its smallest instance.",
            "Boundary unit tests on the carried neighbours the statement cites.",
            "Counterexample unit tests searching small instances for a countermodel.",
        ],
        "missing_integration_tests": [
            "Integration tests that OWE-30 is registered in admissions_catalog under presentation_record_equality_admission.",
            "Upstream integration tests from DER-130.",
            "Tripartite audit integration tests that the node is classified NON_PERFECTED.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end ledger audit tracing the item from its legacy source row to the node.",
            "DAG validation end-to-end tests with the node present.",
            "Ledger consistency end-to-end tests between the node and the wave OWED table.",
        ],
        "missing_mutation_tests": [
            "Admission catalog mutation tests deleting presentation_record_equality_admission.",
            "Edge kind mutation tests changing an incoming motivates_bridge edge to derives.",
            "Status mutation tests marking OWE-30 DERIVED without Lean formalization.",
        ],
    },
    "OWE-31": {
        "id": "OWE-31",
        "code": "FAMILY-CLOSURE-WITH-RELATIONS-AMONG-ARROWS",
        "layer": "6_OWED_BRIDGES",
        "bucket": "OWED",
        "status_detail": "OPEN_PROOF_OBLIGATION",
        "title": "Closure and naturality for a declared family with relations among its arrows",
        "current_coverage": {
            "lean_theorems_count": 0,
            "python_checks": [],
            "standalone_python_mechanization": False,
            "meta_validation_only": False,
            "incoming_edge_count": 1,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests of the owed statement at its smallest instance.",
            "Boundary unit tests on the carried neighbours the statement cites.",
            "Counterexample unit tests searching small instances for a countermodel.",
        ],
        "missing_integration_tests": [
            "Integration tests that OWE-31 is registered in admissions_catalog under family_arrow_relations_admission.",
            "Upstream integration tests from DER-130.",
            "Tripartite audit integration tests that the node is classified NON_PERFECTED.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end ledger audit tracing the item from its legacy source row to the node.",
            "DAG validation end-to-end tests with the node present.",
            "Ledger consistency end-to-end tests between the node and the wave OWED table.",
        ],
        "missing_mutation_tests": [
            "Admission catalog mutation tests deleting family_arrow_relations_admission.",
            "Edge kind mutation tests changing an incoming motivates_bridge edge to derives.",
            "Status mutation tests marking OWE-31 DERIVED without Lean formalization.",
        ],
    },
    "OWE-32": {
        "id": "OWE-32",
        "code": "FAMILY-CLOSURE-OF-A-HETEROGENEOUS-FAMILY",
        "layer": "6_OWED_BRIDGES",
        "bucket": "OWED",
        "status_detail": "OPEN_PROOF_OBLIGATION",
        "title": "Closure of a heterogeneous family and its naturality equivalence",
        "current_coverage": {
            "lean_theorems_count": 0,
            "python_checks": [],
            "standalone_python_mechanization": False,
            "meta_validation_only": False,
            "incoming_edge_count": 1,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests of the owed statement at its smallest instance.",
            "Boundary unit tests on the carried neighbours the statement cites.",
            "Counterexample unit tests searching small instances for a countermodel.",
        ],
        "missing_integration_tests": [
            "Integration tests that OWE-32 is registered in admissions_catalog under heterogeneous_family_closure_admission.",
            "Upstream integration tests from DER-130.",
            "Tripartite audit integration tests that the node is classified NON_PERFECTED.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end ledger audit tracing the item from its legacy source row to the node.",
            "DAG validation end-to-end tests with the node present.",
            "Ledger consistency end-to-end tests between the node and the wave OWED table.",
        ],
        "missing_mutation_tests": [
            "Admission catalog mutation tests deleting heterogeneous_family_closure_admission.",
            "Edge kind mutation tests changing an incoming motivates_bridge edge to derives.",
            "Status mutation tests marking OWE-32 DERIVED without Lean formalization.",
        ],
    },
    "OWE-33": {
        "id": "OWE-33",
        "code": "FAMILY-CLOSURE-FIXED-POINT-OBSTRUCTION-WITNESS-INVARIANCE",
        "layer": "6_OWED_BRIDGES",
        "bucket": "OWED",
        "status_detail": "OPEN_PROOF_OBLIGATION",
        "title": "Invariance of the fixed-point obstruction witness data under closing a family",
        "current_coverage": {
            "lean_theorems_count": 0,
            "python_checks": [],
            "standalone_python_mechanization": False,
            "meta_validation_only": False,
            "incoming_edge_count": 1,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests of the owed statement at its smallest instance.",
            "Boundary unit tests on the carried neighbours the statement cites.",
            "Counterexample unit tests searching small instances for a countermodel.",
        ],
        "missing_integration_tests": [
            "Integration tests that OWE-33 is registered in admissions_catalog under obstruction_witness_under_closure_admission.",
            "Upstream integration tests from DER-130.",
            "Tripartite audit integration tests that the node is classified NON_PERFECTED.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end ledger audit tracing the item from its legacy source row to the node.",
            "DAG validation end-to-end tests with the node present.",
            "Ledger consistency end-to-end tests between the node and the wave OWED table.",
        ],
        "missing_mutation_tests": [
            "Admission catalog mutation tests deleting obstruction_witness_under_closure_admission.",
            "Edge kind mutation tests changing an incoming motivates_bridge edge to derives.",
            "Status mutation tests marking OWE-33 DERIVED without Lean formalization.",
        ],
    },
    "OWE-34": {
        "id": "OWE-34",
        "code": "TRANSLATION-EVENT-LIST-SELECTION-RULE",
        "layer": "6_OWED_BRIDGES",
        "bucket": "OWED",
        "status_detail": "OPEN_PROOF_OBLIGATION",
        "title": "Selection Rule or Canonicity for the Target Event Lists of a Commuting Translation Between Step Systems",
        "current_coverage": {
            "lean_theorems_count": 0,
            "python_checks": [],
            "standalone_python_mechanization": False,
            "meta_validation_only": False,
            "incoming_edge_count": 1,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests of the owed statement at its smallest instance.",
            "Boundary unit tests on the carried neighbours the statement cites.",
            "Counterexample unit tests searching small instances for a countermodel.",
        ],
        "missing_integration_tests": [
            "Integration tests that OWE-34 is registered in admissions_catalog under translation_event_list_selection_admission.",
            "Upstream integration tests from DER-127.",
            "Tripartite audit integration tests that the node is classified NON_PERFECTED.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end ledger audit tracing the item from its legacy source row to the node.",
            "DAG validation end-to-end tests with the node present.",
            "Ledger consistency end-to-end tests between the node and the wave OWED table.",
        ],
        "missing_mutation_tests": [
            "Admission catalog mutation tests deleting translation_event_list_selection_admission.",
            "Edge kind mutation tests changing an incoming motivates_bridge edge to derives.",
            "Status mutation tests marking OWE-34 DERIVED without Lean formalization.",
        ],
    },
    "OWE-35": {
        "id": "OWE-35",
        "code": "RECORD-STATE-TO-AGGREGATE-TOTALS-MAP",
        "layer": "6_OWED_BRIDGES",
        "bucket": "OWED",
        "status_detail": "OPEN_PROOF_OBLIGATION",
        "title": "Map From the Leftover-Record State to Aggregate Totals Compatible With the Change Steps and Potential",
        "current_coverage": {
            "lean_theorems_count": 0,
            "python_checks": [],
            "standalone_python_mechanization": False,
            "meta_validation_only": False,
            "incoming_edge_count": 2,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests of the owed statement at its smallest instance.",
            "Boundary unit tests on the carried neighbours the statement cites.",
            "Counterexample unit tests searching small instances for a countermodel.",
        ],
        "missing_integration_tests": [
            "Integration tests that OWE-35 is registered in admissions_catalog under record_totals_map_admission.",
            "Upstream integration tests from DER-144, DER-145.",
            "Tripartite audit integration tests that the node is classified NON_PERFECTED.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end ledger audit tracing the item from its legacy source row to the node.",
            "DAG validation end-to-end tests with the node present.",
            "Ledger consistency end-to-end tests between the node and the wave OWED table.",
        ],
        "missing_mutation_tests": [
            "Admission catalog mutation tests deleting record_totals_map_admission.",
            "Edge kind mutation tests changing an incoming motivates_bridge edge to derives.",
            "Status mutation tests marking OWE-35 DERIVED without Lean formalization.",
        ],
    },
    "OWE-36": {
        "id": "OWE-36",
        "code": "LEFTOVER-CLASSIFICATION-TOTALITY",
        "layer": "6_OWED_BRIDGES",
        "bucket": "OWED",
        "status_detail": "OPEN_PROOF_OBLIGATION",
        "title": "Totality of the Three-Outcome Leftover Classification After an Identification or Removal",
        "current_coverage": {
            "lean_theorems_count": 0,
            "python_checks": [],
            "standalone_python_mechanization": False,
            "meta_validation_only": False,
            "incoming_edge_count": 1,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests of the owed statement at its smallest instance.",
            "Boundary unit tests on the carried neighbours the statement cites.",
            "Counterexample unit tests searching small instances for a countermodel.",
        ],
        "missing_integration_tests": [
            "Integration tests that OWE-36 is registered in admissions_catalog under undone_excluded_middle_admission.",
            "Upstream integration tests from DER-146.",
            "Tripartite audit integration tests that the node is classified NON_PERFECTED.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end ledger audit tracing the item from its legacy source row to the node.",
            "DAG validation end-to-end tests with the node present.",
            "Ledger consistency end-to-end tests between the node and the wave OWED table.",
        ],
        "missing_mutation_tests": [
            "Admission catalog mutation tests deleting undone_excluded_middle_admission.",
            "Edge kind mutation tests changing an incoming motivates_bridge edge to derives.",
            "Status mutation tests marking OWE-36 DERIVED without Lean formalization.",
        ],
    },
    "OWE-37": {
        "id": "OWE-37",
        "code": "SHIFT-SUM-TO-PHI1-CARRIER-TRANSLATION",
        "layer": "6_OWED_BRIDGES",
        "bucket": "OWED",
        "status_detail": "OPEN_PROOF_OBLIGATION",
        "title": "Carrier Translation Between the Least Shift Sum Over Ordered Pairs and Phi_1 on Edge Cochains",
        "current_coverage": {
            "lean_theorems_count": 0,
            "python_checks": [],
            "standalone_python_mechanization": False,
            "meta_validation_only": False,
            "incoming_edge_count": 3,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests of the owed statement at its smallest instance.",
            "Boundary unit tests on the carried neighbours the statement cites.",
            "Counterexample unit tests searching small instances for a countermodel.",
        ],
        "missing_integration_tests": [
            "Integration tests that OWE-37 is registered in admissions_catalog under ordered_pair_edge_cochain_translation_admission.",
            "Upstream integration tests from DER-97, DER-148, DER-114.",
            "Tripartite audit integration tests that the node is classified NON_PERFECTED.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end ledger audit tracing the item from its legacy source row to the node.",
            "DAG validation end-to-end tests with the node present.",
            "Ledger consistency end-to-end tests between the node and the wave OWED table.",
        ],
        "missing_mutation_tests": [
            "Admission catalog mutation tests deleting ordered_pair_edge_cochain_translation_admission.",
            "Edge kind mutation tests changing an incoming motivates_bridge edge to derives.",
            "Status mutation tests marking OWE-37 DERIVED without Lean formalization.",
        ],
    },
    "OWE-38": {
        "id": "OWE-38",
        "code": "SPLIT-NUMBER-CLIQUE-SIZE-LOWER-BOUND",
        "layer": "6_OWED_BRIDGES",
        "bucket": "OWED",
        "status_detail": "OPEN_PROOF_OBLIGATION",
        "title": "Clique-Size Lower Bound on the Split Number of a State of the Carrying-Map Change System",
        "current_coverage": {
            "lean_theorems_count": 0,
            "python_checks": [],
            "standalone_python_mechanization": False,
            "meta_validation_only": False,
            "incoming_edge_count": 1,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests of the owed statement at its smallest instance.",
            "Boundary unit tests on the carried neighbours the statement cites.",
            "Counterexample unit tests searching small instances for a countermodel.",
        ],
        "missing_integration_tests": [
            "Integration tests that OWE-38 is registered in admissions_catalog under split_colouring_domain_admission.",
            "Upstream integration tests from DER-147.",
            "Tripartite audit integration tests that the node is classified NON_PERFECTED.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end ledger audit tracing the item from its legacy source row to the node.",
            "DAG validation end-to-end tests with the node present.",
            "Ledger consistency end-to-end tests between the node and the wave OWED table.",
        ],
        "missing_mutation_tests": [
            "Admission catalog mutation tests deleting split_colouring_domain_admission.",
            "Edge kind mutation tests changing an incoming motivates_bridge edge to derives.",
            "Status mutation tests marking OWE-38 DERIVED without Lean formalization.",
        ],
    },
    "OWE-39": {
        "id": "OWE-39",
        "code": "STAKE-UNIFORM-NECESSITY-FOR-TWO-WAY-DEMAND-TRANSPORT",
        "layer": "6_OWED_BRIDGES",
        "bucket": "OWED",
        "status_detail": "OPEN_PROOF_OBLIGATION",
        "title": "Whether two-way demand transport along every rung isomorphism forces a uniform stake",
        "current_coverage": {
            "lean_theorems_count": 0,
            "python_checks": [],
            "standalone_python_mechanization": False,
            "meta_validation_only": False,
            "incoming_edge_count": 1,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests of the owed statement at its smallest instance.",
            "Boundary unit tests on the carried neighbours the statement cites.",
            "Counterexample unit tests searching small instances for a countermodel.",
        ],
        "missing_integration_tests": [
            "Integration tests that OWE-39 is registered in admissions_catalog under stake_weaker_than_uniform_admission.",
            "Upstream integration tests from DER-106.",
            "Tripartite audit integration tests that the node is classified NON_PERFECTED.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end ledger audit tracing the item from its legacy source row to the node.",
            "DAG validation end-to-end tests with the node present.",
            "Ledger consistency end-to-end tests between the node and the wave OWED table.",
        ],
        "missing_mutation_tests": [
            "Admission catalog mutation tests deleting stake_weaker_than_uniform_admission.",
            "Edge kind mutation tests changing an incoming motivates_bridge edge to derives.",
            "Status mutation tests marking OWE-39 DERIVED without Lean formalization.",
        ],
    },
    "OWE-40": {
        "id": "OWE-40",
        "code": "EXHAUSTION-STEP-KEEP-ON-RUNG-REGIMES",
        "layer": "6_OWED_BRIDGES",
        "bucket": "OWED",
        "status_detail": "OPEN_PROOF_OBLIGATION",
        "title": "Exhaustion and distinguishing kept by supply, requirement, form and rule events on rung regimes",
        "current_coverage": {
            "lean_theorems_count": 0,
            "python_checks": [],
            "standalone_python_mechanization": False,
            "meta_validation_only": False,
            "incoming_edge_count": 1,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests of the owed statement at its smallest instance.",
            "Boundary unit tests on the carried neighbours the statement cites.",
            "Counterexample unit tests searching small instances for a countermodel.",
        ],
        "missing_integration_tests": [
            "Integration tests that OWE-40 is registered in admissions_catalog under exhaustion_step_keep_admission.",
            "Upstream integration tests from DER-106.",
            "Tripartite audit integration tests that the node is classified NON_PERFECTED.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end ledger audit tracing the item from its legacy source row to the node.",
            "DAG validation end-to-end tests with the node present.",
            "Ledger consistency end-to-end tests between the node and the wave OWED table.",
        ],
        "missing_mutation_tests": [
            "Admission catalog mutation tests deleting exhaustion_step_keep_admission.",
            "Edge kind mutation tests changing an incoming motivates_bridge edge to derives.",
            "Status mutation tests marking OWE-40 DERIVED without Lean formalization.",
        ],
    },
    "OWE-41": {
        "id": "OWE-41",
        "code": "OBSTRUCTION-READINGS-COST-BOUND-ATTAINMENT-EVERY-TARGET",
        "layer": "6_OWED_BRIDGES",
        "bucket": "OWED",
        "status_detail": "OPEN_PROOF_OBLIGATION",
        "title": "Attainment of the unobstructed change-count bound for every loop-free well-formed target",
        "current_coverage": {
            "lean_theorems_count": 0,
            "python_checks": [],
            "standalone_python_mechanization": False,
            "meta_validation_only": False,
            "incoming_edge_count": 1,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests of the owed statement at its smallest instance.",
            "Boundary unit tests on the carried neighbours the statement cites.",
            "Counterexample unit tests searching small instances for a countermodel.",
        ],
        "missing_integration_tests": [
            "Integration tests that OWE-41 is registered in admissions_catalog under cost_bound_attainment_admission.",
            "Upstream integration tests from DER-95.",
            "Tripartite audit integration tests that the node is classified NON_PERFECTED.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end ledger audit tracing the item from its legacy source row to the node.",
            "DAG validation end-to-end tests with the node present.",
            "Ledger consistency end-to-end tests between the node and the wave OWED table.",
        ],
        "missing_mutation_tests": [
            "Admission catalog mutation tests deleting cost_bound_attainment_admission.",
            "Edge kind mutation tests changing an incoming motivates_bridge edge to derives.",
            "Status mutation tests marking OWE-41 DERIVED without Lean formalization.",
        ],
    },
    "OWE-42": {
        "id": "OWE-42",
        "code": "TWO-RELATION-COST-ADDITIVITY-WITH-GIVEN-NAMES",
        "layer": "6_OWED_BRIDGES",
        "bucket": "OWED",
        "status_detail": "OPEN_PROOF_OBLIGATION",
        "title": "Additivity of change cost per relation on states with two given names, and reachability by the r part",
        "current_coverage": {
            "lean_theorems_count": 0,
            "python_checks": [],
            "standalone_python_mechanization": False,
            "meta_validation_only": False,
            "incoming_edge_count": 1,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests of the owed statement at its smallest instance.",
            "Boundary unit tests on the carried neighbours the statement cites.",
            "Counterexample unit tests searching small instances for a countermodel.",
        ],
        "missing_integration_tests": [
            "Integration tests that OWE-42 is registered in admissions_catalog under eighth_seed_named_forms_admission.",
            "Upstream integration tests from DER-99.",
            "Tripartite audit integration tests that the node is classified NON_PERFECTED.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end ledger audit tracing the item from its legacy source row to the node.",
            "DAG validation end-to-end tests with the node present.",
            "Ledger consistency end-to-end tests between the node and the wave OWED table.",
        ],
        "missing_mutation_tests": [
            "Admission catalog mutation tests deleting eighth_seed_named_forms_admission.",
            "Edge kind mutation tests changing an incoming motivates_bridge edge to derives.",
            "Status mutation tests marking OWE-42 DERIVED without Lean formalization.",
        ],
    },
    "OWE-43": {
        "id": "OWE-43",
        "code": "WINDOW-CAPACITY-THRESHOLD-MATCHING-CONSTRUCTION",
        "layer": "6_OWED_BRIDGES",
        "bucket": "OWED",
        "status_detail": "OPEN_PROOF_OBLIGATION",
        "title": "Matching construction one below the colour-window capacity threshold at every alphabet size and radius",
        "current_coverage": {
            "lean_theorems_count": 0,
            "python_checks": [],
            "standalone_python_mechanization": False,
            "meta_validation_only": False,
            "incoming_edge_count": 1,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests of the owed statement at its smallest instance.",
            "Boundary unit tests on the carried neighbours the statement cites.",
            "Counterexample unit tests searching small instances for a countermodel.",
        ],
        "missing_integration_tests": [
            "Integration tests that OWE-43 is registered in admissions_catalog under de_bruijn_window_sequence_admission.",
            "Upstream integration tests from DER-100.",
            "Tripartite audit integration tests that the node is classified NON_PERFECTED.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end ledger audit tracing the item from its legacy source row to the node.",
            "DAG validation end-to-end tests with the node present.",
            "Ledger consistency end-to-end tests between the node and the wave OWED table.",
        ],
        "missing_mutation_tests": [
            "Admission catalog mutation tests deleting de_bruijn_window_sequence_admission.",
            "Edge kind mutation tests changing an incoming motivates_bridge edge to derives.",
            "Status mutation tests marking OWE-43 DERIVED without Lean formalization.",
        ],
    },
    "OWE-44": {
        "id": "OWE-44",
        "code": "LOCATEDNESS-CELLS-INTO-BL-OF-NINE-READINGS",
        "layer": "6_OWED_BRIDGES",
        "bucket": "OWED",
        "status_detail": "OPEN_PROOF_OBLIGATION",
        "title": "The four implications into the located reading Bl of the nine readings, in core logic",
        "current_coverage": {
            "lean_theorems_count": 0,
            "python_checks": [],
            "standalone_python_mechanization": False,
            "meta_validation_only": False,
            "incoming_edge_count": 2,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests of the owed statement at its smallest instance.",
            "Boundary unit tests on the carried neighbours the statement cites.",
            "Counterexample unit tests searching small instances for a countermodel.",
        ],
        "missing_integration_tests": [
            "Integration tests that OWE-44 is registered in admissions_catalog under located_relation_admission.",
            "Upstream integration tests from DER-103, DER-90.",
            "Tripartite audit integration tests that the node is classified NON_PERFECTED.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end ledger audit tracing the item from its legacy source row to the node.",
            "DAG validation end-to-end tests with the node present.",
            "Ledger consistency end-to-end tests between the node and the wave OWED table.",
        ],
        "missing_mutation_tests": [
            "Admission catalog mutation tests deleting located_relation_admission.",
            "Edge kind mutation tests changing an incoming motivates_bridge edge to derives.",
            "Status mutation tests marking OWE-44 DERIVED without Lean formalization.",
        ],
    },
    "OWE-45": {
        "id": "OWE-45",
        "code": "HORN-ABOVE-POINT-CONVERSE-WITHOUT-DECIDABLE-EQUALITY",
        "layer": "6_OWED_BRIDGES",
        "bucket": "OWED",
        "status_detail": "OPEN_PROOF_OBLIGATION",
        "title": "Converse of the above-point identification for Horn clause sets without decidable equality",
        "current_coverage": {
            "lean_theorems_count": 0,
            "python_checks": [],
            "standalone_python_mechanization": False,
            "meta_validation_only": False,
            "incoming_edge_count": 1,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests of the owed statement at its smallest instance.",
            "Boundary unit tests on the carried neighbours the statement cites.",
            "Counterexample unit tests searching small instances for a countermodel.",
        ],
        "missing_integration_tests": [
            "Integration tests that OWE-45 is registered in admissions_catalog under decidable_carrier_equality_admission.",
            "Upstream integration tests from DER-112.",
            "Tripartite audit integration tests that the node is classified NON_PERFECTED.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end ledger audit tracing the item from its legacy source row to the node.",
            "DAG validation end-to-end tests with the node present.",
            "Ledger consistency end-to-end tests between the node and the wave OWED table.",
        ],
        "missing_mutation_tests": [
            "Admission catalog mutation tests deleting decidable_carrier_equality_admission.",
            "Edge kind mutation tests changing an incoming motivates_bridge edge to derives.",
            "Status mutation tests marking OWE-45 DERIVED without Lean formalization.",
        ],
    },
    "OWE-46": {
        "id": "OWE-46",
        "code": "SMOOTH-TIER-OF-DISCRETE-NOETHER-LADDER",
        "layer": "6_OWED_BRIDGES",
        "bucket": "OWED",
        "status_detail": "OPEN_PROOF_OBLIGATION",
        "title": "Smooth tier of the Noether ladder: invariance and stationarity over real configurations",
        "current_coverage": {
            "lean_theorems_count": 0,
            "python_checks": [],
            "standalone_python_mechanization": False,
            "meta_validation_only": False,
            "incoming_edge_count": 1,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests of the owed statement at its smallest instance.",
            "Boundary unit tests on the carried neighbours the statement cites.",
            "Counterexample unit tests searching small instances for a countermodel.",
        ],
        "missing_integration_tests": [
            "Integration tests that OWE-46 is registered in admissions_catalog under real_analysis_host_admission.",
            "Upstream integration tests from DER-107.",
            "Tripartite audit integration tests that the node is classified NON_PERFECTED.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end ledger audit tracing the item from its legacy source row to the node.",
            "DAG validation end-to-end tests with the node present.",
            "Ledger consistency end-to-end tests between the node and the wave OWED table.",
        ],
        "missing_mutation_tests": [
            "Admission catalog mutation tests deleting real_analysis_host_admission.",
            "Edge kind mutation tests changing an incoming motivates_bridge edge to derives.",
            "Status mutation tests marking OWE-46 DERIVED without Lean formalization.",
        ],
    },
}
ADV1_WDP_CRITIQUES.update(_LEGACY_WAVE4_ADV1)
ADV2_WDP_NODES.update(_LEGACY_WAVE4_ADV2)

# --- finite-to-continuum integration (register_ftc_nodes.py) begin ---
_FTC_ADV1 = {
    "DER-174": {
        "soundness": "Verified across 27 Lean theorems in FiniteToContinuum.FiniteCyclicDuality under propext and Quot.sound, no Classical.choice; the statement mutants in tests/test_ftc_lean_mutations.py fail to compile. Ported from atlas/finite_to_continuum in one session by one author and reviewed by one independent reader.",
        "prose_vs_code": "Node statement follows the module docstring and the check script docstring; the theorem names listed are those of the receipt.",
        "boundaries_assumptions": "Admission: S0_lean_core_host. Not carried: the items named OPEN/OWED in the statement, each with its own OWED node where one is owed.",
        "missing_unit": "Unit: (1) boundary instances at the smallest period or level; (2) a Python cross-check of each Lean fixture.",
        "missing_integration": "Integration: Seam test running FiniteToContinuum.FiniteCyclicDuality with the upstream module it imports or extends on one shared instance.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/ftc_finite_cyclic_duality_verification.json.",
        "missing_mutation": "Mutation: Extend the statement mutants in tests/test_ftc_lean_mutations.py with hypothesis-removal mutants for every theorem of the node."
    },
    "DER-175": {
        "soundness": "Verified across 17 Lean theorems in FiniteToContinuum.CharacterOrthogonality under propext and Quot.sound, no Classical.choice; the statement mutants in tests/test_ftc_lean_mutations.py fail to compile. Ported from atlas/finite_to_continuum in one session by one author and reviewed by one independent reader.",
        "prose_vs_code": "Node statement follows the module docstring and the check script docstring; the theorem names listed are those of the receipt.",
        "boundaries_assumptions": "Admission: S0_lean_core_host. Not carried: the items named OPEN/OWED in the statement, each with its own OWED node where one is owed.",
        "missing_unit": "Unit: (1) boundary instances at the smallest period or level; (2) a Python cross-check of each Lean fixture.",
        "missing_integration": "Integration: Seam test running FiniteToContinuum.CharacterOrthogonality with the upstream module it imports or extends on one shared instance.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/ftc_character_orthogonality_verification.json.",
        "missing_mutation": "Mutation: Extend the statement mutants in tests/test_ftc_lean_mutations.py with hypothesis-removal mutants for every theorem of the node."
    },
    "DER-176": {
        "soundness": "Verified across 27 Lean theorems in FiniteToContinuum.DyadicCharacterStabilization under propext and Quot.sound, no Classical.choice; the statement mutants in tests/test_ftc_lean_mutations.py fail to compile. Ported from atlas/finite_to_continuum in one session by one author and reviewed by one independent reader.",
        "prose_vs_code": "Node statement follows the module docstring and the check script docstring; the theorem names listed are those of the receipt.",
        "boundaries_assumptions": "Admission: S0_lean_core_host. Not carried: the items named OPEN/OWED in the statement, each with its own OWED node where one is owed.",
        "missing_unit": "Unit: (1) boundary instances at the smallest period or level; (2) a Python cross-check of each Lean fixture.",
        "missing_integration": "Integration: Seam test running FiniteToContinuum.DyadicCharacterStabilization with the upstream module it imports or extends on one shared instance.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/ftc_dyadic_character_stabilization_verification.json.",
        "missing_mutation": "Mutation: Extend the statement mutants in tests/test_ftc_lean_mutations.py with hypothesis-removal mutants for every theorem of the node."
    },
    "DER-177": {
        "soundness": "Verified across 12 Lean theorems in FiniteToContinuum.DyadicDualThreads under propext and Quot.sound, no Classical.choice; the statement mutants in tests/test_ftc_lean_mutations.py fail to compile. Ported from atlas/finite_to_continuum in one session by one author and reviewed by one independent reader.",
        "prose_vs_code": "Node statement follows the module docstring and the check script docstring; the theorem names listed are those of the receipt.",
        "boundaries_assumptions": "Admission: S0_lean_core_host. Not carried: the items named OPEN/OWED in the statement, each with its own OWED node where one is owed.",
        "missing_unit": "Unit: (1) boundary instances at the smallest period or level; (2) a Python cross-check of each Lean fixture.",
        "missing_integration": "Integration: Seam test running FiniteToContinuum.DyadicDualThreads with the upstream module it imports or extends on one shared instance.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/ftc_dyadic_dual_threads_verification.json.",
        "missing_mutation": "Mutation: Extend the statement mutants in tests/test_ftc_lean_mutations.py with hypothesis-removal mutants for every theorem of the node."
    },
    "DER-178": {
        "soundness": "Verified across 7 Lean theorems in FiniteToContinuum.CochainSymmetry under propext and Quot.sound, no Classical.choice; the statement mutants in tests/test_ftc_lean_mutations.py fail to compile. Ported from atlas/finite_to_continuum in one session by one author and reviewed by one independent reader.",
        "prose_vs_code": "Node statement follows the module docstring and the check script docstring; the theorem names listed are those of the receipt.",
        "boundaries_assumptions": "Admission: S0_lean_core_host. Not carried: the items named OPEN/OWED in the statement, each with its own OWED node where one is owed.",
        "missing_unit": "Unit: (1) boundary instances at the smallest period or level; (2) a Python cross-check of each Lean fixture.",
        "missing_integration": "Integration: Seam test running FiniteToContinuum.CochainSymmetry with the upstream module it imports or extends on one shared instance.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/ftc_cochain_symmetry_verification.json.",
        "missing_mutation": "Mutation: Extend the statement mutants in tests/test_ftc_lean_mutations.py with hypothesis-removal mutants for every theorem of the node."
    },
    "DER-179": {
        "soundness": "Verified across 6 Lean theorems in FiniteToContinuum.EnclosureAlgebra under propext and Quot.sound, no Classical.choice; the statement mutants in tests/test_ftc_lean_mutations.py fail to compile. Ported from atlas/finite_to_continuum in one session by one author and reviewed by one independent reader.",
        "prose_vs_code": "Node statement follows the module docstring and the check script docstring; the theorem names listed are those of the receipt.",
        "boundaries_assumptions": "Admission: S0_lean_core_host. Not carried: the items named OPEN/OWED in the statement, each with its own OWED node where one is owed.",
        "missing_unit": "Unit: (1) boundary instances at the smallest period or level; (2) a Python cross-check of each Lean fixture.",
        "missing_integration": "Integration: Seam test running FiniteToContinuum.EnclosureAlgebra with the upstream module it imports or extends on one shared instance.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/ftc_enclosure_algebra_verification.json.",
        "missing_mutation": "Mutation: Extend the statement mutants in tests/test_ftc_lean_mutations.py with hypothesis-removal mutants for every theorem of the node."
    },
    "DER-180": {
        "soundness": "Verified across 5 Lean theorems in FiniteToContinuum.EnclosureAlgebra under propext and Quot.sound, no Classical.choice; the statement mutants in tests/test_ftc_lean_mutations.py fail to compile. Ported from atlas/finite_to_continuum in one session by one author and reviewed by one independent reader.",
        "prose_vs_code": "Node statement follows the module docstring and the check script docstring; the theorem names listed are those of the receipt.",
        "boundaries_assumptions": "Admission: S0_lean_core_host. Not carried: the items named OPEN/OWED in the statement, each with its own OWED node where one is owed.",
        "missing_unit": "Unit: (1) boundary instances at the smallest period or level; (2) a Python cross-check of each Lean fixture.",
        "missing_integration": "Integration: Seam test running FiniteToContinuum.EnclosureAlgebra with the upstream module it imports or extends on one shared instance.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/ftc_enclosure_algebra_verification.json.",
        "missing_mutation": "Mutation: Extend the statement mutants in tests/test_ftc_lean_mutations.py with hypothesis-removal mutants for every theorem of the node."
    },
    "DER-181": {
        "soundness": "Verified across 2 Lean theorems in FiniteToContinuum.EnclosureAlgebra under propext and Quot.sound, no Classical.choice; the statement mutants in tests/test_ftc_lean_mutations.py fail to compile. Ported from atlas/finite_to_continuum in one session by one author and reviewed by one independent reader.",
        "prose_vs_code": "Node statement follows the module docstring and the check script docstring; the theorem names listed are those of the receipt.",
        "boundaries_assumptions": "Admission: S0_lean_core_host. Not carried: the items named OPEN/OWED in the statement, each with its own OWED node where one is owed.",
        "missing_unit": "Unit: (1) boundary instances at the smallest period or level; (2) a Python cross-check of each Lean fixture.",
        "missing_integration": "Integration: Seam test running FiniteToContinuum.EnclosureAlgebra with the upstream module it imports or extends on one shared instance.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/ftc_enclosure_algebra_verification.json.",
        "missing_mutation": "Mutation: Extend the statement mutants in tests/test_ftc_lean_mutations.py with hypothesis-removal mutants for every theorem of the node."
    },
    "OWE-47": {
        "soundness": "Open bridge obligation (0 Lean theorems, no Python check). The node states what is owed and claims no result. Vulnerability: the admissions dyadic_integer_thread_selection_admission and integer_thread_discrete_topology_admission stay named hypotheses until the discharge condition is met.",
        "prose_vs_code": "Prose names the source, the carried neighbours, the admission and the discharge. Code tracks the node as OWED with motivates_bridge edges from DER-177.",
        "boundaries_assumptions": "Admissions: dyadic_integer_thread_selection_admission and integer_thread_discrete_topology_admission. Discharge: as stated in the node.",
        "missing_unit": "Unit: (1) a Lean statement of the owed item at its smallest instance; (2) a Python check of that instance where the item is finite.",
        "missing_integration": "Integration: Seam test from DER-177 to OWE-47 confirming that the carried statements named in the node exist in their receipts.",
        "missing_e2e": "End-to-End: DAG validation plus tripartite audit run confirming the node stays NON_PERFECTED while open.",
        "missing_mutation": "Mutation: Reclassify OWE-47 as DERIVED without Lean theorems; verify DAG validation fails closed."
    },
    "OWE-48": {
        "soundness": "Open bridge obligation (0 Lean theorems, no Python check). The node states what is owed and claims no result. Vulnerability: the admission circle_haar_integral_admission stays a named hypothesis until the discharge condition is met.",
        "prose_vs_code": "Prose names the source, the carried neighbours, the admission and the discharge. Code tracks the node as OWED with motivates_bridge edges from DER-175, DER-176, OWE-47, OWE-49.",
        "boundaries_assumptions": "Admission: circle_haar_integral_admission. Discharge: as stated in the node.",
        "missing_unit": "Unit: (1) a Lean statement of the owed item at its smallest instance; (2) a Python check of that instance where the item is finite.",
        "missing_integration": "Integration: Seam test from DER-175 to OWE-48 confirming that the carried statements named in the node exist in their receipts.",
        "missing_e2e": "End-to-End: DAG validation plus tripartite audit run confirming the node stays NON_PERFECTED while open.",
        "missing_mutation": "Mutation: Reclassify OWE-48 as DERIVED without Lean theorems; verify DAG validation fails closed."
    },
    "OWE-49": {
        "soundness": "Open bridge obligation (0 Lean theorems, no Python check). The node states what is owed and claims no result. Vulnerability: the admission primitive_dyadic_root_tower_admission stays a named hypothesis until the discharge condition is met.",
        "prose_vs_code": "Prose names the source, the carried neighbours, the admission and the discharge. Code tracks the node as OWED with motivates_bridge edges from DER-176.",
        "boundaries_assumptions": "Admission: primitive_dyadic_root_tower_admission. Discharge: as stated in the node.",
        "missing_unit": "Unit: (1) a Lean statement of the owed item at its smallest instance; (2) a Python check of that instance where the item is finite.",
        "missing_integration": "Integration: Seam test from DER-176 to OWE-49 confirming that the carried statements named in the node exist in their receipts.",
        "missing_e2e": "End-to-End: DAG validation plus tripartite audit run confirming the node stays NON_PERFECTED while open.",
        "missing_mutation": "Mutation: Reclassify OWE-49 as DERIVED without Lean theorems; verify DAG validation fails closed."
    },
    "OWE-50": {
        "soundness": "Open bridge obligation (0 Lean theorems, no Python check). The node states what is owed and claims no result. Vulnerability: the admission declared_regularity_constant_admission stays a named hypothesis until the discharge condition is met.",
        "prose_vs_code": "Prose names the source, the carried neighbours, the admission and the discharge. Code tracks the node as OWED with motivates_bridge edges from DER-180, DER-181.",
        "boundaries_assumptions": "Admission: declared_regularity_constant_admission. Discharge: as stated in the node.",
        "missing_unit": "Unit: (1) a Lean statement of the owed item at its smallest instance; (2) a Python check of that instance where the item is finite.",
        "missing_integration": "Integration: Seam test from DER-180 to OWE-50 confirming that the carried statements named in the node exist in their receipts.",
        "missing_e2e": "End-to-End: DAG validation plus tripartite audit run confirming the node stays NON_PERFECTED while open.",
        "missing_mutation": "Mutation: Reclassify OWE-50 as DERIVED without Lean theorems; verify DAG validation fails closed."
    }
}
_FTC_ADV2 = {
    "DER-174": {
        "id": "DER-174",
        "code": "FTC-FINITE-CYCLIC-PONTRYAGIN-DUALITY",
        "layer": "3_FINITE_OBSTRUCTION_AND_GAUGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Finite Cyclic Duality: Additive Characters of Z/N and of Z/N1 x Z/N2 Correspond to Index Pairings, and Characters Separate Points",
        "current_coverage": {
            "lean_theorems_count": 27,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_ftc_lean_mutations.py"
            ],
            "standalone_python_mechanization": False,
            "meta_validation_only": True,
            "incoming_edge_count": 1,
            "outgoing_edge_count": 1
        },
        "missing_unit_tests": [
            "Unit tests at the smallest period, level or mesh.",
            "Boundary unit tests at zero frequency and at the period.",
            "Property unit tests on random inputs within the stated bound."
        ],
        "missing_integration_tests": [
            "Upstream integration tests from the nodes with edges into DER-174.",
            "Receipt integration tests on docs/ftc_finite_cyclic_duality_verification.json.",
            "Admission integration tests for S0_lean_core_host."
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-check of the Lean fixtures against the source module outputs.",
            "Full mutation suite execution via tests/test_ftc_lean_mutations.py."
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on every theorem.",
            "Lean theorem removal tests on FiniteToContinuum.FiniteCyclicDuality.",
            "Enumeration mutation tests of the check scripts."
        ]
    },
    "DER-175": {
        "id": "DER-175",
        "code": "FTC-EXACT-CHARACTER-ORTHOGONALITY",
        "layer": "3_FINITE_OBSTRUCTION_AND_GAUGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Exact Character Orthogonality over Scalars without Zero Divisors, with a Group-Ring Negative Control",
        "current_coverage": {
            "lean_theorems_count": 17,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_ftc_lean_mutations.py"
            ],
            "standalone_python_mechanization": False,
            "meta_validation_only": True,
            "incoming_edge_count": 1,
            "outgoing_edge_count": 3
        },
        "missing_unit_tests": [
            "Unit tests at the smallest period, level or mesh.",
            "Boundary unit tests at zero frequency and at the period.",
            "Property unit tests on random inputs within the stated bound."
        ],
        "missing_integration_tests": [
            "Upstream integration tests from the nodes with edges into DER-175.",
            "Receipt integration tests on docs/ftc_character_orthogonality_verification.json.",
            "Admission integration tests for S0_lean_core_host."
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-check of the Lean fixtures against the source module outputs.",
            "Full mutation suite execution via tests/test_ftc_lean_mutations.py."
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on every theorem.",
            "Lean theorem removal tests on FiniteToContinuum.CharacterOrthogonality.",
            "Enumeration mutation tests of the check scripts."
        ]
    },
    "DER-176": {
        "id": "DER-176",
        "code": "FTC-DYADIC-CHARACTER-SUM-STABILIZATION",
        "layer": "6_WDP_CANONICAL_REPLAY_AND_BRIDGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Normalized Character Sums Equal [k = 0] at Every Level Above the Frequency, Given Primitive Roots of Unity",
        "current_coverage": {
            "lean_theorems_count": 27,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_ftc_lean_mutations.py"
            ],
            "standalone_python_mechanization": False,
            "meta_validation_only": True,
            "incoming_edge_count": 2,
            "outgoing_edge_count": 2
        },
        "missing_unit_tests": [
            "Unit tests at the smallest period, level or mesh.",
            "Boundary unit tests at zero frequency and at the period.",
            "Property unit tests on random inputs within the stated bound."
        ],
        "missing_integration_tests": [
            "Upstream integration tests from the nodes with edges into DER-176.",
            "Receipt integration tests on docs/ftc_dyadic_character_stabilization_verification.json.",
            "Admission integration tests for S0_lean_core_host."
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-check of the Lean fixtures against the source module outputs.",
            "Full mutation suite execution via tests/test_ftc_lean_mutations.py."
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on every theorem.",
            "Lean theorem removal tests on FiniteToContinuum.DyadicCharacterStabilization.",
            "Enumeration mutation tests of the check scripts."
        ]
    },
    "DER-177": {
        "id": "DER-177",
        "code": "FTC-DYADIC-DUAL-THREADS-AND-INTEGER-NONSELECTION",
        "layer": "6_WDP_CANONICAL_REPLAY_AND_BRIDGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Compatible Character Threads of the Dyadic Tower Include the Inverse-of-Three Thread, Which Is the Thread of No Integer",
        "current_coverage": {
            "lean_theorems_count": 12,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_ftc_lean_mutations.py"
            ],
            "standalone_python_mechanization": False,
            "meta_validation_only": True,
            "incoming_edge_count": 2,
            "outgoing_edge_count": 1
        },
        "missing_unit_tests": [
            "Unit tests at the smallest period, level or mesh.",
            "Boundary unit tests at zero frequency and at the period.",
            "Property unit tests on random inputs within the stated bound."
        ],
        "missing_integration_tests": [
            "Upstream integration tests from the nodes with edges into DER-177.",
            "Receipt integration tests on docs/ftc_dyadic_dual_threads_verification.json.",
            "Admission integration tests for S0_lean_core_host."
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-check of the Lean fixtures against the source module outputs.",
            "Full mutation suite execution via tests/test_ftc_lean_mutations.py."
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on every theorem.",
            "Lean theorem removal tests on FiniteToContinuum.DyadicDualThreads.",
            "Enumeration mutation tests of the check scripts."
        ]
    },
    "DER-178": {
        "id": "DER-178",
        "code": "FTC-COCHAIN-SYMMETRY-PRESERVES-COCYCLES",
        "layer": "3_FINITE_OBSTRUCTION_AND_GAUGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Maps Commuting with Both Coboundaries Fix the Top Zero and Preserve Cocycles and Coboundaries",
        "current_coverage": {
            "lean_theorems_count": 7,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_ftc_lean_mutations.py"
            ],
            "standalone_python_mechanization": False,
            "meta_validation_only": True,
            "incoming_edge_count": 1,
            "outgoing_edge_count": 0
        },
        "missing_unit_tests": [
            "Unit tests at the smallest period, level or mesh.",
            "Boundary unit tests at zero frequency and at the period.",
            "Property unit tests on random inputs within the stated bound."
        ],
        "missing_integration_tests": [
            "Upstream integration tests from the nodes with edges into DER-178.",
            "Receipt integration tests on docs/ftc_cochain_symmetry_verification.json.",
            "Admission integration tests for S0_lean_core_host."
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-check of the Lean fixtures against the source module outputs.",
            "Full mutation suite execution via tests/test_ftc_lean_mutations.py."
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on every theorem.",
            "Lean theorem removal tests on FiniteToContinuum.CochainSymmetry.",
            "Enumeration mutation tests of the check scripts."
        ]
    },
    "DER-179": {
        "id": "DER-179",
        "code": "FTC-CERTIFIED-RATIONAL-INTERVAL-ENCLOSURES",
        "layer": "6_WDP_CANONICAL_REPLAY_AND_BRIDGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Certified Rational Interval Enclosures of pi, exp, ln and sqrt, with Two Legacy Logarithm Defects Fixed",
        "current_coverage": {
            "lean_theorems_count": 6,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "scripts/check_ftc_interval_calculus.py",
                "tests/test_check_ftc_python_slices.py",
                "tests/test_ftc_lean_mutations.py"
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 1,
            "outgoing_edge_count": 2
        },
        "missing_unit_tests": [
            "Unit tests at the smallest period, level or mesh.",
            "Boundary unit tests at zero frequency and at the period.",
            "Property unit tests on random inputs within the stated bound."
        ],
        "missing_integration_tests": [
            "Upstream integration tests from the nodes with edges into DER-179.",
            "Receipt integration tests on docs/ftc_enclosure_algebra_verification.json.",
            "Admission integration tests for S0_lean_core_host."
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-check of the Lean fixtures against the source module outputs.",
            "Full mutation suite execution via tests/test_ftc_lean_mutations.py."
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on every theorem.",
            "Lean theorem removal tests on FiniteToContinuum.EnclosureAlgebra.",
            "Enumeration mutation tests of the check scripts."
        ]
    },
    "DER-180": {
        "id": "DER-180",
        "code": "FTC-DISCRETIZATION-DEFECT-CARRIERS",
        "layer": "6_WDP_CANONICAL_REPLAY_AND_BRIDGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Discretization Defect Carriers Enclose the Exact Value Whenever the Declared Constant Is a True Bound; the Trapezoid Error on x^2 Is Exactly h^2/6",
        "current_coverage": {
            "lean_theorems_count": 5,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "scripts/check_ftc_discretization_defect.py",
                "tests/test_check_ftc_python_slices.py",
                "tests/test_ftc_lean_mutations.py"
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 2,
            "outgoing_edge_count": 1
        },
        "missing_unit_tests": [
            "Unit tests at the smallest period, level or mesh.",
            "Boundary unit tests at zero frequency and at the period.",
            "Property unit tests on random inputs within the stated bound."
        ],
        "missing_integration_tests": [
            "Upstream integration tests from the nodes with edges into DER-180.",
            "Receipt integration tests on docs/ftc_enclosure_algebra_verification.json.",
            "Admission integration tests for S0_lean_core_host."
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-check of the Lean fixtures against the source module outputs.",
            "Full mutation suite execution via tests/test_ftc_lean_mutations.py."
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on every theorem.",
            "Lean theorem removal tests on FiniteToContinuum.EnclosureAlgebra.",
            "Enumeration mutation tests of the check scripts."
        ]
    },
    "DER-181": {
        "id": "DER-181",
        "code": "FTC-NEVILLE-EXTRAPOLATION-EXACTNESS",
        "layer": "6_WDP_CANONICAL_REPLAY_AND_BRIDGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Neville Extrapolation in L^-p Is Exact on Polynomial Data and Encloses the Corner Extrapolants of Interval Data; Its Output Is an Uncertified Proxy",
        "current_coverage": {
            "lean_theorems_count": 2,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "scripts/check_ftc_neville_extrapolation.py",
                "tests/test_check_ftc_python_slices.py",
                "tests/test_ftc_lean_mutations.py"
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 2,
            "outgoing_edge_count": 1
        },
        "missing_unit_tests": [
            "Unit tests at the smallest period, level or mesh.",
            "Boundary unit tests at zero frequency and at the period.",
            "Property unit tests on random inputs within the stated bound."
        ],
        "missing_integration_tests": [
            "Upstream integration tests from the nodes with edges into DER-181.",
            "Receipt integration tests on docs/ftc_enclosure_algebra_verification.json.",
            "Admission integration tests for S0_lean_core_host."
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-check of the Lean fixtures against the source module outputs.",
            "Full mutation suite execution via tests/test_ftc_lean_mutations.py."
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on every theorem.",
            "Lean theorem removal tests on FiniteToContinuum.EnclosureAlgebra.",
            "Enumeration mutation tests of the check scripts."
        ]
    },
    "OWE-47": {
        "id": "OWE-47",
        "code": "FTC-INTEGER-SELECTION-ON-DYADIC-DUAL",
        "layer": "6_OWED_BRIDGES",
        "bucket": "OWED",
        "status_detail": "OPEN_PROOF_OBLIGATION",
        "title": "Integer Threads on the Dyadic Dual: Selecting the Subgroup Z of Z_2 and Giving It the Discrete Topology Are Two Admissions; the Topological Route (Circle Topology, Completion U(1)) Is a Third Construction",
        "current_coverage": {
            "lean_theorems_count": 0,
            "python_checks": [],
            "standalone_python_mechanization": False,
            "meta_validation_only": False,
            "incoming_edge_count": 1,
            "outgoing_edge_count": 2
        },
        "missing_unit_tests": [
            "Unit tests of the owed statement at its smallest instance.",
            "Boundary unit tests on the carried neighbours the statement cites.",
            "Counterexample unit tests searching small instances for a countermodel."
        ],
        "missing_integration_tests": [
            "Integration tests that OWE-47 is registered in admissions_catalog under dyadic_integer_thread_selection_admission and integer_thread_discrete_topology_admission.",
            "Upstream integration tests from DER-177.",
            "Tripartite audit integration tests that the node is classified NON_PERFECTED."
        ],
        "missing_end_to_end_tests": [
            "End-to-end ledger audit tracing the item from its source file to the node.",
            "DAG validation end-to-end tests with the node present.",
            "Ledger consistency end-to-end tests between the node and FTC_OWED.md."
        ],
        "missing_mutation_tests": [
            "Admission catalog mutation tests deleting dyadic_integer_thread_selection_admission and integer_thread_discrete_topology_admission.",
            "Edge kind mutation tests changing an incoming motivates_bridge edge to derives.",
            "Status mutation tests marking OWE-47 DERIVED without Lean formalization."
        ]
    },
    "OWE-48": {
        "id": "OWE-48",
        "code": "FTC-CIRCLE-DUAL-AND-HAAR-INTEGRAL",
        "layer": "6_OWED_BRIDGES",
        "bucket": "OWED",
        "status_detail": "OPEN_PROOF_OBLIGATION",
        "title": "Circle Dual U(1) and the Haar Integral of Characters, Integral of e_k Equal to [k = 0]",
        "current_coverage": {
            "lean_theorems_count": 0,
            "python_checks": [],
            "standalone_python_mechanization": False,
            "meta_validation_only": False,
            "incoming_edge_count": 4,
            "outgoing_edge_count": 0
        },
        "missing_unit_tests": [
            "Unit tests of the owed statement at its smallest instance.",
            "Boundary unit tests on the carried neighbours the statement cites.",
            "Counterexample unit tests searching small instances for a countermodel."
        ],
        "missing_integration_tests": [
            "Integration tests that OWE-48 is registered in admissions_catalog under circle_haar_integral_admission.",
            "Upstream integration tests from DER-175, DER-176, OWE-47, OWE-49.",
            "Tripartite audit integration tests that the node is classified NON_PERFECTED."
        ],
        "missing_end_to_end_tests": [
            "End-to-end ledger audit tracing the item from its source file to the node.",
            "DAG validation end-to-end tests with the node present.",
            "Ledger consistency end-to-end tests between the node and FTC_OWED.md."
        ],
        "missing_mutation_tests": [
            "Admission catalog mutation tests deleting circle_haar_integral_admission.",
            "Edge kind mutation tests changing an incoming motivates_bridge edge to derives.",
            "Status mutation tests marking OWE-48 DERIVED without Lean formalization."
        ]
    },
    "OWE-49": {
        "id": "OWE-49",
        "code": "FTC-PRIMITIVE-DYADIC-ROOT-TOWER",
        "layer": "6_OWED_BRIDGES",
        "bucket": "OWED",
        "status_detail": "OPEN_PROOF_OBLIGATION",
        "title": "A Scalar Ring with a Primitive 2^n-th Root of Unity for Every n",
        "current_coverage": {
            "lean_theorems_count": 0,
            "python_checks": [],
            "standalone_python_mechanization": False,
            "meta_validation_only": False,
            "incoming_edge_count": 1,
            "outgoing_edge_count": 1
        },
        "missing_unit_tests": [
            "Unit tests of the owed statement at its smallest instance.",
            "Boundary unit tests on the carried neighbours the statement cites.",
            "Counterexample unit tests searching small instances for a countermodel."
        ],
        "missing_integration_tests": [
            "Integration tests that OWE-49 is registered in admissions_catalog under primitive_dyadic_root_tower_admission.",
            "Upstream integration tests from DER-176.",
            "Tripartite audit integration tests that the node is classified NON_PERFECTED."
        ],
        "missing_end_to_end_tests": [
            "End-to-end ledger audit tracing the item from its source file to the node.",
            "DAG validation end-to-end tests with the node present.",
            "Ledger consistency end-to-end tests between the node and FTC_OWED.md."
        ],
        "missing_mutation_tests": [
            "Admission catalog mutation tests deleting primitive_dyadic_root_tower_admission.",
            "Edge kind mutation tests changing an incoming motivates_bridge edge to derives.",
            "Status mutation tests marking OWE-49 DERIVED without Lean formalization."
        ]
    },
    "OWE-50": {
        "id": "OWE-50",
        "code": "FTC-DECLARED-REGULARITY-CONSTANTS",
        "layer": "6_OWED_BRIDGES",
        "bucket": "OWED",
        "status_detail": "OPEN_PROOF_OBLIGATION",
        "title": "Declared Regularity Constants: a Bound on the Defect or Remainder of an Observable",
        "current_coverage": {
            "lean_theorems_count": 0,
            "python_checks": [],
            "standalone_python_mechanization": False,
            "meta_validation_only": False,
            "incoming_edge_count": 2,
            "outgoing_edge_count": 0
        },
        "missing_unit_tests": [
            "Unit tests of the owed statement at its smallest instance.",
            "Boundary unit tests on the carried neighbours the statement cites.",
            "Counterexample unit tests searching small instances for a countermodel."
        ],
        "missing_integration_tests": [
            "Integration tests that OWE-50 is registered in admissions_catalog under declared_regularity_constant_admission.",
            "Upstream integration tests from DER-180, DER-181.",
            "Tripartite audit integration tests that the node is classified NON_PERFECTED."
        ],
        "missing_end_to_end_tests": [
            "End-to-end ledger audit tracing the item from its source file to the node.",
            "DAG validation end-to-end tests with the node present.",
            "Ledger consistency end-to-end tests between the node and FTC_OWED.md."
        ],
        "missing_mutation_tests": [
            "Admission catalog mutation tests deleting declared_regularity_constant_admission.",
            "Edge kind mutation tests changing an incoming motivates_bridge edge to derives.",
            "Status mutation tests marking OWE-50 DERIVED without Lean formalization."
        ]
    }
}
ADV1_WDP_CRITIQUES.update(_FTC_ADV1)
ADV2_WDP_NODES.update(_FTC_ADV2)
# --- finite-to-continuum integration (register_ftc_nodes.py) end ---

# Computation wave (atlas/computation_complexity_pvnp), appended by research/integration/computation_2026-11-11/register_computation_nodes.py.
_COMPUTATION_WAVE_ADV1 = {
    "DER-182": {
        "soundness": "Verified across 5 Lean theorems in Computation.Rewriting under propext and Quot.sound, no Classical.choice (axiom tally {\"{}\": 3, \"{propext}\": 2}). Main statements: Reach.single, Reach.trans, Reach.head, Step.context, Reach.context. Independent adversarial review; its findings were fixed in the slice or recorded in the wave report.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: new derivation, no legacy Lean.",
        "boundaries_assumptions": "Admissions: S0_lean_core_host. Named modelling inputs: see module docstring.",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of Computation.Rewriting; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting OWE-01 to DER-182.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/computation_rewriting_verification.json.",
        "missing_mutation": "Mutation: Extend the statement mutants in tests/test_rewriting_mutations.py with mutants that drop each remaining hypothesis in turn."
    },
    "DER-183": {
        "soundness": "Verified across 24 Lean theorems in Computation.BooleFromDifference under propext and Quot.sound, no Classical.choice (axiom tally {\"{propext}\": 10, \"{}\": 8, \"{Quot.sound, propext}\": 6}). Main statements: toBool_counterpart, boole_laws, and_not_xor_expressible, not_monotone_expressible, shannon_expansion, nand_complete, budget_closed, revEmbed_involutive. Independent adversarial review; its findings were fixed in the slice or recorded in the wave report.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: new derivation, no legacy Lean.",
        "boundaries_assumptions": "Admissions: S0_lean_core_host. Named modelling inputs: see module docstring.",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of Computation.BooleFromDifference; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting DER-01 to DER-183.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/computation_boole_from_difference_verification.json.",
        "missing_mutation": "Mutation: Extend the statement mutants in tests/test_boole_from_difference_mutations.py with mutants that drop each remaining hypothesis in turn."
    },
    "DER-184": {
        "soundness": "Verified across 19 Lean theorems in Computation.BinaryCoding under propext and Quot.sound, no Classical.choice (axiom tally {\"{propext}\": 4, \"{Quot.sound, propext}\": 14, \"{}\": 1}). Main statements: code_exists_iff, exact_width_pow, encWord_injective, decWord_encWord, width_zero_collapses. Independent adversarial review; its findings were fixed in the slice or recorded in the wave report.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: new derivation, no legacy Lean.",
        "boundaries_assumptions": "Admissions: S0_lean_core_host. Named modelling inputs: see module docstring.",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of Computation.BinaryCoding; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting DER-26 to DER-184.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/computation_binary_coding_verification.json.",
        "missing_mutation": "Mutation: Extend the statement mutants in tests/test_binary_coding_mutations.py with mutants that drop each remaining hypothesis in turn."
    },
    "DER-185": {
        "soundness": "Verified across 44 Lean theorems in Computation.CircuitCounting under propext and Quot.sound, no Classical.choice (axiom tally {\"{propext}\": 11, \"{Quot.sound, propext}\": 28, \"{}\": 5}). Main statements: shannon_counting, shannon_counting_bound, shannon_counting_fn, pad_to_exact, mem_circuits, length_circuits, circuitCount_le, nodup_bitLists. Independent adversarial review; its findings were fixed in the slice or recorded in the wave report.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: No legacy Lean exists for this slice. Relative to the plan row: the circuit carries a declared output wire (so padding to exactly s gates preserves the table), hence the count is (prod (n+i)^2)(n+s) and the bound is (n+s)^(2s+1), not (n+s)^(2s); the pigeonhole is a local lemma because core List.Nodup.length_le_of_subset depends on Classical.choice; the asymptotic 2^n/n form and Lupanov's upper bound are imported, not stated.",
        "boundaries_assumptions": "Admissions: S0_lean_core_host. Named modelling inputs: nand_straight_line_model; truth_table_order.",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of Computation.CircuitCounting; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting OWE-01 to DER-185.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/computation_circuit_counting_verification.json.",
        "missing_mutation": "Mutation: Extend the statement mutants in tests/test_circuit_counting_mutations.py with mutants that drop each remaining hypothesis in turn."
    },
    "DER-186": {
        "soundness": "Verified across 91 Lean theorems in Computation.WordRewriting under propext and Quot.sound, no Classical.choice (axiom tally {\"{Quot.sound, propext}\": 45, \"{propext}\": 31, \"{}\": 15}). Main statements: unarySep_iff, pairwiseSeparated_iff, canonicalRegime_pairwise, canonicalRegime_forms_length, canonicalRegime_four_pairwise_decide, canonicalRegime_replay, canonicalHistory_length, collapsed_of_no_forms. Independent adversarial review; its findings were fixed in the slice or recorded in the wave report.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: Finset/Fintype/Relation.ReflTransGen replaced by lists and explicit inductive closures; reachN stabilisation replaced by the layer search with fuel the number of bounded words and a loop-removal plus constructive pigeonhole argument (core List.Nodup.length_le_of_subset uses Classical.choice); succB gives no successors to over-long words (legacy sB does not test the source length), so the search list is exactly ReachB (unchanged from the legacy) and decideReachB_iff needs no a.length <= L hypothesis; Closed/closedB carry the start guard a.length <= L, so verdict_unreachable_sound, closed_reach, closed_bounds_reach, not_closed_of_unbounded and verdict_ne_unreachable_of_unbounded hold with no start-bound hypothesis; the verdict differs from the legacy only for |a| > L, where it is reachable only for b = a and boundExceeded otherwise: on [t,t] -> [f] at L = 1 the new verdict for [f] is boundExceeded, the legacy one reachable (long_start_shrink_verdict), and the price is that a stuck long start never gets unreachable; verdict_boundExceeded_witness gains the disjunct L < a.length; canonicalRegime_replay added (the legacy states separation of the raw canonical regime only); card_wordsLE r",
        "boundaries_assumptions": "Admissions: S0_lean_core_host. Named modelling inputs: S0_lean_core_host; EventSemantics (legacy custody copy of stepE); DeclaredRules (finite rule list over a mark type with DecidableEq); EnumeratedAlphabet (letters list; completeness and Nodup as explicit hypotheses where used); DeclaredBound (word-length bound L); SuppliedBirths (b n is an input of the recurrence).",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of Computation.WordRewriting; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting DER-182 to DER-186.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/computation_word_rewriting_verification.json.",
        "missing_mutation": "Mutation: Extend the statement mutants in tests/test_word_rewriting_mutations.py with mutants that drop each remaining hypothesis in turn."
    },
    "DER-187": {
        "soundness": "Verified across 62 Lean theorems in Computation.TuringRewriting under propext and Quot.sound, no Classical.choice (axiom tally {\"{}\": 11, \"{propext}\": 26, \"{Quot.sound, propext}\": 25}). Main statements: rep_exists, rep_unique, cfgWord_injective, step_congr, halts_congr, word_step_fwd, word_step_bwd, step_fwd. Independent adversarial review; its findings were fixed in the slice or recorded in the wave report.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: Mathlib Turing.TM0/Tape/ListBlank replaced by an own core TM0 on cell lists with the relation CfgEq (trailing blanks) in place of the ListBlank quotient; rep_unique concludes CfgEq instead of equality of Mathlib configurations, with cfgWord_injective for unpadded words and step_congr/halts_congr added to show the step respects the convention; card_sym (Fintype.card) restated as allMarks_length + mem_allMarks + allMarks_nodup over explicit lists; ruleList takes explicit enumerations and its completeness carries coverage hypotheses; runner_not_closed / runner_unboundedSupply (GenesisComputation Closed, UnboundedSupply) restated as the local ReachBounded; added word_step_deterministic, irreducible_iff_halted, runner_never_halts, writeOne_irreducible blankEq_pad/blankEq_least/Equivalence packaging, and five countermodels.",
        "boundaries_assumptions": "Admissions: S0_lean_core_host. Named modelling inputs: S0_lean_core_host; declared TM0 machine model with list tapes and blank default; blank convention CfgEq (equality up to trailing blanks); word encoding with two end markers; explicit enumerations gs, qs in place of Fintype.",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of Computation.TuringRewriting; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting DER-182 to DER-187.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/computation_turing_rewriting_verification.json.",
        "missing_mutation": "Mutation: Extend the statement mutants in tests/test_turing_rewriting_mutations.py with mutants that drop each remaining hypothesis in turn."
    },
    "DER-188": {
        "soundness": "Verified across 35 Lean theorems in Computation.DiagonalHalting under propext and Quot.sound, no Classical.choice (axiom tally {\"{Quot.sound, propext}\": 1, \"{}\": 29, \"{propext}\": 5}). Main statements: pair_halting_no_allowed_decider, self_halting_no_allowed_decider, unit_full_countermodel, row_system_self_countermodel, row_system_pair_countermodel, bool_system_decided_outside_class, no_decider_transport, transport_needs_closure_fixture. Independent adversarial review; its findings were fixed in the slice or recorded in the wave report.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: Legacy: Lean 4.35 + Mathlib, class fixed to Computable, system fixed to Nat.Partrec.Code, halting taken at a fixed input n with the code varying (fun c => (eval c n).Dom), diagonal discharged by Mathlib's ComputablePred.halting_problem (uses Classical.choice), TM0 simulation via Mathlib compilers, start words chosen by Classical.choose. Here: core Lean 4.33, abstract program system and allowed classes; the self form is self-application on quote e and the two-argument form ranges over quoted codes; the diagonal content is the explicit premise Realises plus negation or flipped-diagonal closure (each shown needed by a countermodel); the pointwise diagonal is a lemma, disclosed as classically equivalent to the conclusion; the simulation iff is a hypothesis (C05 supplies it for TM0); the legacy computable_closed_under_computable_reduction (closure discharged from computability of the map) is not carried and became the hypothesis hclos; the fixed interpreter is owed as fixed_interpreter_in_rewriting_model. The rewriting bridge is the transport theorem applied to NFReach and uses nothing specific about Reach or Irreducible beyond the simulation iff. Not carried: used_marks_finite, used_st",
        "boundaries_assumptions": "Admissions: S0_lean_core_host, fixed_interpreter_in_rewriting_model. Named modelling inputs: S0_lean_core_host; Realises with closure under negation (self form) or under the flipped diagonal (two-argument form): hypotheses of the headlines; closure of the allowed word-decider class under precomposition with the start-word map (hypothesis hclos and part of the owed admission; legacy OPEN startWord_computable); fixed_interpreter_in_rewriting_model (OWED, plan item O05): Realises, negation closure, simulation iff, start-map closure; contains no undecidability statement.",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of Computation.DiagonalHalting; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting DER-182, DER-108 to DER-188.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/computation_diagonal_halting_verification.json.",
        "missing_mutation": "Mutation: Extend the statement mutants in tests/test_diagonal_halting_mutations.py with mutants that drop each remaining hypothesis in turn."
    },
    "DER-189": {
        "soundness": "Verified across 52 Lean theorems in Computation.AuthorizationBoundary under propext and Quot.sound, no Classical.choice (axiom tally {\"{}\": 48, \"{Quot.sound, propext}\": 4}). Main statements: OmegaCodex.Computation.AuthorizationBoundary.total_authorization_requires_adequacy, OmegaCodex.Computation.AuthorizationBoundary.split_fiber_blocks_total_authorization, OmegaCodex.Computation.AuthorizationBoundary.identity_report_decides, OmegaCodex.Computation.AuthorizationBoundary.self_receipt_blocks_authorization, OmegaCodex.Computation.AuthorizationBoundary.complete_receipt_decides_toy_contract, OmegaCodex.Computation.AuthorizationBoundary.Terminal.acceptance_bit_true_iff, OmegaCodex.Computation.AuthorizationBoundary.Terminal.acceptance_bit_decides_iff, OmegaCodex.Computation.AuthorizationBoundary.Terminal.acceptance_bit_decides_of_sound_complete. Independent adversarial review; its findings were fixed in the slice or recorded in the wave report.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: Decides and NoTotalDecider restated (legacy GlobalLift.lean, slice C06); PDBridge.lean imports the TFQM module Core (lean4/Core.lean, present at fdf9bbd6, core Lean only, deleted only in the local working tree; it supplies ProjectionFiber.Core.PrimitiveDifference, ResidualQuotient, classOf and classOf_eq_iff, while ProjectionFiber.J011 with pdSetoid, pdProj and collapsePD is defined in PDBridge.lean itself); the bridge is carried over OmegaCodex.ZeroEquivalence.Kernel, which has the same five fields, with pdProj = classOf and the duplicate FactorsThrough merged; copying the fields, ZeroRel agrees by Iff.rfl, the residual quotients by rfl, and the carried and legacy main theorems imply each other (checked against the legacy files compiled under Lean 4.33); new: acceptance_bit_decides_iff and its converse, identity_report_decides (by definition), can_authorize_site_independent (by definition, Iff.rfl), separatedComplete and coLocatedCollapsed with site_relation_irrelevant_all_corners (site part by definition), the five closed_two_sided_needs_*, four sound_complete_needs_* and two acceptance_complete_needs_* countermodels, extensions_differ (fixture evaluation), pd_quotient_decision_e",
        "boundaries_assumptions": "Admissions: S0_lean_core_host. Named modelling inputs: Lean core host; Bool verdict carrier; decision class allowed and premise NoTotalDecider allowed valid supplied as inputs (no Rice or halting theorem here; transport is C06); declared validity predicates, reports, site labels, policies and extensions of the fixtures; OmegaCodex.ZeroEquivalence.Kernel as the carrier of the primitive difference quotient (DER-05).",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of Computation.AuthorizationBoundary; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting DER-05 to DER-189.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/computation_authorization_boundary_verification.json.",
        "missing_mutation": "Mutation: Extend the statement mutants in tests/test_authorization_boundary_mutations.py with mutants that drop each remaining hypothesis in turn."
    },
    "DER-190": {
        "soundness": "Verified across 51 Lean theorems in Computation.AuthorizationMachines under propext and Quot.sound, no Classical.choice (axiom tally {\"{}\": 35, \"{propext}\": 16}). Main statements: OmegaCodex.Computation.AuthorizationMachines.DirectTM.step_halted_iff_declared_halt, OmegaCodex.Computation.AuthorizationMachines.DirectTM.execute_halted_of_declared_halt, OmegaCodex.Computation.AuthorizationMachines.DirectTM.syntactic_halt_does_not_select_direct_machine_policy, OmegaCodex.Computation.AuthorizationMachines.TokenCode.decodeRules_encodeRules, OmegaCodex.Computation.AuthorizationMachines.TokenCode.decodeMachine_encodeMachine, OmegaCodex.Computation.AuthorizationMachines.TokenCode.encodeMachine_injective, OmegaCodex.Computation.AuthorizationMachines.TokenCode.encodeMachine_length, OmegaCodex.Computation.AuthorizationMachines.TokenCode.empty_machine_code_is_rejected. Independent adversarial review; its findings were fixed in the slice or recorded in the wave report.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: simp replaced by case analysis, rfl or noConfusion, except four simp only calls (execute_halted_of_declared_halt twice, decodeRules_encodeRules, decodeMachine_encodeMachine; axioms checked: propext only); full_configuration_report_admits_marked_cell_decider restated to read through fullConfigurationReport (legacy: exists decide with decide c = accepts c, which does not mention the report; the restated form still holds by definition, closed by rfl); blank_symbol_is_not_option_absence carried unchanged and marked as Option constructor disjointness with no model content; new: encodeMachine_injective, encodeRules_length, encodeMachine_length, read_report_decides_content_on_halt, verify_ignores_selfPass, issued_receipt_replays_own_submission; namespaces DirectTM, TokenCode, TapeControl, TapeTransition, Replay replace the legacy long namespaces; id replaced by an explicit lambda.",
        "boundaries_assumptions": "Admissions: S0_lean_core_host. Named modelling inputs: Lean core host; Nat tokens, Int head positions, total tapes Int -> TapeSymbol; left-biased rule lookup and fuel-bounded evaluator; declared rule lists, contracts, adapters, policies, trust roots and submissions of the fixtures; structural equality in replay (no digest, custody or cryptographic claim).",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of Computation.AuthorizationMachines; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting OWE-01 to DER-190.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/computation_authorization_machines_verification.json.",
        "missing_mutation": "Mutation: Extend the statement mutants in tests/test_authorization_machines_mutations.py with mutants that drop each remaining hypothesis in turn."
    },
    "DER-191": {
        "soundness": "Verified across 81 Lean theorems in Computation.PolyTimeClasses under propext and Quot.sound, no Classical.choice (axiom tally {\"{}\": 13, \"{propext}\": 18, \"{Quot.sound, propext}\": 48, \"{Quot.sound}\": 2}). Main statements: polyBounded_add, polyBounded_mul, polyBounded_comp, comp_bound_of_mono, comp_bound_needs_mono, two_pow_not_polyBounded, generators_decide_the_class, polyBounded_iff_dominated. Independent adversarial review; its findings were fixed in the slice or recorded in the wave report.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: 19L57G1 Budgets.lean is carried in full (every result there is core-portable; its import NaturalSections is not used): PolyBounded is restated with the constants in the order c, k; polyBounded_add, polyBounded_const, polyBounded_id and the pointwise composition lemma with its non-monotone countermodel are new; the legacy word 'forced' for the operations is not used (the legacy itself withdrew it). Atlas section 2 and Prop 6.1 are prose and are restated over a declared cost model with named laws; the Turing machine instance is owed (tm_cost_model_laws). The NP witness bound is the explicit polynomial c (|x|+1)^k, not an arbitrary polynomially bounded function, because NP transport needs the verifier to check the witness length and an arbitrary Nat -> Nat bound need not be computable. Prop 6.1 assumes both round trips and size bounds; only g after f the identity is used and the size bounds follow from size_law. Atlas section 2's verifier/branching equivalence is carried only as choice replay for an abstract finite-branching step system (choice_replay_iff_branching_reach): no polynomial replay time, no bit size, no link to NP or CostModel. Atlas section 3 and Prop 2.1: the certificate",
        "boundaries_assumptions": "Admissions: S0_lean_core_host, tm_cost_model_laws. Named modelling inputs: S0_lean_core_host; declared cost model laws (CostModel: comp_out, comp_cost, size_law; PairLen: pair_len; Projection: proj_out, proj_poly; PairTransport: pmap_out, pmap_poly, guard_out, guard_poly); OWED tm_cost_model_laws (PLAN O04): the TM0 step count satisfies these laws with polynomial overhead; run is total, so the instance must use clocked or halting programs.",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of Computation.PolyTimeClasses; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting DER-182 to DER-191.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/computation_poly_time_classes_verification.json.",
        "missing_mutation": "Mutation: Extend the statement mutants in tests/test_poly_time_classes_mutations.py with mutants that drop each remaining hypothesis in turn."
    },
    "DER-192": {
        "soundness": "Verified across 78 Lean theorems in Computation.TagColouring under propext and Quot.sound, no Classical.choice (axiom tally {\"{}\": 10, \"{propext}\": 15, \"{Quot.sound, propext}\": 53}). Main statements: tag_iff_colourable, tagAsColour_proper, colourAsTag_tag, apex_forward, apex_reverse, apex_iff, apex_length, twoColB_iff. Independent adversarial review; its findings were fixed in the slice or recorded in the wave report.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: The atlas states the tag criterion and Prop 4.3 as Prose; here both are theorems for every edge list with explicit maps. The atlas one-bit procedure is breadth-first two-colouring with an O(n+m) time claim; here an exhaustive procedure (twoColB) and a one-pass gauge check on paths built by an edge-by-edge class merge (forestRP, in place of breadth-first search) are stated correct both ways; no time bound is a theorem. The atlas apex remark adds q-3 mutually adjacent apex vertices; here one apex step is stated (iteration not carried). The checks sample random graphs on at most 6 or 7 vertices; here the identities hold for all edge lists and only the small fixtures are decided. Vertices at or above n carry no palette bound, a carrier choice recorded in the docstring with countermodels where WF is needed. Prop 4.2 (switching normal form and class count) is not carried here; balance is used only through DER-155.",
        "boundaries_assumptions": "Admissions: S0_lean_core_host. Named modelling inputs: S0_lean_core_host; chosen carrier (Nat vertices, Nat x Nat edges, Nat colours, List Bool tags, Bool switchings read by getD _ false; DER-155 Edge records with c = true for negative); RootPaths (DER-155) is a hypothesis only of oneBit_check_iff (arbitrary supplied paths, needed: check_needs_rootPaths); it is discharged for every edge list by forestRP_rootPaths; karp_np_completeness (owed item O03, imported, not carried: q-colouring for q >= 3 and MAX-CUT are NP-complete, Karp 1972; Garey, Johnson and Stockmeyer 1976).",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of Computation.TagColouring; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting DER-155 to DER-192.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/computation_tag_colouring_verification.json.",
        "missing_mutation": "Mutation: Extend the statement mutants in tests/test_tag_colouring_mutations.py with mutants that drop each remaining hypothesis in turn."
    },
    "DER-193": {
        "soundness": "Verified across 60 Lean theorems in Computation.SignedSumCount under propext and Quot.sound, no Classical.choice (axiom tally {\"{propext}\": 25, \"{Quot.sound, propext}\": 34, \"{}\": 1}). Main statements: cnf_width, cnf_width_four, cnf_vars, cnf_length, cnf_length_le, cnf_sat_iff, cnf_sat_iff_forced, extensions_count. Independent adversarial review; its findings were fixed in the slice or recorded in the wave report.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: The note's clause bound 8m + 1 is loose: the construction has at most 8m - 1 clauses (attained by x0x1x2) and the exact count sum_j (|mono_j|+1) + 4m - 1 is stated. Width is stated as max (degree + 1) 3 in general, degree being the syntactic degree (longest monomial list, repeated indices counted), with a degree-4 countermodel to the width-4 bound. The note's bijection is carried as: each model is determined by its x part, and the counts are equal; no explicit bijection is stated. The note's remark that a constant term only changes the sign is not carried. The note's 'no constant term' hypothesis is not needed (the empty monomial is forced true) and is not assumed. Index well-formedness is explicit, with countermodels. The checks test 80 random instances with n <= 4 and m <= 3; the Lean statements hold for every n and every polynomial. Imported hardness and the reported ETH material are not carried.",
        "boundaries_assumptions": "Admissions: S0_lean_core_host. Named modelling inputs: S0_lean_core_host; chosen encoding: Nat indices, Nat x Bool literals, List Bool assignments read by lookup with default false, the checks script's variable layout; explicit enumeration allVecs of Boolean vectors; signed sum carried in Int; imported (docstring only): Dickson / Ehrenfeucht-Karpinski 1990 degree-2 case; Dawson et al. 2005 and Montanaro 2017 #P-hardness of degree 3 and the Hadamard-CCZ reading.",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of Computation.SignedSumCount; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting OWE-01 to DER-193.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/computation_signed_sum_count_verification.json.",
        "missing_mutation": "Mutation: Extend the statement mutants in tests/test_signed_sum_count_mutations.py with mutants that drop each remaining hypothesis in turn."
    },
    "DER-194": {
        "soundness": "Verified across 68 Lean theorems in Computation.FaultToleranceRecurrences under propext and Quot.sound, no Classical.choice (axiom tally {\"{}\": 6, \"{Quot.sound, propext}\": 59, \"{propext}\": 3}). Main statements: bounded_iff, backlog_linear, backlog_scale, backlog_bounded_iff, no_bounded_backlog_if_unit_gain, supply_bounded_iff, no_supply_linear_growth, rounds_le_budget. Independent adversarial review; its findings were fixed in the slice or recorded in the wave report.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: Carrier: cleared denominators (Int for the queue, Nat numerator/denominator pairs for the recurrences) instead of Rat, because core Lean 4.33 Rat lemmas and grind depend on Classical.choice; statements are over Q only. Limits restated as explicit bounds (TendsToZero with 1/Q, Diverges with natural B). Hypotheses dropped as unneeded: 0 <= q0 in the queue dichotomy, all sign/size hypotheses in the concatenation iff and trichotomy (the rational reading needs E, F > 0, notably for super_diverges, whose E*F = 0 case is a pair-sequence artefact); backlog_linear needs 0 <= d not 0 < d; sub_bound and super_bound need r <= 1 and r >= 1. Supply and viability (supply_bounded_iff, model_viable_iff, conditional_viability) are in drift form H L D <= R (H - G) K, dropping the legacy q0 >= 0, g < 1, kappa > 0; this reads as r >= lambda/((1 - g) kappa) only under g < 1, kappa > 0. Added: E k > 0 for the overhead criterion and the double-exponential case (countermodels threshold_region_needs_pos_den, dexp_needs_pos_den), y k > 0 for error profiles. AmpBounded uses a natural U (an existence statement, equivalent over Q by rounding up); the bounded-overhead statements use a rational bound Dn/Dd and th",
        "boundaries_assumptions": "Admissions: S0_lean_core_host. Named modelling inputs: S0_lean_core_host; ClearedDenominators: Int/Nat numerator-denominator statements read as the stated rational (Q) statements; positive scaling of the queue carried by backlog_scale; the passage from a rational M to a natural U in AmpBounded (existence statement) argued in the module docstring, not formalised.",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of Computation.FaultToleranceRecurrences; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting OWE-01 to DER-194.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/computation_fault_tolerance_recurrences_verification.json.",
        "missing_mutation": "Mutation: Extend the statement mutants in tests/test_fault_tolerance_recurrences_mutations.py with mutants that drop each remaining hypothesis in turn."
    },
    "OWE-51": {
        "soundness": "Open item (0 Lean theorems, no Python check). The node states what is owed, imported or open and claims no result. Vulnerability: tm_cost_model_laws, standard_complexity_class_equivalence, p_versus_np_open_question stays a named admission until the discharge condition is met.",
        "prose_vs_code": "Prose names the source, the carried neighbours, the admission and the discharge. Code tracks the node as OWED with edges from OWE-62, OWE-54, DER-191.",
        "boundaries_assumptions": "Admissions: tm_cost_model_laws, standard_complexity_class_equivalence, p_versus_np_open_question. Discharge as stated in the node.",
        "missing_unit": "Unit: (1) a Lean statement of the owed item at its smallest instance; (2) a Python check of that instance where the item is finite.",
        "missing_integration": "Integration: Seam test from OWE-62, OWE-54, DER-191 to OWE-51 confirming that the carried statements named in the node exist in their receipts.",
        "missing_e2e": "End-to-End: DAG validation plus tripartite audit run confirming the node stays NON_PERFECTED while open.",
        "missing_mutation": "Mutation: Reclassify OWE-51 as DERIVED without Lean theorems; verify DAG validation fails closed."
    },
    "OWE-52": {
        "soundness": "Open item (0 Lean theorems, no Python check). The node states what is owed, imported or open and claims no result. Vulnerability: cook_levin_import stays a named admission until the discharge condition is met.",
        "prose_vs_code": "Prose names the source, the carried neighbours, the admission and the discharge. Code tracks the node as OWED with edges from DER-193, DER-191.",
        "boundaries_assumptions": "Admissions: cook_levin_import. Discharge as stated in the node.",
        "missing_unit": "Unit: (1) a Lean statement of the owed item at its smallest instance; (2) a Python check of that instance where the item is finite.",
        "missing_integration": "Integration: Seam test from DER-193, DER-191 to OWE-52 confirming that the carried statements named in the node exist in their receipts.",
        "missing_e2e": "End-to-End: DAG validation plus tripartite audit run confirming the node stays NON_PERFECTED while open.",
        "missing_mutation": "Mutation: Reclassify OWE-52 as DERIVED without Lean theorems; verify DAG validation fails closed."
    },
    "OWE-53": {
        "soundness": "Open item (0 Lean theorems, no Python check). The node states what is owed, imported or open and claims no result. Vulnerability: karp_np_completeness stays a named admission until the discharge condition is met.",
        "prose_vs_code": "Prose names the source, the carried neighbours, the admission and the discharge. Code tracks the node as OWED with edges from DER-192.",
        "boundaries_assumptions": "Admissions: karp_np_completeness. Discharge as stated in the node.",
        "missing_unit": "Unit: (1) a Lean statement of the owed item at its smallest instance; (2) a Python check of that instance where the item is finite.",
        "missing_integration": "Integration: Seam test from DER-192 to OWE-53 confirming that the carried statements named in the node exist in their receipts.",
        "missing_e2e": "End-to-End: DAG validation plus tripartite audit run confirming the node stays NON_PERFECTED while open.",
        "missing_mutation": "Mutation: Reclassify OWE-53 as DERIVED without Lean theorems; verify DAG validation fails closed."
    },
    "OWE-54": {
        "soundness": "Open item (0 Lean theorems, no Python check). The node states what is owed, imported or open and claims no result. Vulnerability: tm_cost_model_laws stays a named admission until the discharge condition is met.",
        "prose_vs_code": "Prose names the source, the carried neighbours, the admission and the discharge. Code tracks the node as OWED with edges from DER-187.",
        "boundaries_assumptions": "Admissions: tm_cost_model_laws. Discharge as stated in the node.",
        "missing_unit": "Unit: (1) a Lean statement of the owed item at its smallest instance; (2) a Python check of that instance where the item is finite.",
        "missing_integration": "Integration: Seam test from DER-187 to OWE-54 confirming that the carried statements named in the node exist in their receipts.",
        "missing_e2e": "End-to-End: DAG validation plus tripartite audit run confirming the node stays NON_PERFECTED while open.",
        "missing_mutation": "Mutation: Reclassify OWE-54 as DERIVED without Lean theorems; verify DAG validation fails closed."
    },
    "OWE-55": {
        "soundness": "Open item (0 Lean theorems, no Python check). The node states what is owed, imported or open and claims no result. Vulnerability: fixed_interpreter_in_rewriting_model stays a named admission until the discharge condition is met.",
        "prose_vs_code": "Prose names the source, the carried neighbours, the admission and the discharge. Code tracks the node as OWED with edges from DER-187.",
        "boundaries_assumptions": "Admissions: fixed_interpreter_in_rewriting_model. Discharge as stated in the node.",
        "missing_unit": "Unit: (1) a Lean statement of the owed item at its smallest instance; (2) a Python check of that instance where the item is finite.",
        "missing_integration": "Integration: Seam test from DER-187 to OWE-55 confirming that the carried statements named in the node exist in their receipts.",
        "missing_e2e": "End-to-End: DAG validation plus tripartite audit run confirming the node stays NON_PERFECTED while open.",
        "missing_mutation": "Mutation: Reclassify OWE-55 as DERIVED without Lean theorems; verify DAG validation fails closed."
    },
    "OWE-56": {
        "soundness": "Open item (0 Lean theorems, no Python check). The node states what is owed, imported or open and claims no result. Vulnerability: unbounded_fresh_mark_supply stays a named admission until the discharge condition is met.",
        "prose_vs_code": "Prose names the source, the carried neighbours, the admission and the discharge. Code tracks the node as OWED with edges from DER-186, DER-187.",
        "boundaries_assumptions": "Admissions: unbounded_fresh_mark_supply. Discharge as stated in the node.",
        "missing_unit": "Unit: (1) a Lean statement of the owed item at its smallest instance; (2) a Python check of that instance where the item is finite.",
        "missing_integration": "Integration: Seam test from DER-186, DER-187 to OWE-56 confirming that the carried statements named in the node exist in their receipts.",
        "missing_e2e": "End-to-End: DAG validation plus tripartite audit run confirming the node stays NON_PERFECTED while open.",
        "missing_mutation": "Mutation: Reclassify OWE-56 as DERIVED without Lean theorems; verify DAG validation fails closed."
    },
    "OWE-57": {
        "soundness": "Open item (0 Lean theorems, no Python check). The node states what is owed, imported or open and claims no result. Vulnerability: fixed_interpreter_in_rewriting_model, tm0_output_form_open stays a named admission until the discharge condition is met.",
        "prose_vs_code": "Prose names the source, the carried neighbours, the admission and the discharge. Code tracks the node as OWED with edges from OWE-55, DER-188.",
        "boundaries_assumptions": "Admissions: fixed_interpreter_in_rewriting_model, tm0_output_form_open. Discharge as stated in the node.",
        "missing_unit": "Unit: (1) a Lean statement of the owed item at its smallest instance; (2) a Python check of that instance where the item is finite.",
        "missing_integration": "Integration: Seam test from OWE-55, DER-188 to OWE-57 confirming that the carried statements named in the node exist in their receipts.",
        "missing_e2e": "End-to-End: DAG validation plus tripartite audit run confirming the node stays NON_PERFECTED while open.",
        "missing_mutation": "Mutation: Reclassify OWE-57 as DERIVED without Lean theorems; verify DAG validation fails closed."
    },
    "OWE-58": {
        "soundness": "Open item (0 Lean theorems, no Python check). The node states what is owed, imported or open and claims no result. Vulnerability: phi1_coefficient_dichotomy stays a named admission until the discharge condition is met.",
        "prose_vs_code": "Prose names the source, the carried neighbours, the admission and the discharge. Code tracks the node as OWED with edges from DER-192.",
        "boundaries_assumptions": "Admissions: phi1_coefficient_dichotomy. Discharge as stated in the node.",
        "missing_unit": "Unit: (1) a Lean statement of the owed item at its smallest instance; (2) a Python check of that instance where the item is finite.",
        "missing_integration": "Integration: Seam test from DER-192 to OWE-58 confirming that the carried statements named in the node exist in their receipts.",
        "missing_e2e": "End-to-End: DAG validation plus tripartite audit run confirming the node stays NON_PERFECTED while open.",
        "missing_mutation": "Mutation: Reclassify OWE-58 as DERIVED without Lean theorems; verify DAG validation fails closed."
    },
    "OWE-59": {
        "soundness": "Open item (0 Lean theorems, no Python check). The node states what is owed, imported or open and claims no result. Vulnerability: real_analysis_host_admission stays a named admission until the discharge condition is met.",
        "prose_vs_code": "Prose names the source, the carried neighbours, the admission and the discharge. Code tracks the node as OWED with edges from OWE-46, DER-184, DER-185.",
        "boundaries_assumptions": "Admissions: real_analysis_host_admission. Discharge as stated in the node.",
        "missing_unit": "Unit: (1) a Lean statement of the owed item at its smallest instance; (2) a Python check of that instance where the item is finite.",
        "missing_integration": "Integration: Seam test from OWE-46, DER-184, DER-185 to OWE-59 confirming that the carried statements named in the node exist in their receipts.",
        "missing_e2e": "End-to-End: DAG validation plus tripartite audit run confirming the node stays NON_PERFECTED while open.",
        "missing_mutation": "Mutation: Reclassify OWE-59 as DERIVED without Lean theorems; verify DAG validation fails closed."
    },
    "OWE-60": {
        "soundness": "Open item (0 Lean theorems, no Python check). The node states what is owed, imported or open and claims no result. Vulnerability: finite_quantum_gate_model stays a named admission until the discharge condition is met.",
        "prose_vs_code": "Prose names the source, the carried neighbours, the admission and the discharge. Code tracks the node as OWED with edges from DER-183.",
        "boundaries_assumptions": "Admissions: finite_quantum_gate_model. Discharge as stated in the node.",
        "missing_unit": "Unit: (1) a Lean statement of the owed item at its smallest instance; (2) a Python check of that instance where the item is finite.",
        "missing_integration": "Integration: Seam test from DER-183 to OWE-60 confirming that the carried statements named in the node exist in their receipts.",
        "missing_e2e": "End-to-End: DAG validation plus tripartite audit run confirming the node stays NON_PERFECTED while open.",
        "missing_mutation": "Mutation: Reclassify OWE-60 as DERIVED without Lean theorems; verify DAG validation fails closed."
    },
    "OWE-61": {
        "soundness": "Open item (0 Lean theorems, no Python check). The node states what is owed, imported or open and claims no result. Vulnerability: complex_matrix_host_admission stays a named admission until the discharge condition is met.",
        "prose_vs_code": "Prose names the source, the carried neighbours, the admission and the discharge. Code tracks the node as OWED with edges from DER-194.",
        "boundaries_assumptions": "Admissions: complex_matrix_host_admission. Discharge as stated in the node.",
        "missing_unit": "Unit: (1) a Lean statement of the owed item at its smallest instance; (2) a Python check of that instance where the item is finite.",
        "missing_integration": "Integration: Seam test from DER-194 to OWE-61 confirming that the carried statements named in the node exist in their receipts.",
        "missing_e2e": "End-to-End: DAG validation plus tripartite audit run confirming the node stays NON_PERFECTED while open.",
        "missing_mutation": "Mutation: Reclassify OWE-61 as DERIVED without Lean theorems; verify DAG validation fails closed."
    },
    "OWE-62": {
        "soundness": "Open item (0 Lean theorems, no Python check). The node states what is owed, imported or open and claims no result. Vulnerability: tm_cost_model_laws, standard_complexity_class_equivalence stays a named admission until the discharge condition is met.",
        "prose_vs_code": "Prose names the source, the carried neighbours, the admission and the discharge. Code tracks the node as OWED with edges from OWE-54, DER-191.",
        "boundaries_assumptions": "Admissions: tm_cost_model_laws, standard_complexity_class_equivalence. Discharge as stated in the node.",
        "missing_unit": "Unit: (1) a Lean statement of the owed item at its smallest instance; (2) a Python check of that instance where the item is finite.",
        "missing_integration": "Integration: Seam test from OWE-54, DER-191 to OWE-62 confirming that the carried statements named in the node exist in their receipts.",
        "missing_e2e": "End-to-End: DAG validation plus tripartite audit run confirming the node stays NON_PERFECTED while open.",
        "missing_mutation": "Mutation: Reclassify OWE-62 as DERIVED without Lean theorems; verify DAG validation fails closed."
    },
    "OWE-63": {
        "soundness": "Open item (0 Lean theorems, no Python check). The node states what is owed, imported or open and claims no result. Vulnerability: fixed_interpreter_in_rewriting_model, computable_decider_class_bridge stays a named admission until the discharge condition is met.",
        "prose_vs_code": "Prose names the source, the carried neighbours, the admission and the discharge. Code tracks the node as OWED with edges from OWE-55, DER-188.",
        "boundaries_assumptions": "Admissions: fixed_interpreter_in_rewriting_model, computable_decider_class_bridge. Discharge as stated in the node.",
        "missing_unit": "Unit: (1) a Lean statement of the owed item at its smallest instance; (2) a Python check of that instance where the item is finite.",
        "missing_integration": "Integration: Seam test from OWE-55, DER-188 to OWE-63 confirming that the carried statements named in the node exist in their receipts.",
        "missing_e2e": "End-to-End: DAG validation plus tripartite audit run confirming the node stays NON_PERFECTED while open.",
        "missing_mutation": "Mutation: Reclassify OWE-63 as DERIVED without Lean theorems; verify DAG validation fails closed."
    }
}
_COMPUTATION_WAVE_ADV2 = {
    "DER-182": {
        "id": "DER-182",
        "code": "COMP-WORD-REWRITING-BASE",
        "layer": "9_COMPUTATION_AND_COMPLEXITY",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Word Rewriting over Admitted Marks: One Step, Reach, Contexts",
        "current_coverage": {
            "lean_theorems_count": 5,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_rewriting_mutations.py"
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 1,
            "outgoing_edge_count": 4
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of Rewriting in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement."
        ],
        "missing_integration_tests": [
            "Upstream integration tests from OWE-01.",
            "Receipt integration tests on docs/computation_rewriting_verification.json.",
            "Admission integration tests for S0_lean_core_host."
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_rewriting_mutations.py."
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of Rewriting.",
            "Lean theorem removal tests on Computation.Rewriting.",
            "Fixture table perturbation tests."
        ]
    },
    "DER-183": {
        "id": "DER-183",
        "code": "COMP-BOOLE-FROM-PRIMITIVE-DIFFERENCE",
        "layer": "9_COMPUTATION_AND_COMPLEXITY",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Boole from the Primitive Difference: Two-Slot Carrier as Bool, Shannon Expansion, NAND Completeness and the Reversible Embedding",
        "current_coverage": {
            "lean_theorems_count": 24,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_boole_from_difference_mutations.py"
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 2,
            "outgoing_edge_count": 2
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of BooleFromDifference in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement."
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-01.",
            "Receipt integration tests on docs/computation_boole_from_difference_verification.json.",
            "Admission integration tests for S0_lean_core_host."
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_boole_from_difference_mutations.py."
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of BooleFromDifference.",
            "Lean theorem removal tests on Computation.BooleFromDifference.",
            "Fixture table perturbation tests."
        ]
    },
    "DER-184": {
        "id": "DER-184",
        "code": "COMP-BINARY-CODING-EXACT-WIDTH",
        "layer": "9_COMPUTATION_AND_COMPLEXITY",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Binary Coding of Marks: Injective Word Codes and the Exact Fixed Width N <= 2^w",
        "current_coverage": {
            "lean_theorems_count": 19,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_binary_coding_mutations.py"
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 2,
            "outgoing_edge_count": 1
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of BinaryCoding in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement."
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-26.",
            "Receipt integration tests on docs/computation_binary_coding_verification.json.",
            "Admission integration tests for S0_lean_core_host."
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_binary_coding_mutations.py."
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of BinaryCoding.",
            "Lean theorem removal tests on Computation.BinaryCoding.",
            "Fixture table perturbation tests."
        ]
    },
    "DER-185": {
        "id": "DER-185",
        "code": "COMP-SHANNON-CIRCUIT-COUNTING",
        "layer": "9_COMPUTATION_AND_COMPLEXITY",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Shannon Circuit Counting: Fewer NAND Circuits Than Truth Tables Leaves a Function Uncomputed",
        "current_coverage": {
            "lean_theorems_count": 44,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_circuit_counting_mutations.py"
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 2,
            "outgoing_edge_count": 1
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of CircuitCounting in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement."
        ],
        "missing_integration_tests": [
            "Upstream integration tests from OWE-01.",
            "Receipt integration tests on docs/computation_circuit_counting_verification.json.",
            "Admission integration tests for S0_lean_core_host."
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_circuit_counting_mutations.py."
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of CircuitCounting.",
            "Lean theorem removal tests on Computation.CircuitCounting.",
            "Fixture table perturbation tests."
        ]
    },
    "DER-186": {
        "id": "DER-186",
        "code": "COMP-WORDS-REWRITING-BOUNDED-REACH",
        "layer": "9_COMPUTATION_AND_COMPLEXITY",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Words and Rewriting over Admitted Marks: Separated Alphabets, Renaming, One-Hole Contexts, Decided Bounded Reach with a Sound Verdict, and Supply Growth",
        "current_coverage": {
            "lean_theorems_count": 91,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_word_rewriting_mutations.py"
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 2,
            "outgoing_edge_count": 1
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of WordRewriting in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement."
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-182.",
            "Receipt integration tests on docs/computation_word_rewriting_verification.json.",
            "Admission integration tests for S0_lean_core_host."
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_word_rewriting_mutations.py."
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of WordRewriting.",
            "Lean theorem removal tests on Computation.WordRewriting.",
            "Fixture table perturbation tests."
        ]
    },
    "DER-187": {
        "id": "DER-187",
        "code": "COMP-TURING-MACHINES-BY-REWRITING",
        "layer": "9_COMPUTATION_AND_COMPLEXITY",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Turing Machines by Word Rewriting: TM0 Step Simulation Both Ways, Halting as Irreducible Reach, Finite Rule List and the Right-Runner",
        "current_coverage": {
            "lean_theorems_count": 62,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_turing_rewriting_mutations.py"
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 2,
            "outgoing_edge_count": 5
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of TuringRewriting in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement."
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-182.",
            "Receipt integration tests on docs/computation_turing_rewriting_verification.json.",
            "Admission integration tests for S0_lean_core_host."
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_turing_rewriting_mutations.py."
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of TuringRewriting.",
            "Lean theorem removal tests on Computation.TuringRewriting.",
            "Fixture table perturbation tests."
        ]
    },
    "DER-188": {
        "id": "DER-188",
        "code": "COMP-DIAGONAL-HALTING-OBSTRUCTION",
        "layer": "9_COMPUTATION_AND_COMPLEXITY",
        "bucket": "DERIVED",
        "status_detail": "DERIVED_CONDITIONALLY",
        "title": "Diagonal Halting Obstruction for Declared Program Systems, Class-Relative Transport, and the Normal-Form Reach Bridge",
        "current_coverage": {
            "lean_theorems_count": 35,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_diagonal_halting_mutations.py"
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 6,
            "outgoing_edge_count": 2
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of DiagonalHalting in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement."
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-182, DER-108.",
            "Receipt integration tests on docs/computation_diagonal_halting_verification.json.",
            "Admission integration tests for S0_lean_core_host, fixed_interpreter_in_rewriting_model."
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_diagonal_halting_mutations.py."
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of DiagonalHalting.",
            "Lean theorem removal tests on Computation.DiagonalHalting.",
            "Fixture table perturbation tests."
        ]
    },
    "DER-189": {
        "id": "DER-189",
        "code": "COMP-AUTHORIZATION-BOUNDARY",
        "layer": "9_COMPUTATION_AND_COMPLEXITY",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Authorization Boundary: Report Factorization, Closed Two-Sided Verdicts and Finite Extensions",
        "current_coverage": {
            "lean_theorems_count": 52,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_authorization_boundary_mutations.py"
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 3,
            "outgoing_edge_count": 1
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of AuthorizationBoundary in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement."
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-05.",
            "Receipt integration tests on docs/computation_authorization_boundary_verification.json.",
            "Admission integration tests for S0_lean_core_host."
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_authorization_boundary_mutations.py."
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of AuthorizationBoundary.",
            "Lean theorem removal tests on Computation.AuthorizationBoundary.",
            "Fixture table perturbation tests."
        ]
    },
    "DER-190": {
        "id": "DER-190",
        "code": "COMP-AUTHORIZATION-MACHINES",
        "layer": "9_COMPUTATION_AND_COMPLEXITY",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Authorization Machines: Direct Machine Halt, Token Code Round Trip, Tape-Control Reports and Replay Binding",
        "current_coverage": {
            "lean_theorems_count": 51,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_authorization_machines_mutations.py"
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 3,
            "outgoing_edge_count": 0
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of AuthorizationMachines in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement."
        ],
        "missing_integration_tests": [
            "Upstream integration tests from OWE-01.",
            "Receipt integration tests on docs/computation_authorization_machines_verification.json.",
            "Admission integration tests for S0_lean_core_host."
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_authorization_machines_mutations.py."
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of AuthorizationMachines.",
            "Lean theorem removal tests on Computation.AuthorizationMachines.",
            "Fixture table perturbation tests."
        ]
    },
    "DER-191": {
        "id": "DER-191",
        "code": "COMP-P-NP-OVER-DECLARED-COST-MODEL",
        "layer": "9_COMPUTATION_AND_COMPLEXITY",
        "bucket": "DERIVED",
        "status_detail": "DERIVED_CONDITIONALLY",
        "title": "Polynomial Budgets, P and NP over a Declared Cost Model, Choice Replay for an Abstract Step System and Step-Bounded Rewriting Certificates",
        "current_coverage": {
            "lean_theorems_count": 81,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_poly_time_classes_mutations.py"
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 3,
            "outgoing_edge_count": 3
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of PolyTimeClasses in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement."
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-182.",
            "Receipt integration tests on docs/computation_poly_time_classes_verification.json.",
            "Admission integration tests for S0_lean_core_host, tm_cost_model_laws."
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_poly_time_classes_mutations.py."
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of PolyTimeClasses.",
            "Lean theorem removal tests on Computation.PolyTimeClasses.",
            "Fixture table perturbation tests."
        ]
    },
    "DER-192": {
        "id": "DER-192",
        "code": "COMP-TAGS-COLOURINGS-MAX-CUT",
        "layer": "9_COMPUTATION_AND_COMPLEXITY",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Tags Are 2^b-Colourings, the Apex Step, One-Bit Tags by Gauge Check, and Frustration Equals |E| Minus Max Cut",
        "current_coverage": {
            "lean_theorems_count": 78,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_tag_colouring_mutations.py",
                "scripts/check_complexity_small_instances.py",
                "tests/test_complexity_small_instances.py"
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 2,
            "outgoing_edge_count": 2
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of TagColouring in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement."
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-155.",
            "Receipt integration tests on docs/computation_tag_colouring_verification.json.",
            "Admission integration tests for S0_lean_core_host."
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_tag_colouring_mutations.py."
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of TagColouring.",
            "Lean theorem removal tests on Computation.TagColouring.",
            "Fixture table perturbation tests."
        ]
    },
    "DER-193": {
        "id": "DER-193",
        "code": "COMP-SIGNED-SUM-MODEL-COUNT",
        "layer": "9_COMPUTATION_AND_COMPLEXITY",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Signed Sums of F2 Polynomials Are Model Counts of a Parsimonious CNF",
        "current_coverage": {
            "lean_theorems_count": 60,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_signed_sum_count_mutations.py",
                "scripts/check_complexity_small_instances.py",
                "tests/test_complexity_small_instances.py"
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 2,
            "outgoing_edge_count": 1
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of SignedSumCount in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement."
        ],
        "missing_integration_tests": [
            "Upstream integration tests from OWE-01.",
            "Receipt integration tests on docs/computation_signed_sum_count_verification.json.",
            "Admission integration tests for S0_lean_core_host."
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_signed_sum_count_mutations.py."
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of SignedSumCount.",
            "Lean theorem removal tests on Computation.SignedSumCount.",
            "Fixture table perturbation tests."
        ]
    },
    "DER-194": {
        "id": "DER-194",
        "code": "QCV-FAULT-TOLERANCE-RECURRENCES",
        "layer": "9_COMPUTATION_AND_COMPLEXITY",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Fault-Tolerance Recurrences: Net-Rate Backlog Dichotomy, Concatenation Threshold Trichotomy, Overhead Growth Criterion and Viability Conjunction over Cleared Denominators",
        "current_coverage": {
            "lean_theorems_count": 68,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_fault_tolerance_recurrences_mutations.py"
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 1,
            "outgoing_edge_count": 1
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of FaultToleranceRecurrences in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement."
        ],
        "missing_integration_tests": [
            "Upstream integration tests from OWE-01.",
            "Receipt integration tests on docs/computation_fault_tolerance_recurrences_verification.json.",
            "Admission integration tests for S0_lean_core_host."
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_fault_tolerance_recurrences_mutations.py."
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of FaultToleranceRecurrences.",
            "Lean theorem removal tests on Computation.FaultToleranceRecurrences.",
            "Fixture table perturbation tests."
        ]
    },
    "OWE-51": {
        "id": "OWE-51",
        "code": "COMP-P-VERSUS-NP-OPEN",
        "layer": "6_OWED_BRIDGES",
        "bucket": "OWED",
        "status_detail": "OPEN_PROOF_OBLIGATION",
        "title": "P versus NP relative to a Turing cost model: open",
        "current_coverage": {
            "lean_theorems_count": 0,
            "python_checks": [],
            "standalone_python_mechanization": False,
            "meta_validation_only": False,
            "incoming_edge_count": 3,
            "outgoing_edge_count": 0
        },
        "missing_unit_tests": [
            "Unit tests of the owed statement at its smallest instance.",
            "Boundary unit tests on the carried neighbours the statement cites.",
            "Counterexample unit tests searching small instances for a countermodel."
        ],
        "missing_integration_tests": [
            "Integration tests that OWE-51 is registered in admissions_catalog under tm_cost_model_laws.",
            "Upstream integration tests from OWE-62, OWE-54, DER-191.",
            "Tripartite audit integration tests that the node is classified NON_PERFECTED."
        ],
        "missing_end_to_end_tests": [
            "End-to-end ledger audit tracing the item from its atlas source to the node.",
            "DAG validation end-to-end tests with the node present.",
            "Ledger consistency end-to-end tests between the node and the wave report OWED table."
        ],
        "missing_mutation_tests": [
            "Admission catalog mutation tests deleting tm_cost_model_laws.",
            "Edge kind mutation tests changing an incoming motivates_bridge edge to derives.",
            "Status mutation tests marking OWE-51 DERIVED without Lean formalization."
        ]
    },
    "OWE-52": {
        "id": "OWE-52",
        "code": "COMP-COOK-LEVIN-IMPORT",
        "layer": "6_OWED_BRIDGES",
        "bucket": "OWED",
        "status_detail": "OPEN_PROOF_OBLIGATION",
        "title": "Cook-Levin: SAT is NP-complete under the Turing cost model (imported)",
        "current_coverage": {
            "lean_theorems_count": 0,
            "python_checks": [],
            "standalone_python_mechanization": False,
            "meta_validation_only": False,
            "incoming_edge_count": 2,
            "outgoing_edge_count": 0
        },
        "missing_unit_tests": [
            "Unit tests of the owed statement at its smallest instance.",
            "Boundary unit tests on the carried neighbours the statement cites.",
            "Counterexample unit tests searching small instances for a countermodel."
        ],
        "missing_integration_tests": [
            "Integration tests that OWE-52 is registered in admissions_catalog under cook_levin_import.",
            "Upstream integration tests from DER-193, DER-191.",
            "Tripartite audit integration tests that the node is classified NON_PERFECTED."
        ],
        "missing_end_to_end_tests": [
            "End-to-end ledger audit tracing the item from its atlas source to the node.",
            "DAG validation end-to-end tests with the node present.",
            "Ledger consistency end-to-end tests between the node and the wave report OWED table."
        ],
        "missing_mutation_tests": [
            "Admission catalog mutation tests deleting cook_levin_import.",
            "Edge kind mutation tests changing an incoming motivates_bridge edge to derives.",
            "Status mutation tests marking OWE-52 DERIVED without Lean formalization."
        ]
    },
    "OWE-53": {
        "id": "OWE-53",
        "code": "COMP-KARP-COLOURING-MAXCUT-IMPORT",
        "layer": "6_OWED_BRIDGES",
        "bucket": "OWED",
        "status_detail": "OPEN_PROOF_OBLIGATION",
        "title": "q-colouring (q at least 3) and MAX-CUT are NP-complete (imported)",
        "current_coverage": {
            "lean_theorems_count": 0,
            "python_checks": [],
            "standalone_python_mechanization": False,
            "meta_validation_only": False,
            "incoming_edge_count": 1,
            "outgoing_edge_count": 0
        },
        "missing_unit_tests": [
            "Unit tests of the owed statement at its smallest instance.",
            "Boundary unit tests on the carried neighbours the statement cites.",
            "Counterexample unit tests searching small instances for a countermodel."
        ],
        "missing_integration_tests": [
            "Integration tests that OWE-53 is registered in admissions_catalog under karp_np_completeness.",
            "Upstream integration tests from DER-192.",
            "Tripartite audit integration tests that the node is classified NON_PERFECTED."
        ],
        "missing_end_to_end_tests": [
            "End-to-end ledger audit tracing the item from its atlas source to the node.",
            "DAG validation end-to-end tests with the node present.",
            "Ledger consistency end-to-end tests between the node and the wave report OWED table."
        ],
        "missing_mutation_tests": [
            "Admission catalog mutation tests deleting karp_np_completeness.",
            "Edge kind mutation tests changing an incoming motivates_bridge edge to derives.",
            "Status mutation tests marking OWE-53 DERIVED without Lean formalization."
        ]
    },
    "OWE-54": {
        "id": "OWE-54",
        "code": "COMP-TM-COST-MODEL-LAWS",
        "layer": "6_OWED_BRIDGES",
        "bucket": "OWED",
        "status_detail": "OPEN_PROOF_OBLIGATION",
        "title": "Turing step counts satisfy the declared cost-model laws with polynomial overhead",
        "current_coverage": {
            "lean_theorems_count": 0,
            "python_checks": [],
            "standalone_python_mechanization": False,
            "meta_validation_only": False,
            "incoming_edge_count": 1,
            "outgoing_edge_count": 3
        },
        "missing_unit_tests": [
            "Unit tests of the owed statement at its smallest instance.",
            "Boundary unit tests on the carried neighbours the statement cites.",
            "Counterexample unit tests searching small instances for a countermodel."
        ],
        "missing_integration_tests": [
            "Integration tests that OWE-54 is registered in admissions_catalog under tm_cost_model_laws.",
            "Upstream integration tests from DER-187.",
            "Tripartite audit integration tests that the node is classified NON_PERFECTED."
        ],
        "missing_end_to_end_tests": [
            "End-to-end ledger audit tracing the item from its atlas source to the node.",
            "DAG validation end-to-end tests with the node present.",
            "Ledger consistency end-to-end tests between the node and the wave report OWED table."
        ],
        "missing_mutation_tests": [
            "Admission catalog mutation tests deleting tm_cost_model_laws.",
            "Edge kind mutation tests changing an incoming motivates_bridge edge to derives.",
            "Status mutation tests marking OWE-54 DERIVED without Lean formalization."
        ]
    },
    "OWE-55": {
        "id": "OWE-55",
        "code": "COMP-C6-FIXED-INTERPRETER-IMPORT",
        "layer": "6_OWED_BRIDGES",
        "bucket": "OWED",
        "status_detail": "OPEN_PROOF_OBLIGATION",
        "title": "A fixed interpreter machine in the rewriting model (host import)",
        "current_coverage": {
            "lean_theorems_count": 0,
            "python_checks": [],
            "standalone_python_mechanization": False,
            "meta_validation_only": False,
            "incoming_edge_count": 1,
            "outgoing_edge_count": 3
        },
        "missing_unit_tests": [
            "Unit tests of the owed statement at its smallest instance.",
            "Boundary unit tests on the carried neighbours the statement cites.",
            "Counterexample unit tests searching small instances for a countermodel."
        ],
        "missing_integration_tests": [
            "Integration tests that OWE-55 is registered in admissions_catalog under fixed_interpreter_in_rewriting_model.",
            "Upstream integration tests from DER-187.",
            "Tripartite audit integration tests that the node is classified NON_PERFECTED."
        ],
        "missing_end_to_end_tests": [
            "End-to-end ledger audit tracing the item from its atlas source to the node.",
            "DAG validation end-to-end tests with the node present.",
            "Ledger consistency end-to-end tests between the node and the wave report OWED table."
        ],
        "missing_mutation_tests": [
            "Admission catalog mutation tests deleting fixed_interpreter_in_rewriting_model.",
            "Edge kind mutation tests changing an incoming motivates_bridge edge to derives.",
            "Status mutation tests marking OWE-55 DERIVED without Lean formalization."
        ]
    },
    "OWE-56": {
        "id": "OWE-56",
        "code": "COMP-C4-UNBOUNDED-SUPPLY-IMPORT",
        "layer": "6_OWED_BRIDGES",
        "bucket": "OWED",
        "status_detail": "SUPPLIED_HOST_ADMISSION",
        "title": "Unbounded fresh-mark supply for unbounded computation (host admission)",
        "current_coverage": {
            "lean_theorems_count": 0,
            "python_checks": [],
            "standalone_python_mechanization": False,
            "meta_validation_only": False,
            "incoming_edge_count": 2,
            "outgoing_edge_count": 0
        },
        "missing_unit_tests": [
            "Unit tests of the owed statement at its smallest instance.",
            "Boundary unit tests on the carried neighbours the statement cites.",
            "Counterexample unit tests searching small instances for a countermodel."
        ],
        "missing_integration_tests": [
            "Integration tests that OWE-56 is registered in admissions_catalog under unbounded_fresh_mark_supply.",
            "Upstream integration tests from DER-186, DER-187.",
            "Tripartite audit integration tests that the node is classified NON_PERFECTED."
        ],
        "missing_end_to_end_tests": [
            "End-to-end ledger audit tracing the item from its atlas source to the node.",
            "DAG validation end-to-end tests with the node present.",
            "Ledger consistency end-to-end tests between the node and the wave report OWED table."
        ],
        "missing_mutation_tests": [
            "Admission catalog mutation tests deleting unbounded_fresh_mark_supply.",
            "Edge kind mutation tests changing an incoming motivates_bridge edge to derives.",
            "Status mutation tests marking OWE-56 DERIVED without Lean formalization."
        ]
    },
    "OWE-57": {
        "id": "OWE-57",
        "code": "COMP-C6-TM0-OUTPUT-FORM-OPEN",
        "layer": "6_OWED_BRIDGES",
        "bucket": "OWED",
        "status_detail": "OPEN_PROOF_OBLIGATION",
        "title": "Output decoding of the fixed interpreter at the TM0 level: open",
        "current_coverage": {
            "lean_theorems_count": 0,
            "python_checks": [],
            "standalone_python_mechanization": False,
            "meta_validation_only": False,
            "incoming_edge_count": 2,
            "outgoing_edge_count": 0
        },
        "missing_unit_tests": [
            "Unit tests of the owed statement at its smallest instance.",
            "Boundary unit tests on the carried neighbours the statement cites.",
            "Counterexample unit tests searching small instances for a countermodel."
        ],
        "missing_integration_tests": [
            "Integration tests that OWE-57 is registered in admissions_catalog under fixed_interpreter_in_rewriting_model.",
            "Upstream integration tests from OWE-55, DER-188.",
            "Tripartite audit integration tests that the node is classified NON_PERFECTED."
        ],
        "missing_end_to_end_tests": [
            "End-to-end ledger audit tracing the item from its atlas source to the node.",
            "DAG validation end-to-end tests with the node present.",
            "Ledger consistency end-to-end tests between the node and the wave report OWED table."
        ],
        "missing_mutation_tests": [
            "Admission catalog mutation tests deleting fixed_interpreter_in_rewriting_model.",
            "Edge kind mutation tests changing an incoming motivates_bridge edge to derives.",
            "Status mutation tests marking OWE-57 DERIVED without Lean formalization."
        ]
    },
    "OWE-58": {
        "id": "OWE-58",
        "code": "COMP-PHI1-COEFFICIENT-DICHOTOMY",
        "layer": "6_OWED_BRIDGES",
        "bucket": "OWED",
        "status_detail": "OPEN_PROOF_OBLIGATION",
        "title": "Phi1 coefficient dichotomy: linear programme over Q, conjectured NP-hard over Z/p on 2-complexes",
        "current_coverage": {
            "lean_theorems_count": 0,
            "python_checks": [],
            "standalone_python_mechanization": False,
            "meta_validation_only": False,
            "incoming_edge_count": 1,
            "outgoing_edge_count": 0
        },
        "missing_unit_tests": [
            "Unit tests of the owed statement at its smallest instance.",
            "Boundary unit tests on the carried neighbours the statement cites.",
            "Counterexample unit tests searching small instances for a countermodel."
        ],
        "missing_integration_tests": [
            "Integration tests that OWE-58 is registered in admissions_catalog under phi1_coefficient_dichotomy.",
            "Upstream integration tests from DER-192.",
            "Tripartite audit integration tests that the node is classified NON_PERFECTED."
        ],
        "missing_end_to_end_tests": [
            "End-to-end ledger audit tracing the item from its atlas source to the node.",
            "DAG validation end-to-end tests with the node present.",
            "Ledger consistency end-to-end tests between the node and the wave report OWED table."
        ],
        "missing_mutation_tests": [
            "Admission catalog mutation tests deleting phi1_coefficient_dichotomy.",
            "Edge kind mutation tests changing an incoming motivates_bridge edge to derives.",
            "Status mutation tests marking OWE-58 DERIVED without Lean formalization."
        ]
    },
    "OWE-59": {
        "id": "OWE-59",
        "code": "COMP-SHANNON-ENTROPY-REAL-HOST",
        "layer": "6_OWED_BRIDGES",
        "bucket": "OWED",
        "status_detail": "OPEN_PROOF_OBLIGATION",
        "title": "Shannon entropy and the coding theorems need a real-number host",
        "current_coverage": {
            "lean_theorems_count": 0,
            "python_checks": [],
            "standalone_python_mechanization": False,
            "meta_validation_only": False,
            "incoming_edge_count": 3,
            "outgoing_edge_count": 0
        },
        "missing_unit_tests": [
            "Unit tests of the owed statement at its smallest instance.",
            "Boundary unit tests on the carried neighbours the statement cites.",
            "Counterexample unit tests searching small instances for a countermodel."
        ],
        "missing_integration_tests": [
            "Integration tests that OWE-59 is registered in admissions_catalog under real_analysis_host_admission.",
            "Upstream integration tests from OWE-46, DER-184, DER-185.",
            "Tripartite audit integration tests that the node is classified NON_PERFECTED."
        ],
        "missing_end_to_end_tests": [
            "End-to-end ledger audit tracing the item from its atlas source to the node.",
            "DAG validation end-to-end tests with the node present.",
            "Ledger consistency end-to-end tests between the node and the wave report OWED table."
        ],
        "missing_mutation_tests": [
            "Admission catalog mutation tests deleting real_analysis_host_admission.",
            "Edge kind mutation tests changing an incoming motivates_bridge edge to derives.",
            "Status mutation tests marking OWE-59 DERIVED without Lean formalization."
        ]
    },
    "OWE-60": {
        "id": "OWE-60",
        "code": "COMP-BQP-QUANTUM-CIRCUIT-BRANCH",
        "layer": "6_OWED_BRIDGES",
        "bucket": "OWED",
        "status_detail": "OPEN_PROOF_OBLIGATION",
        "title": "Uniform quantum circuits and BQP as a conditional branch",
        "current_coverage": {
            "lean_theorems_count": 0,
            "python_checks": [],
            "standalone_python_mechanization": False,
            "meta_validation_only": False,
            "incoming_edge_count": 1,
            "outgoing_edge_count": 0
        },
        "missing_unit_tests": [
            "Unit tests of the owed statement at its smallest instance.",
            "Boundary unit tests on the carried neighbours the statement cites.",
            "Counterexample unit tests searching small instances for a countermodel."
        ],
        "missing_integration_tests": [
            "Integration tests that OWE-60 is registered in admissions_catalog under finite_quantum_gate_model.",
            "Upstream integration tests from DER-183.",
            "Tripartite audit integration tests that the node is classified NON_PERFECTED."
        ],
        "missing_end_to_end_tests": [
            "End-to-end ledger audit tracing the item from its atlas source to the node.",
            "DAG validation end-to-end tests with the node present.",
            "Ledger consistency end-to-end tests between the node and the wave report OWED table."
        ],
        "missing_mutation_tests": [
            "Admission catalog mutation tests deleting finite_quantum_gate_model.",
            "Edge kind mutation tests changing an incoming motivates_bridge edge to derives.",
            "Status mutation tests marking OWE-60 DERIVED without Lean formalization."
        ]
    },
    "OWE-61": {
        "id": "OWE-61",
        "code": "QCV-TRACE-DISTANCE-DECAY-COMPLEX-HOST",
        "layer": "6_OWED_BRIDGES",
        "bucket": "OWED",
        "status_detail": "OPEN_PROOF_OBLIGATION",
        "title": "Noisy-history trace-distance contraction and qubit Bloch decay need complex matrices",
        "current_coverage": {
            "lean_theorems_count": 0,
            "python_checks": [],
            "standalone_python_mechanization": False,
            "meta_validation_only": False,
            "incoming_edge_count": 1,
            "outgoing_edge_count": 0
        },
        "missing_unit_tests": [
            "Unit tests of the owed statement at its smallest instance.",
            "Boundary unit tests on the carried neighbours the statement cites.",
            "Counterexample unit tests searching small instances for a countermodel."
        ],
        "missing_integration_tests": [
            "Integration tests that OWE-61 is registered in admissions_catalog under complex_matrix_host_admission.",
            "Upstream integration tests from DER-194.",
            "Tripartite audit integration tests that the node is classified NON_PERFECTED."
        ],
        "missing_end_to_end_tests": [
            "End-to-end ledger audit tracing the item from its atlas source to the node.",
            "DAG validation end-to-end tests with the node present.",
            "Ledger consistency end-to-end tests between the node and the wave report OWED table."
        ],
        "missing_mutation_tests": [
            "Admission catalog mutation tests deleting complex_matrix_host_admission.",
            "Edge kind mutation tests changing an incoming motivates_bridge edge to derives.",
            "Status mutation tests marking OWE-61 DERIVED without Lean formalization."
        ]
    },
    "OWE-62": {
        "id": "OWE-62",
        "code": "COMP-STANDARD-P-NP-CLASS-EQUIVALENCE",
        "layer": "6_OWED_BRIDGES",
        "bucket": "OWED",
        "status_detail": "OPEN_PROOF_OBLIGATION",
        "title": "InP and NP over the Turing cost model coincide with the standard classes P and NP",
        "current_coverage": {
            "lean_theorems_count": 0,
            "python_checks": [],
            "standalone_python_mechanization": False,
            "meta_validation_only": False,
            "incoming_edge_count": 2,
            "outgoing_edge_count": 1
        },
        "missing_unit_tests": [
            "Unit tests of the owed statement at its smallest instance.",
            "Boundary unit tests on the carried neighbours the statement cites.",
            "Counterexample unit tests searching small instances for a countermodel."
        ],
        "missing_integration_tests": [
            "Integration tests that OWE-62 is registered in admissions_catalog under tm_cost_model_laws.",
            "Upstream integration tests from OWE-54, DER-191.",
            "Tripartite audit integration tests that the node is classified NON_PERFECTED."
        ],
        "missing_end_to_end_tests": [
            "End-to-end ledger audit tracing the item from its atlas source to the node.",
            "DAG validation end-to-end tests with the node present.",
            "Ledger consistency end-to-end tests between the node and the wave report OWED table."
        ],
        "missing_mutation_tests": [
            "Admission catalog mutation tests deleting tm_cost_model_laws.",
            "Edge kind mutation tests changing an incoming motivates_bridge edge to derives.",
            "Status mutation tests marking OWE-62 DERIVED without Lean formalization."
        ]
    },
    "OWE-63": {
        "id": "OWE-63",
        "code": "COMP-COMPUTABLE-DECIDER-CLASS-BRIDGE",
        "layer": "6_OWED_BRIDGES",
        "bucket": "OWED",
        "status_detail": "OPEN_PROOF_OBLIGATION",
        "title": "Halting obstruction for computable deciders: the allowed class is the class of computable predicates",
        "current_coverage": {
            "lean_theorems_count": 0,
            "python_checks": [],
            "standalone_python_mechanization": False,
            "meta_validation_only": False,
            "incoming_edge_count": 2,
            "outgoing_edge_count": 0
        },
        "missing_unit_tests": [
            "Unit tests of the owed statement at its smallest instance.",
            "Boundary unit tests on the carried neighbours the statement cites.",
            "Counterexample unit tests searching small instances for a countermodel."
        ],
        "missing_integration_tests": [
            "Integration tests that OWE-63 is registered in admissions_catalog under fixed_interpreter_in_rewriting_model.",
            "Upstream integration tests from OWE-55, DER-188.",
            "Tripartite audit integration tests that the node is classified NON_PERFECTED."
        ],
        "missing_end_to_end_tests": [
            "End-to-end ledger audit tracing the item from its atlas source to the node.",
            "DAG validation end-to-end tests with the node present.",
            "Ledger consistency end-to-end tests between the node and the wave report OWED table."
        ],
        "missing_mutation_tests": [
            "Admission catalog mutation tests deleting fixed_interpreter_in_rewriting_model.",
            "Edge kind mutation tests changing an incoming motivates_bridge edge to derives.",
            "Status mutation tests marking OWE-63 DERIVED without Lean formalization."
        ]
    }
}
ADV1_WDP_CRITIQUES.update(_COMPUTATION_WAVE_ADV1)
ADV2_WDP_NODES.update(_COMPUTATION_WAVE_ADV2)


# Slice P1 of the three-action-principles study (2026-11-11): one node, new statements.
_RELATIVE_PHASE_WITNESS_ADV1 = {
    "DER-173": {
        "soundness": "Verified across 12 Lean theorems in WitnessedDifference.RelativePhaseWitness under propext and Quot.sound, no Classical.choice. The two laws hold for every Gaussian-integer pair; the lower bounds three_edge_phi_A and three_edge_phi_B quantify over every Int repair and every whole-turn lift. Written and checked in one session by one author. An adversarial reading of the sources on 2026-11-11 (no independent compile) left the twelve theorem statements unchanged and found the prose overstated at four points, corrected in the docstring, the doc and the node statement: the equal minimum of the two triples is over all lifts and repairs together and fails lift by lift (labels (6, 0, 2) and (6, 1, 2): 6 and 5); the common holonomy datum of the study is a reading and is not constructed here; the decoder returns twice each component and says nothing about the fibre of the three readouts; the lift range of the finite check rests on a written argument, not on the closed form.",
        "prose_vs_code": "Node statement follows the module docstring. The slice plan listed eleven statements; the module has twelve, the extra one being the support statement sixthRoot_table. Against the scratch version in the study package: qabs of Obstruction replaces a local absolute value, sixthRoot is defined on k % 6, and eMul was added for the table check.",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host, S5_additive_cost_target, chosen carriers (Gaussian-integer pairs; Eisenstein integers as Int pairs), chosen readouts (weights, mix, quad), supplied data (four pairs, two phase triples), imported reading (amplitudes add, readout is a squared modulus). Not carried or left open: angles outside the finite grids; rational or real potentials; completeness of cost plus one orientation bit on one cycle; other graphs; any variety functional.",
        "missing_unit": "Unit: (1) A Lean statement that the cost with one orientation bit determines the class on one cycle, which is not carried; (2) the three-edge closed form N minus the largest cyclic gap as a Lean statement for every triple, not only two; (3) a relative-holonomy space for three paths with Lean statements that cost and intensity both factor through it and that the intensity does not factor through the minimum cost; (4) the fixed-lift minima 6 and 5 as a Lean statement; (5) a decoder to (relCos, relSin) without the factor 2.",
        "missing_integration": "Integration: Seam test connecting DER-111 and DER-114 to DER-173 on one shared two-path instance.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_relative_phase_witness_verification.json.",
        "missing_mutation": "Mutation: Extend the 20 statement mutants in tests/test_relative_phase_witness_mutations.py with mutants of the supplied data pairs and with enumeration mutants of scripts/check_relative_phase_witness.py.",
    },
}

_RELATIVE_PHASE_WITNESS_ADV2 = {
    "DER-173": {
        "id": "DER-173",
        "code": "TAW-RELATIVE-PHASE-WITNESS-READOUTS-AND-L1-COST",
        "layer": "3_FINITE_OBSTRUCTION_AND_GAUGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Three Integer Readouts Decode Relative Phase Data; the Two-Edge L1 Repair Cost Is |x1-x2| and Equal Three-Edge Costs Carry Different Intensities",
        "current_coverage": {
            "lean_theorems_count": 12,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "scripts/check_relative_phase_witness.py",
                "tests/test_check_relative_phase_witness.py",
                "tests/test_relative_phase_witness_mutations.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 7,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests of the two laws on Gaussian-integer pairs outside the box -3..3.",
            "Boundary unit tests at zero amplitudes and at equal phases.",
            "Property unit tests on random lifts of the two phase triples.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-111, DER-114, DER-62, DER-51 and TFQ-0626.",
            "Receipt integration tests on docs/wdp_relative_phase_witness_verification.json.",
            "Admission integration tests for S0_lean_core_host and S5_additive_cost_target.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-check of the finite counts against the tables of the study package.",
            "Full mutation suite execution via tests/test_relative_phase_witness_mutations.py.",
        ],
        "missing_mutation_tests": [
            "Hypothesis and data removal tests on the two missing-decoder statements.",
            "Lean theorem removal tests on WitnessedDifference.RelativePhaseWitness.",
            "Enumeration mutation tests of scripts/check_relative_phase_witness.py.",
        ],
    },
}
ADV1_WDP_CRITIQUES.update(_RELATIVE_PHASE_WITNESS_ADV1)
ADV2_WDP_NODES.update(_RELATIVE_PHASE_WITNESS_ADV2)


# Second slice of the three-action-principles study (2026-11-11): one node, new statements.
_RELATIVE_HOLONOMY_BRIDGE_ADV1 = {
    "DER-195": {
        "soundness": "Verified across 43 Lean theorems in WitnessedDifference.RelativeHolonomyBridge under propext and Quot.sound, no Classical.choice. The minimum statements quantify over every Int repair and every lift by a multiple of N, for every N > 0 and every integer phase triple; the order 6 statements quantify over every natural phase triple, the class functions take the typed carrier RelativeHolonomy6 = Fin 6 x Fin 6, and the intensity factorisation follows from phase-shift invariance (multiplicativity of the Eisenstein norm and unit norm of every sixth root); evaluations remain for the table over the 36 classes and for the order 24 carrier (the order of x, the agreement with the order 6 intensity on 36 representatives, and the named pair). The statement mutants with a named counterexample are refuted inside the mutant against the mutated theorem itself; the others rest on a failed compile. Checked before registration: the lower bound holds with no range hypotheses, each range hypothesis of the attained statement is needed, and the statements were written after two adversarial readings of DER-173. Written and checked in one session by one author; no independent review of these statements has been run.",
        "prose_vs_code": "Node statement follows the module docstring. Against the proposal of 23 trial statements: the gap formula is stated on the classes for points in any order and for every integer triple, the lower bound carries no range hypotheses, and five statements were added (the tie to hol, the image, the fibres, the cost as one function on the image, the table); docs/wdp_relative_holonomy_bridge.md lists the differences. After the review of 2026-11-11: typed carrier with hCost_nonneg and gapCostN_nonneg, and eight algebraic statements behind intensity3_shift. After the review of #49: the order 24 pair as Lean statements on the carrier Z[x]/(x^8 - x^4 + 1).",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host, S5_additive_cost_target, carriers and readouts of DER-173, chosen class representative (0, d1, d2), supplied data (two triples, two lifted label triples, one refused tuple), imported reading (amplitudes add, readout is a squared modulus). Not carried or left open: the intensity side at orders other than 6; the order 24 comparison; a map between amplitude pairs and integer claims; rational or real potentials; the converse of the coherence identity; other graphs; any variety functional.",
        "missing_unit": "Unit: (1) The intensity as a function of the relative holonomy at an order other than 6; (2) the comparison of cost and intensity at every order, beyond the order 24 pair; (3) the minimum over rational potentials.",
        "missing_integration": "Integration: Seam test connecting DER-173 and DER-114 to DER-195 on the named triples (0, 0, 2) and (0, 1, 2), from cycle holonomy to class to cost and intensity.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_relative_holonomy_bridge_verification.json.",
        "missing_mutation": "Mutation: Extend the 44 statement mutants in tests/test_relative_holonomy_bridge_mutations.py with mutants of the supplied data and with enumeration mutants of scripts/check_relative_holonomy_bridge.py.",
    },
}

_RELATIVE_HOLONOMY_BRIDGE_ADV2 = {
    "DER-195": {
        "id": "DER-195",
        "code": "TAW-RELATIVE-HOLONOMY-BRIDGE-COST-AND-INTENSITY",
        "layer": "3_FINITE_OBSTRUCTION_AND_GAUGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Relative Holonomy of Three Parallel Edges: Minimum L1 Repair Cost and Intensity Both Factor Through It; the Cost Does Not Carry the Intensity",
        "current_coverage": {
            "lean_theorems_count": 43,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "scripts/check_relative_holonomy_bridge.py",
                "tests/test_check_relative_holonomy_bridge.py",
                "tests/test_relative_holonomy_bridge_mutations.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 8,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests of the gap formula against search at orders above 12.",
            "Boundary unit tests at coincident phases and at order 1.",
            "Property unit tests of relHol6 on phase triples above two periods.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-173, DER-114, DER-111, DER-62, DER-51 and TFQ-0626.",
            "Receipt integration tests on docs/wdp_relative_holonomy_bridge_verification.json.",
            "Admission integration tests for S0_lean_core_host and S5_additive_cost_target.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-check of the finite counts against the tables of the study package.",
            "Full mutation suite execution via tests/test_relative_holonomy_bridge_mutations.py.",
        ],
        "missing_mutation_tests": [
            "Hypothesis and data removal tests on the two missing-decoder statements.",
            "Lean theorem removal tests on WitnessedDifference.RelativeHolonomyBridge.",
            "Enumeration mutation tests of scripts/check_relative_holonomy_bridge.py.",
        ],
    },
}
ADV1_WDP_CRITIQUES.update(_RELATIVE_HOLONOMY_BRIDGE_ADV1)
ADV2_WDP_NODES.update(_RELATIVE_HOLONOMY_BRIDGE_ADV2)


# 19L57G1 admission_sign_shadow ASS-01..03 (2026-11-11): one node, reconstruction.
_EXCHANGE_SIGN_CHARACTER_ADV1 = {
    "DER-330": {
        "soundness": "Verified across 31 Lean theorems in WitnessedDifference.ExchangeSignCharacter under propext and Quot.sound (the structure extensionality uses funext). The classification quantifies over every character, every label and every map of three points on the declared carriers, and holds at type level: every character equals the trivial one or the sign, the two differ, and they are the two DER-174 index pairings at N = 2. 26 statement mutants fail to compile, among them the removal of each nontriviality and basepoint hypothesis, and each mutated statement elaborates and is refuted inside the mutant by a named counterexample; a witness that uses a placeholder is rejected. The gated mutation run is bound to an execution receipt (docs/gated_execution_receipts/test_exchange_sign_character_mutations.json). Two adversarial reviews (2026-11-11) found the mathematical core sound; the third asked for the type-level classification, an OWED node for the operational bridge and execution evidence for the gated suite, all carried.",
        "prose_vs_code": "Node statement follows the module docstring. Against the source file: the carrier, the exchange and the action of the source are not restated, since DER-01 and DER-02 carry them; the three-point statements are carried; new statements are operational_nontrivial_iff_faithful, sign_relative_is_label, the existence and difference of the two labels, the type-level classification and the DER-174 index correspondence; docs/wdp_exchange_sign_character.md lists the correspondence.",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host, the DER-02 carrier, operational nontriviality and a basepoint value as hypotheses, the calibration toInt. The two equivalences relate readings of one supplied character and are not evidence that nontriviality has been witnessed; the connector from an observation that does not contain the character is the open obligation OWE-110. Not carried: the count and mixing statements of the source file; a double cover with loops.",
        "missing_unit": "Unit: (1) Characters of C2 with values in a group with more than two elements.",
        "missing_integration": "Integration: (1) Admission test for OWE-110: an observation input that does not contain a preselected character must return an explicit unresolved obligation, not the sign.",
        "missing_e2e": "End-to-End: (1) Cross-check of the Python enumeration of scripts/check_exchange_sign_character.py against the Lean theorem list of the receipt.",
        "missing_mutation": "Mutation: (1) Mutants of the polarity negation Polarity.neg.",
    },
}

_EXCHANGE_SIGN_CHARACTER_ADV2 = {
    "DER-330": {
        "id": "DER-330",
        "code": "ASS-EXCHANGE-CHARACTER-SIGN-NOT-FORCED",
        "layer": "1_PRE_SEAL_MARK_AND_TORSOR",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Characters of the Two-Point Exchange: Exactly Trivial and Sign; the Sign Follows Only from Supplied Nontriviality, and Relative Labels Need a Basepoint",
        "current_coverage": {
            "lean_theorems_count": 31,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "scripts/check_exchange_sign_character.py",
                "tests/test_check_exchange_sign_character.py",
                "tests/test_exchange_sign_character_mutations.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 4,
            "outgoing_edge_count": 1,
        },
        # Existing tests, not missing ones: the C2 table and both-basepoint label checks are in
        # scripts/check_exchange_sign_character.py (refusal tests in
        # tests/test_check_exchange_sign_character.py); receipt regeneration, verification and
        # theorem removal are scripts/check_primitive_difference.py --verify-receipt; mutants of
        # relativeValue are M8-M10 and M26. Their execution evidence is reported per node by the
        # audit (gated_checks), not here.
        "missing_unit_tests": [
            "Characters with values in a group with more than two elements.",
        ],
        "missing_integration_tests": [
            "Python seam test from DER-02 c2Mul and DER-01 counterpart to the enumeration of check_exchange_sign_character.py.",
        ],
        "missing_end_to_end_tests": [
            "Cross-check of the Python enumeration against the Lean theorem list.",
        ],
        "missing_mutation_tests": [
            "Mutants of Polarity.neg and Polarity.toInt.",
        ],
    },
}
_EXCHANGE_SIGN_CHARACTER_ADV1["OWE-110"] = {
    "soundness": "Open obligation, no Lean statement yet. It records that DER-330 classifies supplied characters and does not determine which character an observation realises; the equivalences of DER-330 read one supplied character and do not discharge it.",
    "prose_vs_code": "Statement in dag/derivation_dag.json and docs/wdp_exchange_sign_character.md; no module or check exists for it. DER-330 motivates it through a motivates_bridge edge and does not require it.",
    "boundaries_assumptions": "Admission: exchange_observation_character_connector, defined here. Supplying the sign, nontriviality, faithfulness or label separation as an input does not discharge it.",
    "missing_unit": "Unit: (1) An observation type whose values do not contain a character, with a map to ExchangeCharacter defined without the desired value.",
    "missing_integration": "Integration: (1) Seam from the observation map to DER-330 operational_nontrivial_iff_faithful.",
    "missing_e2e": "End-to-End: (1) Admission run in which an observation that does not determine the character returns an explicit unresolved result instead of the sign.",
    "missing_mutation": "Mutation: (1) A connector that defaults to the sign must be refused.",
}
_EXCHANGE_SIGN_CHARACTER_ADV2["OWE-110"] = {
    "id": "OWE-110",
    "code": "ASS-OBSERVATION-TO-CHARACTER-CONNECTOR",
    "layer": "6_OWED_BRIDGES",
    "bucket": "OWED",
    "status_detail": "OPEN_PROOF_OBLIGATION",
    "title": "Operational bridge for the exchange sign: an observation that does not contain the character determines which character it realises",
    "current_coverage": {
        "lean_theorems_count": 0,
        "python_checks": [],
        "standalone_python_mechanization": False,
        "meta_validation_only": False,
        "incoming_edge_count": 1,
        "outgoing_edge_count": 0,
    },
    "missing_unit_tests": ["Observation-to-character map on a declared finite observation type."],
    "missing_integration_tests": ["Integration with DER-330 on the trivial and the sign character."],
    "missing_end_to_end_tests": ["Unresolved-result path for an observation that does not determine the character."],
    "missing_mutation_tests": ["Connector that returns the sign by default."],
}
ADV1_WDP_CRITIQUES.update(_EXCHANGE_SIGN_CHARACTER_ADV1)
ADV2_WDP_NODES.update(_EXCHANGE_SIGN_CHARACTER_ADV2)

# LGGR/PFP/CW integration wave C (LGGR@0b026fa, PFP@8050c66, CW@15df75f), appended by research/integration/legacy_2026-11-10/register_waveC.py.
_LGGR_PFP_CW_WAVE_C_ADV1 = {
    "DER-197": {
        "soundness": "Verified across 75 Lean theorems in ProjectionObstruction.Curvature.GroupPlaquetteHolonomy under propext and Quot.sound, no Classical.choice (axiom tally {\"{}\": 26, \"{propext}\": 42, \"{Quot.sound, propext}\": 7}). Main statements: prod_revLinks, prod_rotate, pathHol_gauge, closed_gauge_conj, pathHol_reverse, plaq_gauge, gauge_flat_iff, skip_verdict. Independent adversarial review of the slice (hypothesis deletion, vacuity, statement against docstring, mutants, axioms); its findings were fixed in the slice or recorded in research/integration/legacy_2026-11-10/WAVEC_REPORT.md.",
        "prose_vs_code": "Node statement follows the module docstring; restatements against the legacy sources (LGGR@0b026fa, PFP@8050c66, CW@15df75f) are listed in the docstring and in the wave report.",
        "boundaries_assumptions": "Admissions: S0_lean_core_host. Chosen carriers and supplied fixtures as named in the module docstring.",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of ProjectionObstruction.Curvature.GroupPlaquetteHolonomy; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting TFQ-0683, DER-133 to DER-197.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/po_curvature_group_plaquette_holonomy_verification.json.",
        "missing_mutation": "Mutation: Extend the statement mutants in tests/test_group_plaquette_holonomy_mutations.py with mutants of the main theorems no mutant touches."
    },
    "DER-198": {
        "soundness": "Verified across 21 Lean theorems in WitnessedDifference.WalkTransportCovariance under propext and Quot.sound, no Classical.choice (axiom tally {\"{}\": 10, \"{propext}\": 11}). Main statements: tri_moved, tri_recomposite, oneEnd_open_walk_agrees, tri_loop_composite, tri_loop_fixed_point_free, oneEnd_loop_involution, oneEnd_not_regauge, oneEnd_realized_without_inverse. Independent adversarial review of the slice (hypothesis deletion, vacuity, statement against docstring, mutants, axioms); its findings were fixed in the slice or recorded in research/integration/legacy_2026-11-10/WAVEC_REPORT.md.",
        "prose_vs_code": "Node statement follows the module docstring; restatements against the legacy sources (LGGR@0b026fa, PFP@8050c66, CW@15df75f) are listed in the docstring and in the wave report.",
        "boundaries_assumptions": "Admissions: S0_lean_core_host. Chosen carriers and supplied fixtures as named in the module docstring.",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of WitnessedDifference.WalkTransportCovariance; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting DER-132 to DER-198.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_walk_transport_covariance_verification.json.",
        "missing_mutation": "Mutation: Extend the statement mutants in tests/test_walk_transport_covariance_mutations.py with mutants of the main theorems no mutant touches."
    },
    "DER-199": {
        "soundness": "Verified across 70 Lean theorems in WitnessedDifference.DiscreteHodgeSplit under propext and Quot.sound, no Classical.choice (axiom tally {\"{}\": 5, \"{Quot.sound, propext}\": 37, \"{propext}\": 28}). Main statements: twoHole_d0_const, twoHole_d0_rank_certificate, twoHole_d1_onto, twoHole_harmonic_basis, twoHole_betti, twoHole_split_unique, twoHole_unbalanced_split, twoHole_shifted_split. Independent adversarial review of the slice (hypothesis deletion, vacuity, statement against docstring, mutants, axioms); its findings were fixed in the slice or recorded in research/integration/legacy_2026-11-10/WAVEC_REPORT.md.",
        "prose_vs_code": "Node statement follows the module docstring; restatements against the legacy sources (LGGR@0b026fa, PFP@8050c66, CW@15df75f) are listed in the docstring and in the wave report.",
        "boundaries_assumptions": "Admissions: S0_lean_core_host, M1_carrier_multiplicity. Chosen carriers and supplied fixtures as named in the module docstring.",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of WitnessedDifference.DiscreteHodgeSplit; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting OWE-01 to DER-199.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_discrete_hodge_split_verification.json.",
        "missing_mutation": "Mutation: Extend the statement mutants in tests/test_discrete_hodge_split_mutations.py with mutants of the main theorems no mutant touches."
    },
    "DER-200": {
        "soundness": "Verified across 70 Lean theorems in WitnessedDifference.ChshRepairFloor under propext and Quot.sound, no Classical.choice (axiom tally {\"{propext}\": 5, \"{}\": 7, \"{Quot.sound, propext}\": 58}). Main statements: mixture_bound, score_lipschitz, repair_floor, uncertain_floor, uncertainty_excludes, signed_negativity_floor, fine_forward, local_iff_stochastic. Independent adversarial review of the slice (hypothesis deletion, vacuity, statement against docstring, mutants, axioms); its findings were fixed in the slice or recorded in research/integration/legacy_2026-11-10/WAVEC_REPORT.md.",
        "prose_vs_code": "Node statement follows the module docstring; restatements against the legacy sources (LGGR@0b026fa, PFP@8050c66, CW@15df75f) are listed in the docstring and in the wave report.",
        "boundaries_assumptions": "Admissions: S0_lean_core_host. Chosen carriers and supplied fixtures as named in the module docstring.",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of WitnessedDifference.ChshRepairFloor; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting TFQ-0690, TFQ-0667 to DER-200.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_chsh_repair_floor_verification.json.",
        "missing_mutation": "Mutation: Extend the statement mutants in tests/test_chsh_repair_floor_mutations.py with mutants of the main theorems no mutant touches."
    },
    "DER-201": {
        "soundness": "Verified across 85 Lean theorems in WitnessedDifference.ContextualFractionCertificates under propext and Quot.sound, no Classical.choice (axiom tally {\"{propext}\": 20, \"{Quot.sound, propext}\": 57, \"{}\": 8}). Main statements: l1_needs_normalisation, l1_needs_dual_bound, l1_needs_dual_columns, forged_five_packing_infeasible, forged_five_dual_fails_range, forged_five_cover_fails, forged_pr_offset_fails, pr_box_signed_exact. Independent adversarial review of the slice (hypothesis deletion, vacuity, statement against docstring, mutants, axioms); its findings were fixed in the slice or recorded in research/integration/legacy_2026-11-10/WAVEC_REPORT.md.",
        "prose_vs_code": "Node statement follows the module docstring; restatements against the legacy sources (LGGR@0b026fa, PFP@8050c66, CW@15df75f) are listed in the docstring and in the wave report.",
        "boundaries_assumptions": "Admissions: S0_lean_core_host. Chosen carriers and supplied fixtures as named in the module docstring.",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of WitnessedDifference.ContextualFractionCertificates; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting DER-164, TFQ-0667 to DER-201.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_contextual_fraction_certificates_verification.json.",
        "missing_mutation": "Mutation: Extend the statement mutants in tests/test_contextual_fraction_certificates_mutations.py with mutants of the main theorems no mutant touches."
    },
    "DER-202": {
        "soundness": "Verified across 61 Lean theorems in ProjectionObstruction.DualWitness.LinearCertificates under propext and Quot.sound, no Classical.choice (axiom tally {\"{Quot.sound, propext}\": 37, \"{propext}\": 24}). Main statements: ray_feasible_needs_x_nonneg, ray_feasible_needs_primal, ray_feasible_needs_d_nonneg, ray_feasible_needs_Ad_nonpos, ray_unbounded_needs_x_nonneg, ray_unbounded_needs_primal, farkas_free_needs_negative_value, farkas_free_needs_annihilation. Independent adversarial review of the slice (hypothesis deletion, vacuity, statement against docstring, mutants, axioms); its findings were fixed in the slice or recorded in research/integration/legacy_2026-11-10/WAVEC_REPORT.md.",
        "prose_vs_code": "Node statement follows the module docstring; restatements against the legacy sources (LGGR@0b026fa, PFP@8050c66, CW@15df75f) are listed in the docstring and in the wave report.",
        "boundaries_assumptions": "Admissions: S0_lean_core_host. Chosen carriers and supplied fixtures as named in the module docstring.",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of ProjectionObstruction.DualWitness.LinearCertificates; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting TFQ-0667 to DER-202.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/po_dual_witness_linear_certificates_verification.json.",
        "missing_mutation": "Mutation: Extend the statement mutants in tests/test_linear_certificates_mutations.py with mutants of the main theorems no mutant touches."
    },
    "DER-203": {
        "soundness": "Verified across 50 Lean theorems in ProjectionObstruction.DualWitness.CombinatorialCertificates under propext and Quot.sound, no Classical.choice (axiom tally {\"{Quot.sound, propext}\": 24, \"{propext}\": 25, \"{}\": 1}). Main statements: flow_le_cut_needs_source_node, potentials_needs_dual, potentials_needs_range, potentials_needs_allowed, potentials_needs_injective, hall_needs_nodup, hall_needs_rows_in_range, hall_needs_strict. Independent adversarial review of the slice (hypothesis deletion, vacuity, statement against docstring, mutants, axioms); its findings were fixed in the slice or recorded in research/integration/legacy_2026-11-10/WAVEC_REPORT.md.",
        "prose_vs_code": "Node statement follows the module docstring; restatements against the legacy sources (LGGR@0b026fa, PFP@8050c66, CW@15df75f) are listed in the docstring and in the wave report.",
        "boundaries_assumptions": "Admissions: S0_lean_core_host. Chosen carriers and supplied fixtures as named in the module docstring.",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of ProjectionObstruction.DualWitness.CombinatorialCertificates; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting TFQ-0667, DER-202 to DER-203.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/po_dual_witness_combinatorial_certificates_verification.json.",
        "missing_mutation": "Mutation: Extend the statement mutants in tests/test_combinatorial_certificates_mutations.py with mutants of the main theorems no mutant touches."
    },
    "DER-204": {
        "soundness": "Verified across 29 Lean theorems in WitnessedDifference.TorsionPairingCertificate under propext and Quot.sound, no Classical.choice (axiom tally {\"{}\": 3, \"{Quot.sound, propext}\": 15, \"{propext}\": 11}). Main statements: not_int_coboundary_of_mod_certificate, pairing_coboundary_eq, pairing_mod_invariant, not_int_boundary_of_mod_certificate, rp2_odd_total_not_int_coboundary, rp2_int_coboundary_iff_even. Independent adversarial review of the slice (hypothesis deletion, vacuity, statement against docstring, mutants, axioms); its findings were fixed in the slice or recorded in research/integration/legacy_2026-11-10/WAVEC_REPORT.md.",
        "prose_vs_code": "Node statement follows the module docstring; restatements against the legacy sources (LGGR@0b026fa, PFP@8050c66, CW@15df75f) are listed in the docstring and in the wave report.",
        "boundaries_assumptions": "Admissions: S0_lean_core_host. Chosen carriers and supplied fixtures as named in the module docstring.",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of WitnessedDifference.TorsionPairingCertificate; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting TFQ-0549 to DER-204.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_torsion_pairing_certificate_verification.json.",
        "missing_mutation": "Mutation: Extend the statement mutants in tests/test_torsion_pairing_certificate_mutations.py with mutants of the main theorems no mutant touches."
    },
    "DER-205": {
        "soundness": "Verified across 35 Lean theorems in WitnessedDifference.ToricCodeSmallSurfaces under propext and Quot.sound, no Classical.choice (axiom tally {\"{Quot.sound, propext}\": 8, \"{propext}\": 22, \"{}\": 5}). Main statements: star_column_xor_false, flux_sector_empty_of_odd, gauss_sector_empty_of_odd_charge, rp2_six_vertex_ranks, klein_ranks, rp2_six_vertex_logicals, rp2_single_flux_obstruction, sector_formula_k4. Independent adversarial review of the slice (hypothesis deletion, vacuity, statement against docstring, mutants, axioms); its findings were fixed in the slice or recorded in research/integration/legacy_2026-11-10/WAVEC_REPORT.md.",
        "prose_vs_code": "Node statement follows the module docstring; restatements against the legacy sources (LGGR@0b026fa, PFP@8050c66, CW@15df75f) are listed in the docstring and in the wave report.",
        "boundaries_assumptions": "Admissions: S0_lean_core_host. Chosen carriers and supplied fixtures as named in the module docstring.",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of WitnessedDifference.ToricCodeSmallSurfaces; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting TFQ-0622, TFQ-0549, DER-161, DER-116, DER-204 to DER-205.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_toric_code_small_surfaces_verification.json.",
        "missing_mutation": "Mutation: Extend the statement mutants in tests/test_toric_code_small_surfaces_mutations.py with mutants of the main theorems no mutant touches."
    },
    "DER-206": {
        "soundness": "Verified across 27 Lean theorems in WitnessedDifference.Z2Associator under propext and Quot.sound, no Classical.choice (axiom tally {\"{Quot.sound}\": 13, \"{}\": 14}). Main statements: xyz_shift_not_coboundary, own_neg_not_coherent, mut_not_coherent, own_neg_not_coboundary, own_neg_dichotomy_fails, xor_five_needs_hyps, coherent_add_needs_hyps, zero_is_coboundary. Independent adversarial review of the slice (hypothesis deletion, vacuity, statement against docstring, mutants, axioms); its findings were fixed in the slice or recorded in research/integration/legacy_2026-11-10/WAVEC_REPORT.md.",
        "prose_vs_code": "Node statement follows the module docstring; restatements against the legacy sources (LGGR@0b026fa, PFP@8050c66, CW@15df75f) are listed in the docstring and in the wave report.",
        "boundaries_assumptions": "Admissions: S0_lean_core_host. Chosen carriers and supplied fixtures as named in the module docstring.",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of WitnessedDifference.Z2Associator; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting OWE-01 to DER-206.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_z2_associator_verification.json.",
        "missing_mutation": "Mutation: Extend the statement mutants in tests/test_z2_associator_mutations.py with mutants of the main theorems no mutant touches."
    },
    "DER-207": {
        "soundness": "Verified across 53 Lean theorems in WitnessedDifference.ForwardDifferenceCertificates under propext and Quot.sound, no Classical.choice (axiom tally {\"{Quot.sound, propext}\": 53}). Main statements: nonneg_from_needs_const, nonneg_from_needs_start, pos_from_needs_strict_start, rated_limit_needs_positive_start, rated_limit_needs_positive_den, eval_reverse_needs_nonzero, halving_identity, halving_identity_fails_at_zero. Independent adversarial review of the slice (hypothesis deletion, vacuity, statement against docstring, mutants, axioms); its findings were fixed in the slice or recorded in research/integration/legacy_2026-11-10/WAVEC_REPORT.md.",
        "prose_vs_code": "Node statement follows the module docstring; restatements against the legacy sources (LGGR@0b026fa, PFP@8050c66, CW@15df75f) are listed in the docstring and in the wave report.",
        "boundaries_assumptions": "Admissions: S0_lean_core_host. Chosen carriers and supplied fixtures as named in the module docstring.",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of WitnessedDifference.ForwardDifferenceCertificates; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting TFQ-0617 to DER-207.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_forward_difference_certificates_verification.json.",
        "missing_mutation": "Mutation: Extend the statement mutants in tests/test_forward_difference_certificates_mutations.py with mutants of the main theorems no mutant touches."
    },
    "DER-208": {
        "soundness": "Verified across 31 Lean theorems in WitnessedDifference.PrefixEndpointAdmissibility under propext and Quot.sound, no Classical.choice (axiom tally {\"{}\": 22, \"{Quot.sound, propext}\": 9}). Main statements: prefix_implies_endpoint, endpoint_not_implies_prefix, prefixBounded_iff_every_prefix_endpoint, prefix_breach_persists, steps_endpoint_bound, steps_endpoint_bound_attained, unsigned_report_not_fiber_constant, signed_report_fiber_constant. Independent adversarial review of the slice (hypothesis deletion, vacuity, statement against docstring, mutants, axioms); its findings were fixed in the slice or recorded in research/integration/legacy_2026-11-10/WAVEC_REPORT.md.",
        "prose_vs_code": "Node statement follows the module docstring; restatements against the legacy sources (LGGR@0b026fa, PFP@8050c66, CW@15df75f) are listed in the docstring and in the wave report.",
        "boundaries_assumptions": "Admissions: S0_lean_core_host. Chosen carriers and supplied fixtures as named in the module docstring.",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of WitnessedDifference.PrefixEndpointAdmissibility; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting TFQ-0660 to DER-208.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_prefix_endpoint_admissibility_verification.json.",
        "missing_mutation": "Mutation: Extend the statement mutants in tests/test_prefix_endpoint_admissibility_mutations.py with mutants of the main theorems no mutant touches."
    },
    "DER-209": {
        "soundness": "Verified across 38 Lean theorems in SideRecordMinimum under propext and Quot.sound, no Classical.choice (axiom tally {\"{propext}\": 12, \"{Quot.sound, propext}\": 26}). Main statements: side_record_iff, side_record_lower_bound, side_record_attained, side_bits_iff, side_record_min, clog2_le_iff, code_count_le_of_decoder, code_count_le_of_fibreConstant. Independent adversarial review of the slice (hypothesis deletion, vacuity, statement against docstring, mutants, axioms); its findings were fixed in the slice or recorded in research/integration/legacy_2026-11-10/WAVEC_REPORT.md.",
        "prose_vs_code": "Node statement follows the module docstring; restatements against the legacy sources (LGGR@0b026fa, PFP@8050c66, CW@15df75f) are listed in the docstring and in the wave report.",
        "boundaries_assumptions": "Admissions: S0_lean_core_host. Chosen carriers and supplied fixtures as named in the module docstring.",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of SideRecordMinimum; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting DER-26, DER-184, DER-11 to DER-209.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/side_record_minimum_verification.json.",
        "missing_mutation": "Mutation: Extend the statement mutants in tests/test_side_record_minimum_mutations.py with mutants of the main theorems no mutant touches."
    },
    "DER-210": {
        "soundness": "Verified across 38 Lean theorems in Computation.SeparatedWordsStateBound under propext and Quot.sound, no Classical.choice (axiom tally {\"{}\": 2, \"{propext}\": 28, \"{Quot.sound, propext}\": 8}). Main statements: third_separators, third_pairwise, third_minimum, third_no_seven_state, state_bound_needs_recognition, state_bound_needs_separation, state_bound_needs_code_injective, residual_needs_recognition. Independent adversarial review of the slice (hypothesis deletion, vacuity, statement against docstring, mutants, axioms); its findings were fixed in the slice or recorded in research/integration/legacy_2026-11-10/WAVEC_REPORT.md.",
        "prose_vs_code": "Node statement follows the module docstring; restatements against the legacy sources (LGGR@0b026fa, PFP@8050c66, CW@15df75f) are listed in the docstring and in the wave report.",
        "boundaries_assumptions": "Admissions: S0_lean_core_host. Chosen carriers and supplied fixtures as named in the module docstring.",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of Computation.SeparatedWordsStateBound; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting DER-39, TFQ-0553 to DER-210.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/computation_separated_words_state_bound_verification.json.",
        "missing_mutation": "Mutation: Extend the statement mutants in tests/test_separated_words_state_bound_mutations.py with mutants of the main theorems no mutant touches."
    },
    "DER-211": {
        "soundness": "Verified across 48 Lean theorems in Computation.SortingNetworkObstructions under propext and Quot.sound, no Classical.choice (axiom tally {\"{Quot.sound}\": 2, \"{}\": 8, \"{Quot.sound, propext}\": 37, \"{propext}\": 1}). Main statements: adjacent_necessary, adjInput_fixed, mirror_sorts, mirror_oriented, mirror_mirror, checkOn_sound, checkOn_complete, none_of_length_four. Independent adversarial review of the slice (hypothesis deletion, vacuity, statement against docstring, mutants, axioms); its findings were fixed in the slice or recorded in research/integration/legacy_2026-11-10/WAVEC_REPORT.md.",
        "prose_vs_code": "Node statement follows the module docstring; restatements against the legacy sources (LGGR@0b026fa, PFP@8050c66, CW@15df75f) are listed in the docstring and in the wave report.",
        "boundaries_assumptions": "Admissions: S0_lean_core_host. Chosen carriers and supplied fixtures as named in the module docstring.",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of Computation.SortingNetworkObstructions; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting OWE-01 to DER-211.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/computation_sorting_network_obstructions_verification.json.",
        "missing_mutation": "Mutation: Extend the statement mutants in tests/test_sorting_network_obstructions_mutations.py with mutants of the main theorems no mutant touches."
    },
    "DER-212": {
        "soundness": "Verified across 41 Lean theorems in WitnessedDifference.MinkowskiRepair under propext and Quot.sound, no Classical.choice (axiom tally {\"{Quot.sound, propext}\": 37, \"{propext}\": 1, \"{}\": 3}). Main statements: diag_l1_ge, diag_l1_iff, diag_l2_ge, diag_l2_iff, diag_linf_ge, diag_linf_iff, diag_attained, diag_zero_l1_iff. Independent adversarial review of the slice (hypothesis deletion, vacuity, statement against docstring, mutants, axioms); its findings were fixed in the slice or recorded in research/integration/legacy_2026-11-10/WAVEC_REPORT.md.",
        "prose_vs_code": "Node statement follows the module docstring; restatements against the legacy sources (LGGR@0b026fa, PFP@8050c66, CW@15df75f) are listed in the docstring and in the wave report.",
        "boundaries_assumptions": "Admissions: S0_lean_core_host, S5_additive_cost_target. Chosen carriers and supplied fixtures as named in the module docstring.",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of WitnessedDifference.MinkowskiRepair; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting DER-114 to DER-212.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_minkowski_repair_verification.json.",
        "missing_mutation": "Mutation: Extend the statement mutants in tests/test_minkowski_repair_mutations.py with mutants of the main theorems no mutant touches."
    },
    "DER-213": {
        "soundness": "Verified across 50 Lean theorems in WitnessedDifference.AdjointProbing under propext and Quot.sound, no Classical.choice (axiom tally {\"{propext}\": 12, \"{Quot.sound, propext}\": 37, \"{}\": 1}). Main statements: fixture_probe_value, fixture_recovers, zero_step_probe_fails, fixture_queries_repeat, zero_oracle_recovers_zero, negative_entry_sum, mod_two_gram_kernel_fails, diagonal_subsample_fails. Independent adversarial review of the slice (hypothesis deletion, vacuity, statement against docstring, mutants, axioms); its findings were fixed in the slice or recorded in research/integration/legacy_2026-11-10/WAVEC_REPORT.md.",
        "prose_vs_code": "Node statement follows the module docstring; restatements against the legacy sources (LGGR@0b026fa, PFP@8050c66, CW@15df75f) are listed in the docstring and in the wave report.",
        "boundaries_assumptions": "Admissions: S0_lean_core_host. Chosen carriers and supplied fixtures as named in the module docstring.",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of WitnessedDifference.AdjointProbing; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting OWE-01 to DER-213.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_adjoint_probing_verification.json.",
        "missing_mutation": "Mutation: Extend the statement mutants in tests/test_adjoint_probing_mutations.py with mutants of the main theorems no mutant touches."
    },
    "DER-214": {
        "soundness": "Verified across 55 Lean theorems in WitnessedDifference.DetectorCarrierCollapse under propext and Quot.sound, no Classical.choice (axiom tally {\"{Quot.sound, propext}\": 41, \"{propext}\": 7, \"{}\": 7}). Main statements: peel_exact, forest_exact, e0_tree_exact, in_star_sink_exact, cyc_exact_iff, cyc_cancel_exact, cyc_single_not_exact, gtri_exact_iff_kernel. Independent adversarial review of the slice (hypothesis deletion, vacuity, statement against docstring, mutants, axioms); its findings were fixed in the slice or recorded in research/integration/legacy_2026-11-10/WAVEC_REPORT.md.",
        "prose_vs_code": "Node statement follows the module docstring; restatements against the legacy sources (LGGR@0b026fa, PFP@8050c66, CW@15df75f) are listed in the docstring and in the wave report.",
        "boundaries_assumptions": "Admissions: S0_lean_core_host. Chosen carriers and supplied fixtures as named in the module docstring.",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of WitnessedDifference.DetectorCarrierCollapse; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting TFQ-0639, TFQ-0692 to DER-214.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_detector_carrier_collapse_verification.json.",
        "missing_mutation": "Mutation: Extend the statement mutants in tests/test_detector_carrier_collapse_mutations.py with mutants of the main theorems no mutant touches."
    },
    "DER-215": {
        "soundness": "Verified across 27 Lean theorems in WitnessedDifference.ZeroObstructionWithoutFidelity under propext and Quot.sound, no Classical.choice (axiom tally {\"{Quot.sound, propext}\": 14, \"{}\": 13}). Main statements: fidelity_not_function_of_phi1, admission_needs_same_completeness, admission_needs_same_phi1, zero_fill_loses_fidelity, refusal_needs_incomplete, keeps_phi1_needs_fidelity, all_shared_keeps_phi1, all_shared_no_zero_repair. Independent adversarial review of the slice (hypothesis deletion, vacuity, statement against docstring, mutants, axioms); its findings were fixed in the slice or recorded in research/integration/legacy_2026-11-10/WAVEC_REPORT.md.",
        "prose_vs_code": "Node statement follows the module docstring; restatements against the legacy sources (LGGR@0b026fa, PFP@8050c66, CW@15df75f) are listed in the docstring and in the wave report.",
        "boundaries_assumptions": "Admissions: S0_lean_core_host, S5_additive_cost_target. Chosen carriers and supplied fixtures as named in the module docstring.",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of WitnessedDifference.ZeroObstructionWithoutFidelity; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting DER-51, DER-71 to DER-215.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_zero_obstruction_without_fidelity_verification.json.",
        "missing_mutation": "Mutation: Extend the statement mutants in tests/test_zero_obstruction_without_fidelity_mutations.py with mutants of the main theorems no mutant touches."
    },
    "DER-216": {
        "soundness": "Verified across 45 Lean theorems in WitnessedDifference.ForcedSignSlackness under propext and Quot.sound, no Classical.choice (axiom tally {\"{Quot.sound, propext}\": 34, \"{}\": 11}). Main statements: slack_eq, term_nonneg, slack_nonneg, term_zero_of_slack_zero, forced_sign_term, forced_sign, support_le_l1, dual_mass_at_least_one. Independent adversarial review of the slice (hypothesis deletion, vacuity, statement against docstring, mutants, axioms); its findings were fixed in the slice or recorded in research/integration/legacy_2026-11-10/WAVEC_REPORT.md.",
        "prose_vs_code": "Node statement follows the module docstring; restatements against the legacy sources (LGGR@0b026fa, PFP@8050c66, CW@15df75f) are listed in the docstring and in the wave report.",
        "boundaries_assumptions": "Admissions: S0_lean_core_host. Chosen carriers and supplied fixtures as named in the module docstring.",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of WitnessedDifference.ForcedSignSlackness; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting DER-51 to DER-216.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_forced_sign_slackness_verification.json.",
        "missing_mutation": "Mutation: Extend the statement mutants in tests/test_forced_sign_slackness_mutations.py with mutants of the main theorems no mutant touches."
    },
    "DER-217": {
        "soundness": "Verified across 41 Lean theorems in WitnessedDifference.HollowSphereDualities under propext and Quot.sound, no Classical.choice (axiom tally {\"{Quot.sound, propext}\": 34, \"{}\": 6, \"{propext}\": 1}). Main statements: hollow_pent_closed_iff_multiple_W, hollow_pent_l1_weak_duality, hollow_pent_l1_strong_duality, hollow_pent_lp_weak_duality, hollow_pent_dual_attained, hollow_pent_phi3_duality, hollow_pent_W_fixture, s4_d3_comp_d2_zero. Independent adversarial review of the slice (hypothesis deletion, vacuity, statement against docstring, mutants, axioms); its findings were fixed in the slice or recorded in research/integration/legacy_2026-11-10/WAVEC_REPORT.md.",
        "prose_vs_code": "Node statement follows the module docstring; restatements against the legacy sources (LGGR@0b026fa, PFP@8050c66, CW@15df75f) are listed in the docstring and in the wave report.",
        "boundaries_assumptions": "Admissions: S0_lean_core_host. Chosen carriers and supplied fixtures as named in the module docstring.",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of WitnessedDifference.HollowSphereDualities; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting DER-55 to DER-217.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_hollow_sphere_dualities_verification.json.",
        "missing_mutation": "Mutation: Extend the statement mutants in tests/test_hollow_sphere_dualities_mutations.py with mutants of the main theorems no mutant touches."
    },
    "DER-218": {
        "soundness": "Verified across 43 Lean theorems in WitnessedDifference.RationalRepairMinima under propext and Quot.sound, no Classical.choice (axiom tally {\"{Quot.sound, propext}\": 29, \"{propext}\": 10, \"{Quot.sound}\": 2, \"{}\": 2}). Main statements: scaled_lower_bound, scaled_rescale, annulus_rational_minimum, half_primal_attains, scaled_weak_duality, sys_scaled_rescale, rational_optimum_of_certificate, rational_optimum_unique. Independent adversarial review of the slice (hypothesis deletion, vacuity, statement against docstring, mutants, axioms); its findings were fixed in the slice or recorded in research/integration/legacy_2026-11-10/WAVEC_REPORT.md.",
        "prose_vs_code": "Node statement follows the module docstring; restatements against the legacy sources (LGGR@0b026fa, PFP@8050c66, CW@15df75f) are listed in the docstring and in the wave report.",
        "boundaries_assumptions": "Admissions: S0_lean_core_host. Chosen carriers and supplied fixtures as named in the module docstring.",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of WitnessedDifference.RationalRepairMinima; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting DER-159, DER-150, TFQ-0003, DER-115, DER-51 to DER-218.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_rational_repair_minima_verification.json.",
        "missing_mutation": "Mutation: Extend the statement mutants in tests/test_rational_repair_minima_mutations.py with mutants of the main theorems no mutant touches."
    },
    "DER-219": {
        "soundness": "Verified across 37 Lean theorems in WitnessedDifference.DecoderMinimax under propext and Quot.sound, no Classical.choice (axiom tally {\"{propext}\": 9, \"{}\": 9, \"{Quot.sound, propext}\": 19}). Main statements: bounds_attained, pair_le_maxWidth, maxWidth_witness, scaled_pair_floor, scaled_floor, decoder_floor, midpoint_worst, decoder_minimax. Independent adversarial review of the slice (hypothesis deletion, vacuity, statement against docstring, mutants, axioms); its findings were fixed in the slice or recorded in research/integration/legacy_2026-11-10/WAVEC_REPORT.md.",
        "prose_vs_code": "Node statement follows the module docstring; restatements against the legacy sources (LGGR@0b026fa, PFP@8050c66, CW@15df75f) are listed in the docstring and in the wave report.",
        "boundaries_assumptions": "Admissions: S0_lean_core_host. Chosen carriers and supplied fixtures as named in the module docstring.",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of WitnessedDifference.DecoderMinimax; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting DER-153, TFQ-0660 to DER-219.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_decoder_minimax_verification.json.",
        "missing_mutation": "Mutation: Extend the statement mutants in tests/test_decoder_minimax_mutations.py with mutants of the main theorems no mutant touches."
    }
}
_LGGR_PFP_CW_WAVE_C_ADV2 = {
    "DER-197": {
        "id": "DER-197",
        "code": "PO-CURVATURE-GROUP-PLAQUETTE-HOLONOMY-TORUS-SEAM",
        "layer": "3_FINITE_OBSTRUCTION_AND_GAUGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Plaquette Holonomy over a Group Record: Reversal, Basepoint Shift, Gauge Conjugation, and the Torus Seam Flat Exactly When the Seam Links Commute",
        "current_coverage": {
            "lean_theorems_count": 75,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_group_plaquette_holonomy_mutations.py"
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 4,
            "outgoing_edge_count": 0
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of GroupPlaquetteHolonomy in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement."
        ],
        "missing_integration_tests": [
            "Upstream integration tests from TFQ-0683, DER-133.",
            "Receipt integration tests on docs/po_curvature_group_plaquette_holonomy_verification.json.",
            "Admission integration tests for S0_lean_core_host."
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_group_plaquette_holonomy_mutations.py."
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of GroupPlaquetteHolonomy.",
            "Lean theorem removal tests on ProjectionObstruction.Curvature.GroupPlaquetteHolonomy.",
            "Fixture table perturbation tests."
        ]
    },
    "DER-198": {
        "id": "DER-198",
        "code": "PFP-WALK-TRANSPORT-COVARIANCE-ONE-END-REFUSAL",
        "layer": "3_FINITE_OBSTRUCTION_AND_GAUGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Walk Transport Covariance under a Change of Labels at Every Object, with a One-End Change Refused on a Three-Label Triangle",
        "current_coverage": {
            "lean_theorems_count": 21,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_walk_transport_covariance_mutations.py"
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 5,
            "outgoing_edge_count": 0
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of WalkTransportCovariance in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement."
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-132.",
            "Receipt integration tests on docs/wdp_walk_transport_covariance_verification.json.",
            "Admission integration tests for S0_lean_core_host."
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_walk_transport_covariance_mutations.py."
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of WalkTransportCovariance.",
            "Lean theorem removal tests on WitnessedDifference.WalkTransportCovariance.",
            "Fixture table perturbation tests."
        ]
    },
    "DER-199": {
        "id": "DER-199",
        "code": "WDP-DISCRETE-HODGE-SPLIT",
        "layer": "4_LOCAL_GLOBAL_AND_L1_GEOMETRY",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Discrete Hodge Split on Finite 2-Complexes over Int: Adjointness, Pairwise Orthogonality and Uniqueness of d0 p, h, d1^T q; Filled-Triangle Laplacian 3 id; Two-Hole Split with a Rank Certificate for b1 = 2",
        "current_coverage": {
            "lean_theorems_count": 70,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_discrete_hodge_split_mutations.py"
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 7,
            "outgoing_edge_count": 0
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of DiscreteHodgeSplit in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement."
        ],
        "missing_integration_tests": [
            "Upstream integration tests from OWE-01.",
            "Receipt integration tests on docs/wdp_discrete_hodge_split_verification.json.",
            "Admission integration tests for S0_lean_core_host, M1_carrier_multiplicity."
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_discrete_hodge_split_mutations.py."
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of DiscreteHodgeSplit.",
            "Lean theorem removal tests on WitnessedDifference.DiscreteHodgeSplit.",
            "Fixture table perturbation tests."
        ]
    },
    "DER-200": {
        "id": "DER-200",
        "code": "CW-CHSH-REPAIR-FLOOR-TV-UNCERTAINTY-ISOTROPIC",
        "layer": "4_LOCAL_GLOBAL_AND_L1_GEOMETRY",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "CHSH Repair Floor over the Sixteen Local Assignments: |S|-2 <= 8 TV, Uncertainty Exclusion and the Matched Isotropic Minimum, on an Int Scale",
        "current_coverage": {
            "lean_theorems_count": 70,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_chsh_repair_floor_mutations.py"
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 6,
            "outgoing_edge_count": 0
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of ChshRepairFloor in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement."
        ],
        "missing_integration_tests": [
            "Upstream integration tests from TFQ-0690, TFQ-0667.",
            "Receipt integration tests on docs/wdp_chsh_repair_floor_verification.json.",
            "Admission integration tests for S0_lean_core_host."
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_chsh_repair_floor_mutations.py."
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of ChshRepairFloor.",
            "Lean theorem removal tests on WitnessedDifference.ChshRepairFloor.",
            "Fixture table perturbation tests."
        ]
    },
    "DER-201": {
        "id": "DER-201",
        "code": "CW-CF-PACKING-CERTIFICATES-AND-CONTEXTUAL-L1-DEFECT",
        "layer": "4_LOCAL_GLOBAL_AND_L1_GEOMETRY",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Contextual Fraction in Certificate Form: Signed Extensions Pack to Weight 1-(m-1)N, CF <= 7 N_min Tables and Contextual L1 Defect Certificates",
        "current_coverage": {
            "lean_theorems_count": 85,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_contextual_fraction_certificates_mutations.py"
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 6,
            "outgoing_edge_count": 0
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of ContextualFractionCertificates in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement."
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-164, TFQ-0667.",
            "Receipt integration tests on docs/wdp_contextual_fraction_certificates_verification.json.",
            "Admission integration tests for S0_lean_core_host."
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_contextual_fraction_certificates_mutations.py."
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of ContextualFractionCertificates.",
            "Lean theorem removal tests on WitnessedDifference.ContextualFractionCertificates.",
            "Fixture table perturbation tests."
        ]
    },
    "DER-202": {
        "id": "DER-202",
        "code": "PO-DUAL-WITNESS-INEQUALITY-LP-CERTIFICATES",
        "layer": "3_FINITE_OBSTRUCTION_AND_GAUGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Inequality-Form Linear Certificates over Int: Weak Duality, Zero-Gap Optimality, Farkas Infeasibility, Left-Null Refutation and Ray Unboundedness",
        "current_coverage": {
            "lean_theorems_count": 61,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_linear_certificates_mutations.py"
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 5,
            "outgoing_edge_count": 1
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of LinearCertificates in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement."
        ],
        "missing_integration_tests": [
            "Upstream integration tests from TFQ-0667.",
            "Receipt integration tests on docs/po_dual_witness_linear_certificates_verification.json.",
            "Admission integration tests for S0_lean_core_host."
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_linear_certificates_mutations.py."
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of LinearCertificates.",
            "Lean theorem removal tests on ProjectionObstruction.DualWitness.LinearCertificates.",
            "Fixture table perturbation tests."
        ]
    },
    "DER-203": {
        "id": "DER-203",
        "code": "PO-DUAL-WITNESS-FLOW-CUT-ASSIGNMENT-HALL-CERTIFICATES",
        "layer": "3_FINITE_OBSTRUCTION_AND_GAUGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Combinatorial Dual Certificates over Int: Flow Value at Most Every s-t Cut, Zero-Gap Assignment Potentials, Hall Violator",
        "current_coverage": {
            "lean_theorems_count": 50,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_combinatorial_certificates_mutations.py"
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 4,
            "outgoing_edge_count": 0
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of CombinatorialCertificates in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement."
        ],
        "missing_integration_tests": [
            "Upstream integration tests from TFQ-0667, DER-202.",
            "Receipt integration tests on docs/po_dual_witness_combinatorial_certificates_verification.json.",
            "Admission integration tests for S0_lean_core_host."
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_combinatorial_certificates_mutations.py."
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of CombinatorialCertificates.",
            "Lean theorem removal tests on ProjectionObstruction.DualWitness.CombinatorialCertificates.",
            "Fixture table perturbation tests."
        ]
    },
    "DER-204": {
        "id": "DER-204",
        "code": "WDP-TORSION-PAIRING-CERTIFICATE",
        "layer": "3_FINITE_OBSTRUCTION_AND_GAUGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Mod-m Torsion Pairing Certificates on Integer Incidence Tables, with the RP^2 Cokernel Z/2",
        "current_coverage": {
            "lean_theorems_count": 29,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_torsion_pairing_certificate_mutations.py",
                "scripts/check_cycle_balance_phi1.py"
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 3,
            "outgoing_edge_count": 1
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of TorsionPairingCertificate in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement."
        ],
        "missing_integration_tests": [
            "Upstream integration tests from TFQ-0549.",
            "Receipt integration tests on docs/wdp_torsion_pairing_certificate_verification.json.",
            "Admission integration tests for S0_lean_core_host."
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_torsion_pairing_certificate_mutations.py."
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of TorsionPairingCertificate.",
            "Lean theorem removal tests on WitnessedDifference.TorsionPairingCertificate.",
            "Fixture table perturbation tests."
        ]
    },
    "DER-205": {
        "id": "DER-205",
        "code": "WDP-TORIC-CODE-SMALL-SURFACES",
        "layer": "3_FINITE_OBSTRUCTION_AND_GAUGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Z2 Toric Code on Small Cell Surfaces (k = 0, 2, 1, 1, 2) and Gauss-Law Sector Counts on Small Connected Graphs",
        "current_coverage": {
            "lean_theorems_count": 35,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_toric_code_small_surfaces_mutations.py"
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 8,
            "outgoing_edge_count": 1
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of ToricCodeSmallSurfaces in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement."
        ],
        "missing_integration_tests": [
            "Upstream integration tests from TFQ-0622, TFQ-0549, DER-161, DER-116, DER-204.",
            "Receipt integration tests on docs/wdp_toric_code_small_surfaces_verification.json.",
            "Admission integration tests for S0_lean_core_host."
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_toric_code_small_surfaces_mutations.py."
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of ToricCodeSmallSurfaces.",
            "Lean theorem removal tests on WitnessedDifference.ToricCodeSmallSurfaces.",
            "Fixture table perturbation tests."
        ]
    },
    "DER-206": {
        "id": "DER-206",
        "code": "WDP-Z2-COHERENT-NONTRIVIAL-ASSOCIATOR",
        "layer": "3_FINITE_OBSTRUCTION_AND_GAUGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Coherent Non-Trivial Associator over Z/2: the Table xyz Satisfies the Five-Term Coherence and Is No Coboundary",
        "current_coverage": {
            "lean_theorems_count": 27,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_z2_associator_mutations.py"
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 2,
            "outgoing_edge_count": 0
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of Z2Associator in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement."
        ],
        "missing_integration_tests": [
            "Upstream integration tests from OWE-01.",
            "Receipt integration tests on docs/wdp_z2_associator_verification.json.",
            "Admission integration tests for S0_lean_core_host."
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_z2_associator_mutations.py."
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of Z2Associator.",
            "Lean theorem removal tests on WitnessedDifference.Z2Associator.",
            "Fixture table perturbation tests."
        ]
    },
    "DER-207": {
        "id": "DER-207",
        "code": "WDP-FORWARD-DIFFERENCE-RATE-CERTIFICATES",
        "layer": "6_WDP_CANONICAL_REPLAY_AND_BRIDGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Forward-Difference Certificates over the Rational Q: One Check at n0 Bounds Every n >= n0, the Halving Bound at Every Depth, and the Rate (n+2)/(3n) -> 1/3 with C = 2/3 for Every n >= 1",
        "current_coverage": {
            "lean_theorems_count": 53,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_forward_difference_certificates_mutations.py"
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 4,
            "outgoing_edge_count": 0
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of ForwardDifferenceCertificates in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement."
        ],
        "missing_integration_tests": [
            "Upstream integration tests from TFQ-0617.",
            "Receipt integration tests on docs/wdp_forward_difference_certificates_verification.json.",
            "Admission integration tests for S0_lean_core_host."
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_forward_difference_certificates_mutations.py."
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of ForwardDifferenceCertificates.",
            "Lean theorem removal tests on WitnessedDifference.ForwardDifferenceCertificates.",
            "Fixture table perturbation tests."
        ]
    },
    "DER-208": {
        "id": "DER-208",
        "code": "WDP-PREFIX-ENDPOINT-ADMISSIBILITY",
        "layer": "4_LOCAL_GLOBAL_AND_L1_GEOMETRY",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Prefix versus Endpoint Admissibility of Int Histories: Breach Persistence, Step and Unsigned-Report Collisions, Checkpoint and Chord-Drop Masking",
        "current_coverage": {
            "lean_theorems_count": 31,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_prefix_endpoint_admissibility_mutations.py"
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 6,
            "outgoing_edge_count": 0
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of PrefixEndpointAdmissibility in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement."
        ],
        "missing_integration_tests": [
            "Upstream integration tests from TFQ-0660.",
            "Receipt integration tests on docs/wdp_prefix_endpoint_admissibility_verification.json.",
            "Admission integration tests for S0_lean_core_host."
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_prefix_endpoint_admissibility_mutations.py."
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of PrefixEndpointAdmissibility.",
            "Lean theorem removal tests on WitnessedDifference.PrefixEndpointAdmissibility.",
            "Fixture table perturbation tests."
        ]
    },
    "DER-209": {
        "id": "DER-209",
        "code": "SIDE-RECORD-MINIMUM-AND-CODE-COUNT-MINIMUM",
        "layer": "3_POST_SEAL_SEPARATION_AND_RETENTION",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Side-Record Minimum: b Side Bits Recover the Profile iff Every Fibre Holds at Most 2^b Profiles; Task-Sufficient Code-Count Minimum (Codebook Cost Excluded)",
        "current_coverage": {
            "lean_theorems_count": 38,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_side_record_minimum_mutations.py"
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 6,
            "outgoing_edge_count": 0
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of SideRecordMinimum in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement."
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-26, DER-184, DER-11.",
            "Receipt integration tests on docs/side_record_minimum_verification.json.",
            "Admission integration tests for S0_lean_core_host."
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_side_record_minimum_mutations.py."
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of SideRecordMinimum.",
            "Lean theorem removal tests on SideRecordMinimum.",
            "Fixture table perturbation tests."
        ]
    },
    "DER-210": {
        "id": "DER-210",
        "code": "COMP-SEPARATED-WORDS-DFA-STATE-BOUND",
        "layer": "9_COMPUTATION_AND_COMPLEXITY",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Pairwise Separated Access Words Force a DFA State Lower Bound; (a|b)*abb Needs Exactly 4 States and Third-from-End Needs Exactly 8",
        "current_coverage": {
            "lean_theorems_count": 38,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_separated_words_state_bound_mutations.py"
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 3,
            "outgoing_edge_count": 0
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of SeparatedWordsStateBound in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement."
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-39, TFQ-0553.",
            "Receipt integration tests on docs/computation_separated_words_state_bound_verification.json.",
            "Admission integration tests for S0_lean_core_host."
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_separated_words_state_bound_mutations.py."
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of SeparatedWordsStateBound.",
            "Lean theorem removal tests on Computation.SeparatedWordsStateBound.",
            "Fixture table perturbation tests."
        ]
    },
    "DER-211": {
        "id": "DER-211",
        "code": "COMP-SORTING-NETWORK-OBSTRUCTIONS",
        "layer": "9_COMPUTATION_AND_COMPLEXITY",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Sorting-Network Obstructions: Every Oriented 0-1 Sorter Contains Each Adjacent Comparator, Mirror Closure, Five Comparators Are the Minimum on Four Channels, and the Zero-One Principle",
        "current_coverage": {
            "lean_theorems_count": 48,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_sorting_network_obstructions_mutations.py"
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 2,
            "outgoing_edge_count": 0
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of SortingNetworkObstructions in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement."
        ],
        "missing_integration_tests": [
            "Upstream integration tests from OWE-01.",
            "Receipt integration tests on docs/computation_sorting_network_obstructions_verification.json.",
            "Admission integration tests for S0_lean_core_host."
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_sorting_network_obstructions_mutations.py."
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of SortingNetworkObstructions.",
            "Lean theorem removal tests on Computation.SortingNetworkObstructions.",
            "Fixture table perturbation tests."
        ]
    },
    "DER-212": {
        "id": "DER-212",
        "code": "LGGR-MINKOWSKI-REPAIR-DIAGONAL-AND-SKEW-LINES",
        "layer": "4_LOCAL_GLOBAL_AND_L1_GEOMETRY",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Minkowski Repair on the Diagonal and Skew Lines: Exact l1, Squared l2 and linf Minima with Attainment Sets, and the (1, -1) Repair Mass 2 (Rational Data, Cleared Denominators)",
        "current_coverage": {
            "lean_theorems_count": 41,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_minkowski_repair_mutations.py"
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 6,
            "outgoing_edge_count": 0
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of MinkowskiRepair in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement."
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-114.",
            "Receipt integration tests on docs/wdp_minkowski_repair_verification.json.",
            "Admission integration tests for S0_lean_core_host, S5_additive_cost_target."
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_minkowski_repair_mutations.py."
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of MinkowskiRepair.",
            "Lean theorem removal tests on WitnessedDifference.MinkowskiRepair.",
            "Fixture table perturbation tests."
        ]
    },
    "DER-213": {
        "id": "DER-213",
        "code": "LGGR-EXACT-ADJOINT-PROBING-GRAM-KERNEL-SIGN-CUBE",
        "layer": "6_WDP_CANONICAL_REPLAY_AND_BRIDGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Exact Adjoint Probing on Integer Matrices: Gram Kernel Equals Observation Kernel, Centred Directional Probe, and Full Sign-Cube Recovery from at Most 2^c Distinct Energy Queries (2^(c+1) Listed)",
        "current_coverage": {
            "lean_theorems_count": 50,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_adjoint_probing_mutations.py"
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 4,
            "outgoing_edge_count": 0
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of AdjointProbing in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement."
        ],
        "missing_integration_tests": [
            "Upstream integration tests from OWE-01.",
            "Receipt integration tests on docs/wdp_adjoint_probing_verification.json.",
            "Admission integration tests for S0_lean_core_host."
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_adjoint_probing_mutations.py."
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of AdjointProbing.",
            "Lean theorem removal tests on WitnessedDifference.AdjointProbing.",
            "Fixture table perturbation tests."
        ]
    },
    "DER-214": {
        "id": "DER-214",
        "code": "WDP-DETECTOR-CARRIER-COLLAPSE-FOREST-DIGON-HOLONOMY-BASIS",
        "layer": "3_FINITE_OBSTRUCTION_AND_GAUGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Detector Carrier Collapse: Peeling-Order (Forest) Cochains Are Exact, Sink In-Stars Are Coboundaries, Triangle and Digon Countermodels, and Basis-Dependent Holonomy Sums on K4",
        "current_coverage": {
            "lean_theorems_count": 55,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_detector_carrier_collapse_mutations.py"
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 12,
            "outgoing_edge_count": 0
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of DetectorCarrierCollapse in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement."
        ],
        "missing_integration_tests": [
            "Upstream integration tests from TFQ-0639, TFQ-0692.",
            "Receipt integration tests on docs/wdp_detector_carrier_collapse_verification.json.",
            "Admission integration tests for S0_lean_core_host."
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_detector_carrier_collapse_mutations.py."
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of DetectorCarrierCollapse.",
            "Lean theorem removal tests on WitnessedDifference.DetectorCarrierCollapse.",
            "Fixture table perturbation tests."
        ]
    },
    "DER-215": {
        "id": "DER-215",
        "code": "WDP-ZERO-OBSTRUCTION-WITHOUT-SHARED-EDGE-FIDELITY",
        "layer": "4_LOCAL_GLOBAL_AND_L1_GEOMETRY",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Zero Obstruction Without Proposal Fidelity on a Triangle: Phi1 Is the Minimum l1 Residual, Admission Reads Only Completeness and Phi1, an Admitted Zero Repair Can Break Declared Shared Edges, a Faithful Zero Repair Exists, an Incomplete Proposal Is Refused",
        "current_coverage": {
            "lean_theorems_count": 27,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_zero_obstruction_without_fidelity_mutations.py"
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 5,
            "outgoing_edge_count": 0
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of ZeroObstructionWithoutFidelity in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement."
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-51, DER-71.",
            "Receipt integration tests on docs/wdp_zero_obstruction_without_fidelity_verification.json.",
            "Admission integration tests for S0_lean_core_host, S5_additive_cost_target."
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_zero_obstruction_without_fidelity_mutations.py."
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of ZeroObstructionWithoutFidelity.",
            "Lean theorem removal tests on WitnessedDifference.ZeroObstructionWithoutFidelity.",
            "Fixture table perturbation tests."
        ]
    },
    "DER-216": {
        "id": "DER-216",
        "code": "WDP-L1-DUAL-WITNESS-FORCED-SIGN-SLACKNESS",
        "layer": "4_LOCAL_GLOBAL_AND_L1_GEOMETRY",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Complementary Slackness for L1 Dual Witnesses: Termwise Zero Slack, Forced Sign phi = sgn h on the Support, Mass at Least One, Integer Cauchy Gap and Equal-Norm Trace Gap Identity",
        "current_coverage": {
            "lean_theorems_count": 45,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_forced_sign_slackness_mutations.py"
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 5,
            "outgoing_edge_count": 0
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of ForcedSignSlackness in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement."
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-51.",
            "Receipt integration tests on docs/wdp_forced_sign_slackness_verification.json.",
            "Admission integration tests for S0_lean_core_host."
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_forced_sign_slackness_mutations.py."
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of ForcedSignSlackness.",
            "Lean theorem removal tests on WitnessedDifference.ForcedSignSlackness.",
            "Fixture table perturbation tests."
        ]
    },
    "DER-217": {
        "id": "DER-217",
        "code": "WDP-HOLLOW-SPHERE-L1-DUALITIES-S3-S4-TWO-CAVITY",
        "layer": "4_LOCAL_GLOBAL_AND_L1_GEOMETRY",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Hollow-Sphere L1 Dualities One and Two Degrees Up: Phi3 = |<H, W>| on the Boundary of Delta^4, the Degree-4 Chain Law and Phi4 = |<G, v*>| on the Boundary of Delta^5, and the Two-Cavity Cancelling-Flux Obstruction",
        "current_coverage": {
            "lean_theorems_count": 41,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_hollow_sphere_dualities_mutations.py"
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 2,
            "outgoing_edge_count": 1
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of HollowSphereDualities in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement."
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-55.",
            "Receipt integration tests on docs/wdp_hollow_sphere_dualities_verification.json.",
            "Admission integration tests for S0_lean_core_host."
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_hollow_sphere_dualities_mutations.py."
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of HollowSphereDualities.",
            "Lean theorem removal tests on WitnessedDifference.HollowSphereDualities.",
            "Fixture table perturbation tests."
        ]
    },
    "DER-218": {
        "id": "DER-218",
        "code": "WDP-RATIONAL-REPAIR-MINIMA-BY-SCALING",
        "layer": "3_FINITE_OBSTRUCTION_AND_GAUGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Rational Forms of the Annulus and Dual-Witness Repair Minima by Scaling: Equal Minima, and the Integrality Minimum Dropping from 1 to 0",
        "current_coverage": {
            "lean_theorems_count": 43,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_rational_repair_minima_mutations.py"
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 7,
            "outgoing_edge_count": 0
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of RationalRepairMinima in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement."
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-159, DER-150, TFQ-0003, DER-115, DER-51.",
            "Receipt integration tests on docs/wdp_rational_repair_minima_verification.json.",
            "Admission integration tests for S0_lean_core_host."
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_rational_repair_minima_mutations.py."
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of RationalRepairMinima.",
            "Lean theorem removal tests on WitnessedDifference.RationalRepairMinima.",
            "Fixture table perturbation tests."
        ]
    },
    "DER-219": {
        "id": "DER-219",
        "code": "CW-DECODER-MINIMAX-HALF-MAX-FIBRE-WIDTH",
        "layer": "3_FINITE_OBSTRUCTION_AND_GAUGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Decoder Minimax on a Finite History Set: Half the Maximal Fibre Width, Attained by the Midpoint Decoder",
        "current_coverage": {
            "lean_theorems_count": 37,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_decoder_minimax_mutations.py"
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 3,
            "outgoing_edge_count": 0
        },
        "missing_unit_tests": [
            "Unit tests re-computing the decided fixtures of DecoderMinimax in Python.",
            "Boundary unit tests at the smallest carrier each hypothesis allows.",
            "Property unit tests on random finite instances of the main statement."
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-153, TFQ-0660.",
            "Receipt integration tests on docs/wdp_decoder_minimax_verification.json.",
            "Admission integration tests for S0_lean_core_host."
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_decoder_minimax_mutations.py."
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorem of DecoderMinimax.",
            "Lean theorem removal tests on WitnessedDifference.DecoderMinimax.",
            "Fixture table perturbation tests."
        ]
    }
}
ADV1_WDP_CRITIQUES.update(_LGGR_PFP_CW_WAVE_C_ADV1)
ADV2_WDP_NODES.update(_LGGR_PFP_CW_WAVE_C_ADV2)


# Wave T1 of the TFQM and PFP Rust integration (2026-11-11): seven nodes.
_TFQM_PFPRUST_T1_ADV1 = {
    "DER-250": {
        "soundness": "Verified across 64 Lean theorems in WitnessedDifference.PrimitivePassage under propext and Quot.sound, no Classical.choice (axiom tally {\"{Quot.sound, propext}\": 64}). Main statements: gate_zero_independent, gate_declared_independent, gate_protection_independent, gate_retention_independent, obs_gates_not_both_false, obst_requires_observation, retention_gate_entailed_on_reachable, gate_protection_independent_reachable, extension_always_available, repair_exhausted, two_rule, extension_resolves, step_of_disabled. Vulnerability: obstP_factors is close to definitional; the four-way reading rests on the independence theorems, and gate 1 independence holds only over arbitrary PState values, not reachable ones.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: extension_always_available, two_rule and nextFamilyP_* drop the redundant hypothesis (i, j) in prot (it follows from obstruction); extension_resolves drops s.obs = some cols (it follows from colOk); retention_requires_assertion, proposal_not_execution and budget_gates_execution drop s.halted = false (not needed); the transport into PrimitiveCore candidate A is restated as Irrefl of the asserted relation (asserted_irrefl); its designated-pair conjunct restated its own membership hypothesis and is dropped; the archive two_rule follows from the extension side alone, so here its second branch carries same-level exhaustion (repair_exhausted); the reachable-state dependence of gate 1 on gate 2 is new and limits the legacy independence reading.",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host; M3_step_history_dynamics; S1_off_diagonal_pair_witness (wfPair); list carrier with Nat positions and Option observation; declared none => false obstruction policy; declared none => true gate 4 convention; disabled events as inert identities (the TFQM carrier sends them to a sink instead, so quotients differ); DecidableEq on Nat, pairs, lists. Not carried or left open: definitional archive lemmas (obstP_strict_factors, wit_independent_of_obs), congruence lemmas (no_outside_operational, replay_deterministic), quotient_no_recovery, obst_diverges_when_undeclared, assertion_not_retained (covered by kernel_enters_preretained), no_protection_no_obstruction (covered by row 3 of obst_conditions_independent); the thirteen-arrow station chain; Rust resource bounds; the carrier behavioural quotient.",
        "missing_unit": "Unit: (1) Python recomputation of the decided fixtures of PrimitivePassage against the PFP parity corpus data/genesis_source_parity.json (300 passage vectors, 15 proposal cases); (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting DER-01 Irrefl to asserted_irrefl, and the docs/occurrence_ladder.md provenance rows to the new declarations.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_primitive_passage_verification.json.",
        "missing_mutation": "Mutation: Extend the 28 statement mutants in tests/test_primitive_passage_mutations.py with mutants that drop each remaining hypothesis in turn, and assert that the first error falls in the targeted declaration.",
    },
    "DER-251": {
        "soundness": "Verified across 71 Lean theorems in WitnessedDifference.SinkTotalisedDynamics under propext and Quot.sound, no Classical.choice (axiom tally {\"{propext}\": 25, \"none\": 25, \"{Quot.sound, propext}\": 20, \"{Quot.sound}\": 1}). Main statements: partial_equiv_iff_class_eq, sink_alone, liveStep_liveOf, shortest_distinguishing_word, independent_swap_answer, trace_class_invariant, trace_exact_invariant, legal_classes_iff_clip, separator_minimal, observe_native, exact_macro_words. Vulnerability: the shortest word is stated relative to a given separating word on Nat-coded machines; no a priori length bound and no total swap classifier are carried.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: the BFS of distinguish is replaced by existence through Wd2.shortest_separating_word; swap outcomes are predicates with exclusivity, not a total classifier with resource refusal; the trace invariant is not stated by the source and follows from the swap lemma by induction; the counter holds for every r : Nat rather than usize; the extension lemma needs no injective state map.",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host; arbitrary carriers S, A, L for totalisation, swap and trace; Option S as totalised carrier with none as sink; Nat states, letters and reports in (iv); declared alphabet as List Nat; Bool events and Nat counts for the counter; DecidableEq on Nat. Boundary instances: depth 0 (every event exhausted), equal counts (no separator), both orders unavailable (never independent). Not carried or left open: BFS procedure and completeness, work limits, certificate replay, canonical trace representative and discovery tree, simulation cell budget, label interning.",
        "missing_unit": "Unit: (1) Python recomputation of the diamond and availability fixtures of SinkTotalisedDynamics against the Rust certify_swap and distinguish outputs; (2) boundary instances at the smallest carrier each hypothesis allows.",
        "missing_integration": "Integration: Seam test connecting DER-39 and DER-34 to this node through the coded totalised machine.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_sink_totalised_dynamics_verification.json.",
        "missing_mutation": "Mutation: Extend the 37 statement mutants in tests/test_sink_totalised_dynamics_mutations.py with mutants that drop each remaining hypothesis in turn.",
    },
    "DER-252": {
        "soundness": "Verified across 29 Lean theorems in WitnessedDifference.SignatureCensus under propext and Quot.sound, no Classical.choice (axiom tally {\"none\": 18, \"{propext}\": 3, \"{Quot.sound, propext}\": 8}). Main statements: retention_necessary, retention_witness_matches, retention_census, retention_count, functional_necessary, functional_witness_matches, functional_census, functional_count. Witness checks are decided by kernel evaluation over 64 and 32 Bool cases and precede the bridge lemmas in the file, so a mutated predicate reading fails at the decided check first.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: necessity is a theorem over every carrier, input type and label type, where the legacy side checks machines with at most three states, one input and binary labels; reversible is read as injective action per input; the empty carrier is allowed and realises the singleton tuple; recognition is a map on raw report values; the implication-countermodel functions are replayed in Python only.",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host; DecidableEq on the state type (removing it from functional_necessary or retention_necessary breaks the constructive proof; the statement is not claimed without it); predicate readings as in the docstring; witnesses on Fin n with Nat labels, one input, successor reduced mod n. Not carried or left open: minimality of the witness sizes (4 and 3 are construction sizes, not minima); report equivalences not induced by a raw-report map; Lean form of the implication-countermodel functions.",
        "missing_unit": "Unit: (1) Python search over retention models with two inputs and n <= 3; (2) a Lean statement that the two tuples (1,0,0,1,1,1) and (1,1,0,1,1,1) need four states.",
        "missing_integration": "Integration: Seam test connecting DER-69 to the new node through the reused necessity lemmas.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_signature_census_verification.json.",
        "missing_mutation": "Mutation: Extend the 27 statement mutants in tests/test_signature_census_mutations.py with mutants on each remaining witness table entry.",
    },
    "DER-253": {
        "soundness": "50 Lean theorems in SmithCertificate.lean, all within propext and Quot.sound; nine decided instance theorems use propext alone (rp2_snf_cert, rp2_invariant_factors, rp2_inverses_two_sided, cell_bockstein_values, flat_class_counts, rp2_cell_cert, klein_cell_cert, torus_cell_cert, moore3_cert). Carries the cokernel criterion and the cocycle witness for any supplied certificate, the transpose of a certificate, the Bockstein representative shift and the split identity of a rank certificate. Vulnerability: no Smith form is computed in Lean; certificates come from the Python emitter and are only replayed, and the decided instances are limited to tables of size at most 15 x 15. rank_split_identity admits the degenerate scales a = 0 or b = 0, which certify nothing (stated in its docstring).",
        "prose_vs_code": "Sources speak of unimodular transforms (determinant +-1) and of rank M = r. The Lean module carries one-sided supplied inverses (L U = I, V R = I) and the split identity L M R = a b I_r; it states no rank function and no uniqueness of the invariant factors. The PFP text that the Bockstein detects the 2-torsion is restated: moore4_bockstein_zero has H_1 = Z/4 with Bockstein 0.",
        "boundaries_assumptions": "Boundary conditions: rows past the last column (d_i = 0, free rows), d = 0 witnesses, one-vertex cells where the gauge action is trivial, the 1 x 1 and 2 x 1 cell tables. Unstated assumption made explicit: the cell tables and the WdpBatch2 tables are the boundaries of the named complexes by construction of the data; d1 = 0 on one-vertex cells is part of the fixture.",
        "missing_unit": "Unit: (1) Lean uniqueness of r for a rank certificate (I_r factoring through s dimensions forces r <= s); (2) Lean statement that the diagonal of an accepted certificate is determined by A (determinantal divisors); (3) Lean H_1(RP^2; Z) = Z/2 as a group on the simplicial complex, using the cycle subgroup.",
        "missing_integration": "Integration: seam test feeding emit_certificate output of scripts/check_snf_certificates.py into a generated Lean instance and compiling it, instead of the single pasted RP^2 certificate; seam with TFQ-0549 cycle_balance so its torsion verdicts cite cert_witness_not_in_image.",
        "missing_e2e": "End-to-End: from a cell-complex description to an emitted certificate, a Lean-decided instance, a receipt and a DAG node, for a lens-space 2-skeleton with H_1 = Z/p.",
        "missing_mutation": "Mutation: 23 statement mutations in tests/test_smith_certificate_mutations.py, each a false statement; the test checks that each fails first inside its target declaration and not on a missing name or field. Dropped hypotheses are weakened to P ∨ True under the same name (annihilation, left inverse field, nilpotence, column parity, right inverse, Diag in image_iff_divisibility, hL in rank_split_identity); others: rows past the diagonal, wrong RP^2 factor and table entry, wrong criterion row, Z/4 Bockstein flipped, Klein free row dropped, wrong Z/4 count, dropped scale, Z/3 table replaced by the Z/4 table in moore3_invisible_mod2, three times the loop a boundary, cocycle edge removed, loop not a cycle, RP^2 cell Bockstein zero, witness hypothesis negated, 2 e0 claimed not a coboundary in rp2_h2_two_classes, transforms swapped in cert_transpose. Missing: a mutation of the Python emitter that returns a non-inverse L and is caught only by the Lean replay.",
    },
    "DER-254": {
        "soundness": "Verified across 64 Lean theorems in WitnessedDifference.F2WitnessTrichotomy under propext and Quot.sound, no Classical.choice (axiom tally {\"{Quot.sound, propext}\": 50, \"none\": 5, \"{propext}\": 9}). Main statements: separator_sound, image_iff_no_separator, syndrome_gauge_invariant, curvature_not_exact, verdict_facts, kind_globalH1_iff, witness_trichotomy, sectors_exclusive, kind_gauge_invariant, window_witnessed_trichotomy, unit_packet, torus_terminal_inadequate, simplex_packets. Vulnerability: the classifier is a Lean definition whose verdicts carry witnesses and proofs; it is not the Rust Gaussian elimination, and the Lean side does not evaluate classify on fixtures (the fixture readouts follow from the kind_*_iff lemmas). The Lean repair-cost statement is weight-one only and close to definitional; phi for heavier residuals, gamma and degree 62 are Python checks.",
        "prose_vs_code": "Node statement follows the module docstring. Restatements against the legacy source: the separator comes from the column recursion of solveOrSeparate, not a kernel basis of D0^T; BoardInvalid carries one nonzero entry (f, v) of D1 D0 and LocalCurvature one face, not the whole product or syndrome; SeparatorMissing is excluded by image_iff_no_separator; the h1:10 / h1:01 labels are replaced by pairings with two fixed separators; the trichotomy holds on every board and only exclusivity needs the chain law; phi = repair cost is carried for weight-one residuals only; the exhaustive minimum for heavier residuals and degree 62 are Python checks.",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host; Nat -> Bool vectors and Nat -> Nat -> Bool matrices read inside the declared shape; supported-vector subtype and funext for the window; F2 as Bool; DecidableEq on Nat. Boundary conditions: zero columns (findOne base case), empty face map (loop), a board breaking the chain law (badBoard). Not carried or left open: exhaustive Hamming minimum above weight one in Lean; degree-62 segment in Lean; refusal-reason codes of the operation alphabet; the TypedHarmonic Phi1 certificate; the l^p remark.",
        "missing_unit": "Unit: (1) Lean evaluation of classify on the fixtures (decide does not reduce the recursion as written); (2) a Lean fixture with weight-two residual and exhaustive minimum.",
        "missing_integration": "Integration: Seam test connecting DER-54 to the new node through window_witnessed_trichotomy, and the Python replay of the Lean torus separators against the module text.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_f2_witness_trichotomy_verification.json.",
        "missing_mutation": "Mutation: The 26 statement mutants in tests/test_f2_witness_trichotomy_mutations.py each name their failing declaration and carry a decide failure or a compiled refutation; extend with mutants on the window construction fields (d0_add, chain) and on findPair.",
    },
    "DER-255": {
        "soundness": "Verified across 76 Lean theorems in WitnessedDifference.GammaReconciliation under propext and Quot.sound, no Classical.choice (axiom tally {\"[]\": 10, \"[\\\"propext\\\"]\": 7, \"[\\\"Quot.sound\\\", \\\"propext\\\"]\": 58, \"[\\\"Quot.sound\\\"]\": 1}). Main statements: vertex_table_sufficiency, farkas_value_gap, farkas_excludes_extension, residual_sandwich, four_thirds_relaxation, closure_premium, strict_decrease_does_not_terminate. Vulnerability: everything is at an Int common-denominator scale; the bounds for rational data follow by clearing denominators only, and the minimum over integer gauges at a fixed scale is what the Lean minima state.",
        "prose_vs_code": "The source states Gamma_raw = Gamma_quot iff the vertex condition; the module carries sufficiency and the certificate-to-gap direction, not necessity (Farkas lemma). The source sandwich needs B = d0 F (im C in im d0); the plan sentence with only C + L = I, CC = C, L d0 = 0 is false (sandwich_needs_image). The 13-row system is a relaxation of LP4, not LP4 itself.",
        "boundaries_assumptions": "Boundary conditions: zero weight (refused in Python; Nat weights in Lean, zero_test_gap needs a positive weight), m = 0, the full and zero repair images, Phi1 = 0 (R_cl undefined). Unstated assumption: the projection values in Python rely on phi1 returning a CERTIFIED zero-gap dual; degenerate optima can report UNCERTIFIED and are refused.",
        "missing_unit": "Unit: (1) Lean necessity of the vertex criterion on m <= 2 by exhaustive Farkas certificates; (2) Python vertex-table search for random small D, A with an LP-free certificate generator.",
        "missing_integration": "Integration: Seam test connecting DER-115 box weak duality to the vertex-table criterion on the ZeroGap triangle.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_gamma_reconciliation_verification.json.",
        "missing_mutation": "Mutation: Add refutation-form mutants for the hypotheses of farkas_value_gap (hu, hl, hcomb), and run the Python guard-removal sweep as a test.",
    },
    "DER-256": {
        "soundness": "Carried across 47 Lean theorems in GroupoidCoordinates.lean with at most propext (no Quot.sound, no Classical.choice). The coordinate lemmas are equational rewriting from associativity and the two inverse laws; the table fixtures are decided by decide on Fin-indexed tables. Vulnerability: composition is a total table read only on composable pairs, so a lawful table may hold arbitrary values on non-composable pairs; every table statement that reads comp therefore carries explicit typing hypotheses (table_coord_isotropy needs the arrow typing hg, see mutation M18).",
        "prose_vs_code": "The sources describe a checked finite groupoid built from a dagger category with a deterministic component search and a matrix coordinate map, and name connected-thin as the criterion for a simple complex groupoid algebra. The Lean code carries the coordinate bijection and its laws for any groupoid with connectors given as data, and the connected-thin criterion with connectors; it does not run the component search, does not build the dagger structure and does not construct any algebra.",
        "boundaries_assumptions": "Boundary conditions: the empty groupoid (not connected-thin); a disconnected groupoid with trivial isotropy at the root (discrete2, not connected-thin, so the connector data is load-bearing); one-object groups (S3, C3); a thin connected groupoid (pair3). Unstated assumption made explicit: connectors are supplied, never selected; for tables they are checked by Table.Connectors.",
        "missing_unit": "Unit: (1) Lean theorem that the Rust components routine (least remaining root, least connector) returns connectors satisfying Table.Connectors on every lawful table; (2) a table-level statement that homCount is constant on pairs inside a component, stated generally rather than on fixtures.",
        "missing_integration": "Integration: seam between table_connectedThin_iff and a Python replay of the PFP finite_groupoid.rs refusals (Noninvertible, MissingStructure) on the same tables.",
        "missing_e2e": "End-to-End: a replay that reads a declared finite category with a dagger, admits it through Table.accept, computes all matrix coordinates and checks them against the Lean coordinate bijection.",
        "missing_mutation": "Mutation: 27 statement mutations fail to compile (tests/test_groupoid_coordinates_mutations.py), each with the declaration where the first error must land. 8 are decide mutants (wrong S3 table entry, S3 claimed abelian, wrong Hom count, C3 and pair3 thinness flipped, monoid made a group, C3 inverse fixed, permuted coordinates): the first error is a decide failure, so the kernel evaluates the mutated finite statement to false. 19 are refute mutants (swapped composition order, dropped connectors in both criteria, dropped root hypothesis, dropped emptiness, dropped inverse equation, dropped second relation, dropped arrow typing in table_coord_isotropy and table_coord_injective, coordinate_identity with two connectors, coordinate_change_connectors with inv a, inverted reconstruct laws, flipped admission, negated C2 thinness, negated RootThin side, discrete2 thinness, displacement as identity): each carries an example (H : mutated statement) : False with a fixture counterexample, all compiled against the unmutated module. Not yet covered: changing the values of comp on non-composable pairs, which must leave every statement true.",
    },
}

_TFQM_PFPRUST_T1_ADV2 = {
    "DER-250": {
        "id": "DER-250",
        "code": "PRIMITIVE-PASSAGE-FOUR-GATE-OBSTRUCTION-AND-STEP",
        "layer": "1_MINIMAL_CHAIN_CORE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Primitive Passage: Four Independent Obstruction Gates, Reachable Gate Dependence, and the Guarded Passage Step",
        "current_coverage": {
            "lean_theorems_count": 64,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_primitive_passage_mutations.py",
            ],
            "standalone_python_mechanization": False,
            "meta_validation_only": False,
            "incoming_edge_count": 4,
            "outgoing_edge_count": 1,
        },
        "missing_unit_tests": [
            "Boundary unit tests at the smallest carrier each hypothesis of WitnessedDifference.PrimitivePassage allows.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-01, OWE-01, OWE-02, OWE-04.",
            "Receipt integration tests on docs/wdp_primitive_passage_verification.json.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
        ],
        "missing_mutation_tests": [
            "Lean theorem removal tests on WitnessedDifference.PrimitivePassage.",
        ],
    },
    "DER-251": {
        "id": "DER-251",
        "code": "TFQM-SINK-TOTALISED-PARTIAL-DYNAMICS",
        "layer": "3_POST_SEAL_SEPARATION_AND_RETENTION",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Sink-Totalised Partial Dynamics, State-Relative Swaps, Trace Components and the Depth-r Bounded Counter",
        "current_coverage": {
            "lean_theorems_count": 71,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_sink_totalised_dynamics_mutations.py",
            ],
            "standalone_python_mechanization": False,
            "meta_validation_only": False,
            "incoming_edge_count": 5,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Boundary unit tests at the smallest carrier each hypothesis of WitnessedDifference.SinkTotalisedDynamics allows.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-34, DER-39, DER-42, OWE-01, TFQ-0664.",
            "Receipt integration tests on docs/wdp_sink_totalised_dynamics_verification.json.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
        ],
        "missing_mutation_tests": [
            "Lean theorem removal tests on WitnessedDifference.SinkTotalisedDynamics.",
        ],
    },
    "DER-252": {
        "code": "TFQM-RETENTION-AND-FUNCTIONAL-SIGNATURE-CENSUS",
        "layer": "6_WDP_CANONICAL_REPLAY_AND_BRIDGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Retention and Functional Signature Census: 19 of 64 and 20 of 32 Realisable, with Witnesses and Necessity",
        "current_coverage": {
            "lean_theorems_count": 29,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "scripts/check_signature_census.py",
                "tests/test_signature_census.py",
                "tests/test_signature_census_mutations.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 3,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests searching retention models with two inputs.",
            "Boundary unit tests at the empty and singleton carriers.",
            "Property unit tests on random finite functional models.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-69 and DER-39.",
            "Receipt integration tests on docs/wdp_signature_census_verification.json.",
            "Admission integration tests for S0_lean_core_host.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Cross-facet correspondence tests against the legacy source statements named in the docstring.",
            "Full mutation suite execution via tests/test_signature_census_mutations.py.",
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the main theorems of SignatureCensus.",
            "Lean theorem removal tests on WitnessedDifference.SignatureCensus.",
            "Witness table perturbation tests.",
        ],
        "id": "DER-252",
    },
    "DER-253": {
        "id": "DER-253",
        "code": "WDP-SMITH-CERTIFICATE-TORSION-WITNESS",
        "layer": "3_FINITE_OBSTRUCTION_AND_GAUGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Smith Certificates With Supplied Inverses: Cokernel Criterion, Torsion Witnesses, Bockstein and Rank Split Identity",
        "current_coverage": {
            "lean_theorems_count": 50,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_smith_certificate_mutations.py",
                "scripts/check_snf_certificates.py",
                "tests/test_snf_certificates.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 5,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Boundary unit tests at the smallest carrier each hypothesis of WitnessedDifference.SmithCertificate allows.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-195, OWE-01, TFQ-0549, TFQ-0639, TFQ-0692.",
            "Receipt integration tests on docs/wdp_smith_certificate_verification.json.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
        ],
        "missing_mutation_tests": [
            "Lean theorem removal tests on WitnessedDifference.SmithCertificate.",
        ],
    },
    "DER-254": {
        "id": "DER-254",
        "code": "PFP-TFQM-F2-WITNESS-TRICHOTOMY-SEPARATOR-AND-UNIT-REPAIR",
        "layer": "3_FINITE_OBSTRUCTION_AND_GAUGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "F2 Witness Trichotomy with Separator and F2 Duality; Weight-One Repair Cost in Lean, Degree-Tower Values by Python Check",
        "current_coverage": {
            "lean_theorems_count": 64,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "scripts/check_f2_degree_tower.py",
                "tests/test_f2_degree_tower.py",
                "tests/test_f2_witness_trichotomy_mutations.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 6,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Boundary unit tests at the smallest carrier each hypothesis of WitnessedDifference.F2WitnessTrichotomy allows.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-155, DER-54, OWE-01, TFQ-0549, TFQ-0622, TFQ-0639.",
            "Receipt integration tests on docs/wdp_f2_witness_trichotomy_verification.json.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
        ],
        "missing_mutation_tests": [
            "Lean theorem removal tests on WitnessedDifference.F2WitnessTrichotomy.",
        ],
    },
    "DER-255": {
        "id": "DER-255",
        "code": "WDP-GAMMA-RECONCILIATION-RESIDUAL-SPLITTING-CLOSURE-PREMIUM",
        "layer": "4_LOCAL_GLOBAL_AND_L1_GEOMETRY",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Gamma Reconciliation by Sign-Vertex Tables, Residual-Splitting Sandwich, the 4/3 Contractive-Complement Floor, the 4/3 Closure Premium and the Zeno Repair-Policy Countermodel",
        "current_coverage": {
            "lean_theorems_count": 76,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "scripts/check_gamma_reconciliation.py",
                "tests/test_gamma_reconciliation.py",
                "tests/test_gamma_reconciliation_mutations.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 6,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Boundary unit tests at the smallest carrier each hypothesis of WitnessedDifference.GammaReconciliation allows.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-115, DER-51, DER-54, OWE-01, TFQ-0549, TFQ-0659.",
            "Receipt integration tests on docs/wdp_gamma_reconciliation_verification.json.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
        ],
        "missing_mutation_tests": [
            "Lean theorem removal tests on WitnessedDifference.GammaReconciliation.",
        ],
    },
    "DER-256": {
        "id": "DER-256",
        "code": "WDP-FINITE-GROUPOID-ISOTROPY-COORDINATES",
        "layer": "1_PRE_SEAL_MARK_AND_TORSOR",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Finite Groupoid Coordinates: Hom(x, y) in Bijection with Aut(root), Compatible with Identity, Composition and Inverse",
        "current_coverage": {
            "lean_theorems_count": 47,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_groupoid_coordinates_mutations.py",
            ],
            "standalone_python_mechanization": False,
            "meta_validation_only": False,
            "incoming_edge_count": 3,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Boundary unit tests at the smallest carrier each hypothesis of WitnessedDifference.GroupoidCoordinates allows.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-02, DER-29, OWE-01.",
            "Receipt integration tests on docs/wdp_groupoid_coordinates_verification.json.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
        ],
        "missing_mutation_tests": [
            "Lean theorem removal tests on WitnessedDifference.GroupoidCoordinates.",
        ],
    },
}
ADV1_WDP_CRITIQUES.update(_TFQM_PFPRUST_T1_ADV1)
ADV2_WDP_NODES.update(_TFQM_PFPRUST_T1_ADV2)


# Pointing floor (2026-11-11): one node, from the check file of the referee answer.
_POINTING_FLOOR_ADV1 = {
    "DER-331": {
        "soundness": "Verified across 41 Lean theorems in WitnessedDifference.PointingFloor; 29 report no axioms and 12 report propext only (fixtures on Fin 2 and Fin 3); the allowed set of the module is propext alone. The general statements quantify over every carrier, relation, quiver and partner map. Checked before registration: 37 statement mutants fail to compile and each mutated statement is refuted inside the mutant by a named counterexample. The statements were compiled in the check file before; no independent review of this module has been run.",
        "prose_vs_code": "Node statement follows the module docstring. Against the check file: sections A, B and E and one located-relation lemma are left there; the predicate O is renamed OneWay and is not a reading of DER-103; docs/wdp_pointing_floor.md lists every statement with the axioms the receipt reports.",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host with Bool; carrier, ordered pair and a != b as parameters and hypotheses; a sort of occurrences with one term. Not carried or left open: any minimum; two-ness as derived; the pointing as data; irreflexivity without a readout; the Bool-valued relation.",
        "missing_unit": "Unit: (1) The unshared-ends setting against DER-102 as an object with its unique map from the two-point witness; (2) the independence of the pointing on a carrier with an automorphism exchanging two edges, where a morphism exists.",
        "missing_integration": "Integration: Seam test connecting DER-103 and DER-102 to DER-331 on the readings of the unshared-ends setting, and to DER-330 on the three-point refusal of a free involution.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_pointing_floor_verification.json.",
        "missing_mutation": "Mutation: Extend the 37 statement mutants in tests/test_pointing_floor_mutations.py with mutants of the Setting fields of the three settings defined here.",
    },
}

_POINTING_FLOOR_ADV2 = {
    "DER-331": {
        "id": "DER-331",
        "code": "WIR-POINTING-FLOOR-ONE-TOKEN-READING-A",
        "layer": "1_PRE_SEAL_MARK_AND_TORSOR",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "The Pointing Floor: the Least Relation on a Supplied Pair, Two Independence Pairs, and Reading A from One Occurrence Token with Unshared Ends",
        "current_coverage": {
            "lean_theorems_count": 41,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "scripts/check_pointing_floor.py",
                "tests/test_check_pointing_floor.py",
                "tests/test_pointing_floor_mutations.py",
            ],
            "standalone_python_mechanization": False,
            "meta_validation_only": False,
            "incoming_edge_count": 3,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests of the least relation on carriers of size four.",
            "Boundary unit tests of the quiver statements on the quiver with no occurrence.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-103 and DER-102.",
            "Receipt integration tests on docs/wdp_pointing_floor_verification.json.",
            "Admission integration tests for S0_lean_core_host.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Full mutation suite execution via tests/test_pointing_floor_mutations.py.",
        ],
        "missing_mutation_tests": [
            "Hypothesis removal tests on the statements with a != b as a hypothesis.",
            "Lean theorem removal tests on WitnessedDifference.PointingFloor.",
        ],
    },
}
ADV1_WDP_CRITIQUES.update(_POINTING_FLOOR_ADV1)
ADV2_WDP_NODES.update(_POINTING_FLOOR_ADV2)


# Marked-neighbourhood graph (third slice of the three-action-principles study,
# revised 2026-11-12): DER-332 and its five open obligations OWE-111..115.
_LEIBNIZIAN_GRAPH_ADV1 = {
    "DER-332": {
        "soundness": "Verified across 34 Lean theorems in WitnessedDifference.LeibnizianGraph (22 with no axiom, 5 with propext only, 7 with propext and Quot.sound; no Classical.choice). The equivalence quantifies over every n, every connected adjacency table on Fin n and every pair of maps; the existence of K and R is stated for every graph with every pair told apart, through a search of the listed maps. The definitions are Supplied from a paraphrase of the source and were not checked against its text (OWE-111). 5 of 12 statement mutants are refuted inside the mutant against the mutated theorem itself; the others rest on a failed compile. The first version of IsR admitted an absolute indifference for an end of the path 0 - 1 - 2; this was found by an external review on 2026-11-12 and is now a regression theorem and a mutant.",
        "prose_vs_code": "Node statement follows the module docstring. Against PR #61: the id is DER-332 (DER-331 was taken by PR #60); IsR has the totality clause; mem_funs, the decision instances, least_failure, isK_exists, isR_exists, leibnizian_isR, fin_choice, leibnizian_variety_le and the path theorems are added; OWE-111 is split into OWE-111 to OWE-115.",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host; the induced-table reading of a marked neighbourhood; connectedness in asymmetric_leibnizian; at least two vertices for the existence of R. Not carried: the source text (OWE-111), the bound n - 1 and a fast decision procedure (OWE-112), graphs that are not connected (OWE-113), the behavioural-quotient reading (OWE-114), any large-n statement (OWE-115).",
        "missing_unit": "Unit: (1) A concrete graph on 6 vertices with a core Lean statement that every pair is told apart; (2) the second reading of a neighbourhood in the finite check.",
        "missing_integration": "Integration: (1) Comparison of the node statement with the statement of the same claim in theory_of_finite_quantum_mechanics, made after this slice.",
        "missing_e2e": "End-to-End: (1) Cross-check of the Python counts for n <= 6 against a Lean statement for one n.",
        "missing_mutation": "Mutation: (1) Mutants of IsAut and of IsNbhdIso.adj; (2) enumeration mutants of scripts/check_leibnizian_graph.py.",
    },
    "OWE-111": {
        "soundness": "Open obligation, no Lean statement. the definitions of DER-332 (m-step neighbourhood, marked isomorphism, K_ij, R_i, V') follow a paraphrase and three short fragments of Barbour and Smolin, arXiv:hep-th/9203041 v1, Section 4, not the text word for word; the induced-table reading of a neighbourhood and the reading of 'Leibnizian' for graphs are choices. Discharge: the exact quotations recorded in docs/wdp_leibnizian_graph.md beside each definition, and each other reading of a neighbourhood that the text allows run separately in the finite check. A proof about the Lean definitions does not discharge this node.",
        "prose_vs_code": "Statement in dag/derivation_dag.json and docs/wdp_leibnizian_graph.md; no module exists for it.",
        "boundaries_assumptions": "Admission: marked_neighbourhood_graph_source_text, defined here.",
        "missing_unit": "Unit: (1) The second reading of a neighbourhood (lines on short paths only) in the finite check.",
        "missing_integration": "Integration: (1) Comparison with the statement of the same claim in theory_of_finite_quantum_mechanics.",
        "missing_e2e": "End-to-End: (1) The exact quotations of the source placed beside each definition of DER-332.",
        "missing_mutation": "Mutation: (1) A definition mutant per alternative reading of the text, run in the finite check.",
    },
    "OWE-112": {
        "soundness": "Open obligation, no Lean statement. DER-332 states that K_ij exists for two vertices told apart at some m, by a search of the n ^ n maps Fin n -> Fin n. Not established: the bound K_ij <= n - 1 for a connected graph (or K_ij <= the number of steps that covers the graph from i and j), and a decision procedure for NbhdIso whose cost is stated and is below the search. Discharge: a core Lean statement of the bound, and a procedure with a core Lean proof that it agrees with NbhdIso. Supplying a value of K_ij as an input does not discharge this node.",
        "prose_vs_code": "Statement in dag/derivation_dag.json and docs/wdp_leibnizian_graph.md; no module exists for it.",
        "boundaries_assumptions": "Admission: marked_neighbourhood_graph_step_bound, defined here.",
        "missing_unit": "Unit: (1) A core Lean statement of K_ij <= n - 1 on a concrete connected graph.",
        "missing_integration": "Integration: (1) A procedure for NbhdIso with a core Lean statement that it agrees with the listed search.",
        "missing_e2e": "End-to-End: (1) The finite check's largest K_ij per n compared with n - 1.",
        "missing_mutation": "Mutation: (1) The bound replaced by n - 2 must be refuted by a named graph.",
    },
    "OWE-113": {
        "soundness": "Open obligation, no Lean statement. DER-332 states leibnizian_asymmetric for every finite graph and asymmetric_leibnizian for connected graphs. Not established: asymmetric_leibnizian without Connected. The finite check finds no counterexample on up to 6 vertices. A written argument (review of 2026-11-12): a neighbourhood large enough covers the component of its mark; a marked isomorphism of two such components extends to a symmetry of the graph by the identity elsewhere when the components are one, and by exchanging the two components otherwise. Discharge: that construction as a core Lean statement, with the statement for every finite graph. It is a proposed proof, not a Lean result.",
        "prose_vs_code": "Statement in dag/derivation_dag.json and docs/wdp_leibnizian_graph.md; no module exists for it.",
        "boundaries_assumptions": "Admission: marked_neighbourhood_graph_not_connected, defined here.",
        "missing_unit": "Unit: (1) Two disjoint copies of a graph with no symmetry, with the swap stated as a symmetry.",
        "missing_integration": "Integration: (1) The component of a vertex as the covered set of a neighbourhood, stated.",
        "missing_e2e": "End-to-End: (1) The finite check's disagreement count for all graphs, cited beside the Lean statement.",
        "missing_mutation": "Mutation: (1) The equivalence with Connected dropped, stated and checked.",
    },
    "OWE-114": {
        "soundness": "Open obligation, no Lean statement. no core Lean statement relates 'told apart by marked neighbourhoods' to a discrete behavioural quotient (DER-39). DER-39 needs one next state per context and a vertex has several neighbours, so a reading must be declared first. The finite check shows for two readings (neighbour counts, reach sizes) that a separate record for every vertex implies 'told apart' on every graph with up to 6 vertices and that the converse fails on one 12-vertex graph. Discharge: a declared reading of a graph as a DER-39 action and readout, with the implication in core Lean.",
        "prose_vs_code": "Statement in dag/derivation_dag.json and docs/wdp_leibnizian_graph.md; no module exists for it.",
        "boundaries_assumptions": "Admission: marked_neighbourhood_graph_behavioural_quotient, defined here.",
        "missing_unit": "Unit: (1) The 12-vertex graph of the finite check in core Lean.",
        "missing_integration": "Integration: (1) A declared reading of a graph as a DER-39 action and readout.",
        "missing_e2e": "End-to-End: (1) The two readings of the finite check beside the Lean implication.",
        "missing_mutation": "Mutation: (1) The converse implication must be refuted by the 12-vertex graph.",
    },
    "OWE-115": {
        "soundness": "Open obligation, no Lean statement. DER-332 states V' <= n for every graph on at least two vertices with every pair told apart. Not established: any statement about the variety for large n, a maximising graph for each n, the other variety of the source (its eqs. 1 to 4), or an action built from the variety. The source's statements of that kind are not reconstructed and no finite replacement is declared. Supplying a limit as an input does not discharge this node.",
        "prose_vs_code": "Statement in dag/derivation_dag.json and docs/wdp_leibnizian_graph.md; no module exists for it.",
        "boundaries_assumptions": "Admission: marked_neighbourhood_graph_large_n_variety, defined here.",
        "missing_unit": "Unit: (1) The largest V' at n = 7, computed.",
        "missing_integration": "Integration: (1) The variety of eqs. 1 to 4 of the source on the graphs of the finite check.",
        "missing_e2e": "End-to-End: (1) A declared finite replacement for a large-n statement of the source.",
        "missing_mutation": "Mutation: (1) V' <= n - 1 must be refuted by a named graph.",
    },
}

_LEIBNIZIAN_GRAPH_ADV2 = {
    "DER-332": {
        "id": "DER-332",
        "code": "TAW-LEIBNIZIAN-GRAPH-TOLD-APART-IFF-NO-SYMMETRY",
        "layer": "3_FINITE_OBSTRUCTION_AND_GAUGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Marked Neighbourhoods of a Finite Graph: in a Connected Graph Every Two Vertices Are Told Apart iff the Only Symmetry Is the Identity; With Every Pair Told Apart the Absolute Indifferences Exist and the Sum of 1/R_i Is at Most n",
        "current_coverage": {
            "lean_theorems_count": 34,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "scripts/check_leibnizian_graph.py",
                "tests/test_check_leibnizian_graph.py",
                "tests/test_leibnizian_graph_mutations.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 1,
            "outgoing_edge_count": 5,
        },
        "missing_unit_tests": [
            "A concrete 6-vertex graph with a core Lean statement that every pair is told apart.",
            "The second reading of a marked neighbourhood in the finite check.",
        ],
        "missing_integration_tests": [
            "Comparison with the statement of the same claim in theory_of_finite_quantum_mechanics.",
        ],
        "missing_end_to_end_tests": [
            "Cross-check of the Python counts for n <= 6 against a Lean statement for one n.",
        ],
        "missing_mutation_tests": [
            "Mutants of IsAut and of IsNbhdIso.adj.",
            "Enumeration mutation tests of scripts/check_leibnizian_graph.py.",
        ],
    },
    "OWE-111": {
        "id": "OWE-111",
        "code": "TAW-LEIBNIZIAN-GRAPH-SOURCE-TEXT",
        "layer": "6_OWED_BRIDGES",
        "bucket": "OWED",
        "status_detail": "OPEN_PROOF_OBLIGATION",
        "title": "Marked-neighbourhood graph model: the definitions of DER-332 against the text of arXiv:hep-th/9203041 v1",
        "current_coverage": {
            "lean_theorems_count": 0,
            "python_checks": [
            ],
            "standalone_python_mechanization": False,
            "meta_validation_only": False,
            "incoming_edge_count": 1,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "The second reading of a neighbourhood (lines on short paths only) in the finite check.",
        ],
        "missing_integration_tests": [
            "Comparison with the statement of the same claim in theory_of_finite_quantum_mechanics.",
        ],
        "missing_end_to_end_tests": [
            "The exact quotations of the source placed beside each definition of DER-332.",
        ],
        "missing_mutation_tests": [
            "A definition mutant per alternative reading of the text, run in the finite check.",
        ],
    },
    "OWE-112": {
        "id": "OWE-112",
        "code": "TAW-LEIBNIZIAN-GRAPH-STEP-BOUND",
        "layer": "6_OWED_BRIDGES",
        "bucket": "OWED",
        "status_detail": "OPEN_PROOF_OBLIGATION",
        "title": "Marked-neighbourhood graph model: the bound n - 1 on the first telling-apart step and a decision procedure better than a search of all maps",
        "current_coverage": {
            "lean_theorems_count": 0,
            "python_checks": [
            ],
            "standalone_python_mechanization": False,
            "meta_validation_only": False,
            "incoming_edge_count": 1,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "A core Lean statement of K_ij <= n - 1 on a concrete connected graph.",
        ],
        "missing_integration_tests": [
            "A procedure for NbhdIso with a core Lean statement that it agrees with the listed search.",
        ],
        "missing_end_to_end_tests": [
            "The finite check's largest K_ij per n compared with n - 1.",
        ],
        "missing_mutation_tests": [
            "The bound replaced by n - 2 must be refuted by a named graph.",
        ],
    },
    "OWE-113": {
        "id": "OWE-113",
        "code": "TAW-LEIBNIZIAN-GRAPH-NOT-CONNECTED",
        "layer": "6_OWED_BRIDGES",
        "bucket": "OWED",
        "status_detail": "OPEN_PROOF_OBLIGATION",
        "title": "Marked-neighbourhood graph model: told apart iff no symmetry, for graphs that are not connected",
        "current_coverage": {
            "lean_theorems_count": 0,
            "python_checks": [
            ],
            "standalone_python_mechanization": False,
            "meta_validation_only": False,
            "incoming_edge_count": 1,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Two disjoint copies of a graph with no symmetry, with the swap stated as a symmetry.",
        ],
        "missing_integration_tests": [
            "The component of a vertex as the covered set of a neighbourhood, stated.",
        ],
        "missing_end_to_end_tests": [
            "The finite check's disagreement count for all graphs, cited beside the Lean statement.",
        ],
        "missing_mutation_tests": [
            "The equivalence with Connected dropped, stated and checked.",
        ],
    },
    "OWE-114": {
        "id": "OWE-114",
        "code": "TAW-LEIBNIZIAN-GRAPH-BEHAVIOURAL-QUOTIENT",
        "layer": "6_OWED_BRIDGES",
        "bucket": "OWED",
        "status_detail": "OPEN_PROOF_OBLIGATION",
        "title": "Marked-neighbourhood graph model: 'told apart' against the behavioural quotient of DER-39",
        "current_coverage": {
            "lean_theorems_count": 0,
            "python_checks": [
            ],
            "standalone_python_mechanization": False,
            "meta_validation_only": False,
            "incoming_edge_count": 1,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "The 12-vertex graph of the finite check in core Lean.",
        ],
        "missing_integration_tests": [
            "A declared reading of a graph as a DER-39 action and readout.",
        ],
        "missing_end_to_end_tests": [
            "The two readings of the finite check beside the Lean implication.",
        ],
        "missing_mutation_tests": [
            "The converse implication must be refuted by the 12-vertex graph.",
        ],
    },
    "OWE-115": {
        "id": "OWE-115",
        "code": "TAW-LEIBNIZIAN-GRAPH-LARGE-N-VARIETY",
        "layer": "6_OWED_BRIDGES",
        "bucket": "OWED",
        "status_detail": "OPEN_PROOF_OBLIGATION",
        "title": "Marked-neighbourhood graph model: the variety for large n, maximising graphs, and an action built from it",
        "current_coverage": {
            "lean_theorems_count": 0,
            "python_checks": [
            ],
            "standalone_python_mechanization": False,
            "meta_validation_only": False,
            "incoming_edge_count": 1,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "The largest V' at n = 7, computed.",
        ],
        "missing_integration_tests": [
            "The variety of eqs. 1 to 4 of the source on the graphs of the finite check.",
        ],
        "missing_end_to_end_tests": [
            "A declared finite replacement for a large-n statement of the source.",
        ],
        "missing_mutation_tests": [
            "V' <= n - 1 must be refuted by a named graph.",
        ],
    },
}
ADV1_WDP_CRITIQUES.update(_LEIBNIZIAN_GRAPH_ADV1)
ADV2_WDP_NODES.update(_LEIBNIZIAN_GRAPH_ADV2)

# Fourth slice of the three-action-principles study (2026-11-12): finite Fisher form of arXiv:1506.02938 eq. (31).
_DISCRETE_FISHER_ADV1 = {
    "DER-336": {
        "soundness": "Verified across 26 Lean theorems in WitnessedDifference.DiscreteFisher (2 with no axiom, 4 with propext, 20 with propext and Quot.sound; no Classical.choice). The step identity quantifies over every integer table, every interior entry of a chain and every integer move; the three term identities quantify over every pair of integers. Eqs. (31) and (52) of the source are Supplied from a text extraction.",
        "prose_vs_code": "Node statement follows the module docstring. The quotient -4 * (second difference) / a_j is written in the node and in docs/wdp_discrete_fisher.md and computed in the finite check; Lean states the two first-order coefficients and not their quotient. The closed ring is in the finite check only.",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host; a table of integers standing for the square roots; variation read as the exact change under a move of one entry; the second derivative read as the second difference; a chain with an interior entry. Not carried: the closed ring in Lean, any division, the particle form of the source's variety, its error term, the choice among the three forms, any limit (OWE-116).",
        "missing_unit": "Unit: (1) The step identity for a closed ring of a fixed small size as a core Lean statement; (2) a cross-multiplied Lean form of the first-order change per unit of rho.",
        "missing_integration": "Integration: (1) Comparison of the node statement with the statement of the related claim in theory_of_finite_quantum_mechanics, made after this slice; (2) a seam to DER-195 on whether the remainders factor through the relative holonomy.",
        "missing_e2e": "End-to-End: (1) Cross-check of one ring count of the Python check against a Lean statement.",
        "missing_mutation": "Mutation: (1) Mutants of bump and of rho_step; (2) enumeration mutants of scripts/check_discrete_fisher.py.",
    },
}

_DISCRETE_FISHER_ADV2 = {
    "DER-336": {
        "id": "DER-336",
        "code": "TAW-DISCRETE-FISHER-EXACT-STEP-AND-THREE-FORMS",
        "layer": "3_FINITE_OBSTRUCTION_AND_GAUGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "A Finite Fisher Form on a Chain of Integers: the Exact Change When One Entry Moves Is Minus Twice the Second Difference Times the Move plus Twice Its Square; Three Ways to Write One Term from the Squares, One Exact and Two with Stated Remainders",
        "current_coverage": {
            "lean_theorems_count": 26,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "scripts/check_discrete_fisher.py",
                "tests/test_check_discrete_fisher.py",
                "tests/test_discrete_fisher_mutations.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 1,
            "outgoing_edge_count": 1,
        },
        "missing_unit_tests": [
            "The step identity on a closed ring of a fixed small size as a core Lean statement.",
            "A cross-multiplied Lean form of the first-order change per unit of rho.",
        ],
        "missing_integration_tests": [
            "Comparison with the statement of the related claim in theory_of_finite_quantum_mechanics.",
            "Seam to DER-195 on the remainders of the forward and mean forms.",
        ],
        "missing_end_to_end_tests": [
            "Cross-check of one ring count of the Python check against a Lean statement.",
        ],
        "missing_mutation_tests": [
            "Mutants of bump and of rho_step.",
            "Enumeration mutation tests of scripts/check_discrete_fisher.py.",
        ],
    },
}
_DISCRETE_FISHER_ADV1["OWE-116"] = {
    "soundness": "Open obligation, no Lean statement. It lists six items DER-336 does not establish: the source equations word for word, the step identity on a closed ring in Lean, the quotient by the square root as a Lean statement, the particle form of the variety and its error term, the choice among the three ways of writing a term, and every limit.",
    "prose_vs_code": "Statement in dag/derivation_dag.json and docs/wdp_discrete_fisher.md; no module exists for it. The finite check scripts/check_discrete_fisher.py reports counts bearing on items 2, 3 and 5 for rings of 3 to 6 points; those counts do not discharge the items.",
    "boundaries_assumptions": "Admission: discrete_fisher_form_open_items, defined here. Supplying a limit, a continuum identity, or the choice of the mid form as an input does not discharge it.",
    "missing_unit": "Unit: (1) The ring step as a core Lean statement for one fixed ring size.",
    "missing_integration": "Integration: (1) The particle form of the source's variety on a finite set of positions, with its relation to the finite form of DER-336 stated or refused.",
    "missing_e2e": "End-to-End: (1) The exact quotations of the source placed beside each reading in docs/wdp_discrete_fisher.md.",
    "missing_mutation": "Mutation: (1) A price for the forward and mean remainders that a changed remainder formula would fail.",
}
_DISCRETE_FISHER_ADV2["OWE-116"] = {
    "id": "OWE-116",
    "code": "TAW-DISCRETE-FISHER-OPEN-ITEMS",
    "layer": "6_OWED_BRIDGES",
    "bucket": "OWED",
    "status_detail": "OPEN_PROOF_OBLIGATION",
    "title": "Finite Fisher form: source text, the closed ring in Lean, the quotient by the square root, the particle form of the variety, the choice among the three ways of writing a term, and every limit",
    "current_coverage": {
        "lean_theorems_count": 0,
        "python_checks": [],
        "standalone_python_mechanization": False,
        "meta_validation_only": False,
        "incoming_edge_count": 1,
        "outgoing_edge_count": 0,
    },
    "missing_unit_tests": ["The ring step as a core Lean statement for one fixed ring size."],
    "missing_integration_tests": ["The particle form of the source's variety on a finite set of positions."],
    "missing_end_to_end_tests": ["Exact source quotations beside each reading of DER-336."],
    "missing_mutation_tests": ["A price for the forward and mean remainders."],
}
ADV1_WDP_CRITIQUES.update(_DISCRETE_FISHER_ADV1)
ADV2_WDP_NODES.update(_DISCRETE_FISHER_ADV2)


# 19L57G1 S9.2 morphism classes (2026-11-11): one node, reconstruction.
_MORPHISM_CLASSES_ADV1 = {
    "DER-335": {
        "soundness": "Verified across 34 Lean theorems in WitnessedDifference.MorphismClasses; 25 report no axioms, 8 report propext and Quot.sound, and 1 reports Quot.sound alone. The classification statements quantify over every class, every candidate relation on Bool and every object on every carrier. Checked before registration: 30 statement mutants fail to compile and each mutated statement is refuted inside the mutant by a named counterexample. A reconstruction of legacy statements that had Lean proofs at the source revision; no independent review of this file has been run.",
        "prose_vs_code": "Node statement follows the module docstring. Against the source file: the legacy library import is replaced by PointedInitiality, two cited cells are established directly, three statements lose a hypothesis the direct proof does not use, and the docstrings no longer refer to the bounded table; docs/wdp_morphism_classes.md lists the differences and the axioms the receipt reports.",
        "boundaries_assumptions": "Admissions and declared parameters: S0_lean_core_host; candidates on Bool with an asserted pair; the menu of five conditions; the two object classes; decidability of the candidate in one direction of one statement. Not carried or left open: other conditions on maps, other object classes, candidates on other carriers, the bounded table of the source.",
        "missing_unit": "Unit: (1) The per-class characterisations over the secondary object class as equivalences, which the source states only as positive cells; (2) the same classification for candidates on a three-point carrier.",
        "missing_integration": "Integration: Seam test connecting DER-102 to DER-335 that derives D2_initial_P_E from d2_initial through the bundled morphisms, and a seam to DER-331 on the least relation as the {P,E} candidate.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_morphism_classes_verification.json.",
        "missing_mutation": "Mutation: Extend the 30 statement mutants in tests/test_morphism_classes_mutations.py with mutants of MClass.Cond and of InitialSecondary, which need hand-built initiality proofs as witnesses.",
    },
}

_MORPHISM_CLASSES_ADV2 = {
    "DER-335": {
        "id": "DER-335",
        "code": "L57-MORPHISM-CLASSES-INITIALITY-OVER-32-CLASSES",
        "layer": "1_PRE_SEAL_MARK_AND_TORSOR",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Morphism Classes and Initiality: Which of 32 Classes of Maps Leave a Two-Element Pointed Candidate with Exactly One Map into Every Object",
        "current_coverage": {
            "lean_theorems_count": 34,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "scripts/check_morphism_classes.py",
                "tests/test_check_morphism_classes.py",
                "tests/test_morphism_classes_mutations.py",
            ],
            "standalone_python_mechanization": False,
            "meta_validation_only": False,
            "incoming_edge_count": 2,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests of the five conditions on single maps at carrier size four.",
            "Boundary unit tests of the candidates pointed twice at one point.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-102.",
            "Receipt integration tests on docs/wdp_morphism_classes_verification.json.",
            "Admission integration tests for S0_lean_core_host.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Full mutation suite execution via tests/test_morphism_classes_mutations.py.",
        ],
        "missing_mutation_tests": [
            "Definition mutants of the class conditions with hand-built witnesses.",
            "Lean theorem removal tests on WitnessedDifference.MorphismClasses.",
        ],
    },
}
ADV1_WDP_CRITIQUES.update(_MORPHISM_CLASSES_ADV1)
ADV2_WDP_NODES.update(_MORPHISM_CLASSES_ADV2)


# The beginning (2026-11-11): one node, from the check file of the 50-step note.
_BEGINNING_ADV1 = {
    "DER-333": {
        "soundness": "Verified across 35 Lean theorems in WitnessedDifference.Beginning; 27 report no axioms, 7 report Quot.sound only and 1 reports propext and Quot.sound; the allowed set of the module is propext and Quot.sound. The support, re-housing and step statements quantify over every quiver, every injective map and every step relation with a strictly raised count; the object and bill statements are about the fixed objects oneOcc, twoOcc, d2, s2 and one three-point object. Checked before registration: 45 statement mutants fail to compile, every statement has at least one, and each mutated statement is refuted inside the mutant by a named counterexample. No independent review of this module has been run.",
        "prose_vs_code": "Node statement follows the module docstring. Against the check file: the four definitions of DER-331 are imported and not restated, one statement is left out as a restatement of DER-331, one is carried for every occurrence sort under another name, and six controls are added; docs/wdp_beginning.md lists every statement with the axioms the receipt reports. The reading order of the 50 steps in research/cosmos_beginning/FIRST_50_STEPS.md is a note and is not a statement of this node.",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host with Bool, Unit, Prod, Option, Quot, Nat and Fin; an occurrence sort with one term; the unglued-ends representation of DER-331; injectivity of a re-housing map, a step relation and a strictly raised count as hypotheses. Not carried or left open: any minimum; two-ness as derived; an occurrence from inside; that a step exists; initiality under a class of maps other than that of DER-102; the bill statements over quivers.",
        "missing_unit": "Unit: (1) The statements of item 4 over quivers with the unglued-ends condition where the node states them over pointed relations; (2) support and re-housing for a quiver with no occurrence, where every place is unoccupied.",
        "missing_integration": "Integration: Seam test connecting DER-102 and DER-331 to DER-333 on the isomorphism of oneOcc with d2, and to DER-18 on the no-return law, which step_oneway restates for a bare count without importing it.",
        "missing_e2e": "End-to-End: Receipt regeneration plus DAG validation run covering docs/wdp_beginning_verification.json.",
        "missing_mutation": "Mutation: Extend the 45 statement mutants in tests/test_beginning_mutations.py with mutants of the definitions IsEnd, Supported, beginningBill, HasThird and HasSecondEdge.",
    },
}

_BEGINNING_ADV2 = {
    "DER-333": {
        "id": "DER-333",
        "code": "WIR-BEGINNING-ONE-OCCURRENCE-UNGLUED-ENDS",
        "layer": "1_PRE_SEAL_MARK_AND_TORSOR",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "The Beginning as One Occurrence with Unglued Ends: Support, Re-Housing, Initiality in the Class of DER-102, and What Its Bill Leaves Open",
        "current_coverage": {
            "lean_theorems_count": 35,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "scripts/check_beginning.py",
                "tests/test_check_beginning.py",
                "tests/test_beginning_mutations.py",
                "tests/test_first_50_steps_note.py",
            ],
            "standalone_python_mechanization": False,
            "meta_validation_only": False,
            "incoming_edge_count": 3,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Unit tests of support and re-housing on quivers with four places.",
            "Boundary unit tests of the support statements on the quiver with no occurrence.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-102 and DER-331.",
            "Receipt integration tests on docs/wdp_beginning_verification.json.",
            "Admission integration tests for S0_lean_core_host.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
            "Full mutation suite execution via tests/test_beginning_mutations.py.",
        ],
        "missing_mutation_tests": [
            "Definition mutants of IsEnd, Supported, beginningBill, HasThird and HasSecondEdge.",
            "Lean theorem removal tests on WitnessedDifference.Beginning.",
        ],
    },
}
ADV1_WDP_CRITIQUES.update(_BEGINNING_ADV1)
ADV2_WDP_NODES.update(_BEGINNING_ADV2)


# Wave T2a of the TFQM and PFP Rust integration (2026-11-11): seven nodes.
_TFQM_PFPRUST_T2A_ADV1 = {
    "DER-257": {
        "soundness": "Carried across 102 Lean theorems in TsirelsonOperatorSOS.lean with at most propext and Quot.sound (no Classical.choice). The operator identities are hand-written rewrite chains from the ring laws with ac_rfl for additive rearrangement; the model laws of Mat2 and Rt2 are entrywise ring identities; the Z[zeta_8], Pauli and rational fixtures are decided by decide. Vulnerability: the state theorems are stated for integer-valued functionals, and a Q-algebra has no nonzero such functional, so on rational or complex matrix rings they say nothing; the operator certificate itself holds in every ring with a star map. The Z[zeta_8] part is decided entry by entry and is not an instance of the abstract theorems.",
        "prose_vs_code": "The sources state 8I - S^2 PSD and (Tr rho S)^2 <= Tr(rho S^2) <= 8 over C in every finite dimension and check the identity on exact instances. The Lean code carries the identity as an exact sum of hermitian squares in any ring with a star map (with a certificate that needs neither i nor 1/2), and the state bound only for integer-valued positive functionals; it builds no positivity order and no complex numbers. The Z[zeta_8] SOS is decided after scaling by 2 or 4.",
        "boundaries_assumptions": "Boundary conditions: commutative model Int (S = +-2, commutators zero); noncommutative model M2(M2(Z)) with nonzero commutators where v^T S^2 v = 8 v^T v (the square bound is attained); phi(1) = 0 (the zero functional, handled inside cauchy_schwarz without a positivity hypothesis on phi(1)); a non-involution (a0 = 2) and non-commuting legs (a0 = Z, b0 = X) where Landau fails; a non-hermitian involution where the sum of squares and the state value bound fail (hermiticity_needed); Alice settings that neither commute nor anticommute, where p' != p (perm_words_differ). Unstated assumption made explicit: the legs commute as a hypothesis; no tensor product is constructed in the abstract part.",
        "missing_unit": "Unit: (1) Lean statement that phi(S)^2 < 8 phi(1)^2 strictly for integer-valued phi with phi(1) != 0 (8 d^2 is not a square), which needs the irrationality of sqrt 2; (2) a Q-valued positive functional on a Q-algebra with the same bound.",
        "missing_integration": "Integration: (1) seam between zeta8_bridge and ComponentQuantum.sos_identity as a derived theorem (sos_identity times 2 equals zeta8_sos_integral after the embedding), rather than two decided identities; (2) a StarRingLaws instance on Z8 and Mat2 (Mat2 Z8), so that zeta8_landau follows from landau_identity; (3) a scaled form of tsirelson_state_value (b_j^2 = k^2) that applies to the rational instance.",
        "missing_e2e": "End-to-End: replay that reads a declared tensor model (density matrix and four local observables over Q(i)), runs certify_operator_model in scripts/check_tsirelson_sos.py and checks the slack values against tsirelson_state_square on the same integer-scaled data.",
        "missing_mutation": "Mutation: 27 statement mutations fail to compile (tests/test_tsirelson_operator_sos_mutations.py), each with the declaration where the first error must land; each mutant is compiled on the module cut at the next section header. 9 are decide mutants (classical value 0, Pauli square bound not tight, Z[zeta_8] Landau constant, Z[zeta_8] SOS constant, Bell eigenvalue, rational CHSH value, Z[zeta_8] setting square, Z[zeta_8] integral SOS constant, Z[zeta_8] bridge factor): the first error is a decide failure. 18 are refute mutants (Landau value 3, Landau commutator sign, Landau without a0^2 = 1, Landau without a0 b0 = b0 a0, certificate sign flipped, sqrt 2 identity with one s S term, Cauchy-Schwarz without phi(1), state square bound 7, state value bound with phi(1) unsquared, PR refusal concluding phi(1) = 1, parallelogram coefficient, quadratic step without the parallelogram relation, vector bound halved, tsirelson_sos with constant 7, tsirelson_sos without star a0 = a0, star_sos_words with star(1 + p) = 1 + p, star_chsh without a0 b0 = b0 a0, tsirelson_state_value without star a0 = a0), each with an example (H : mutated statement) : False on Int, M2(Z), M2(M2(Z)), the permutation model or Z[sqrt 2]. Not yet covered by a countermodel: the 8 -> 7 constant of tsirelson_state_value (an integer vector state with ratio above 7 exists but its positivity proof is not built), and hermiticity in tsirelson_state_square.",
    },
    "DER-258": {
        "soundness": "52 Lean theorems in NoCloningStorage.lean; every one depends on at most propext and Quot.sound. Vulnerability: the cloning theorems assume Gram preservation and exact cloning of two given inputs; they do not model approximate cloning, ancillas beyond the blank, or channels on density matrices. The storage bound is over Int with cleared denominators, so it covers rational data only.",
        "prose_vs_code": "The legacy prose says non-orthogonal pairs cannot be cloned by any linear unitary and that the optimal qubit cloning fidelity is 5/6. The Lean carries the Gram obstruction for any map preserving the two-input Gram matrix and an exact storage bound; the 5/6 value is a cited formula evaluated in Python, and broadcasting is cited.",
        "boundaries_assumptions": "Boundary conditions: zero vectors (handled, overlap 0), unequal lengths (refuted by mutation M10), zero blank (refuted by M27), zero-probability letters (refined_storage_attains), zero effect trace (refuted by M18). Unstated assumption made explicit: 2 x 2 positivity is read as nonnegative diagonal and determinant; the measure-and-prepare form of storage is taken from the source; the six-state no-cloner quantifies over Int-valued Psi = 2 Phi on integer real matrices only.",
        "missing_unit": "Unit: (1) Lean theorem that every orthogonal family is clonable by some Gram-preserving map (the converse of no_cloning_pair); (2) a Lean statement of the storage bound over the constructive Q of FiniteHermitianization instead of cleared Int data.",
        "missing_integration": "Integration: seam test between this node and TFQ-0651 (CertifiedPreservers.transition) stating t(1 - t) = 0 for normalised rays over GaussianRat.",
        "missing_e2e": "End-to-End: replay of the PFP classical_storage.rs certificates (survival, gap, slacks) from the Lean fixtures by a single exporter, instead of two independent recomputations.",
        "missing_mutation": "Mutation: weaken PrepPSD in slack_nonneg to its diagonal part only (the effect determinant is covered by M26, each positivity half of storage_bound by M8 and M23).",
    },
    "DER-259": {
        "soundness": "80 Lean theorems in LocalTomographyTensor.lean; every one depends on at most propext and Quot.sound (2 on none). Vulnerability: all matrix data are integer or Gaussian-integer numerators of rational data; positivity is given by explicit Gram or Lagrange identities, never by eigenvalues; the separability statement covers finite nonnegative integer mixtures of unnormalised product projectors, which is the cleared form of rational mixtures, not the closed real cone.",
        "prose_vs_code": "The legacy prose states the selection d = 0 or d = 2 (unrestricted) and d = 2 for d > 0; the source states the selection for multiplicativity over all n, m >= 2 (via n = m = 2); K_mul_iff adds the iff for each fixed pair and the explicit identity (dimension_identity). For d in {1, 2} the count equality is equivalent to the products filling the composite (cited, not stated). The source's displayed computation of the witness on the dephased Bell mixture gives 1/4, an arithmetic slip that its own note corrects; the Lean carries 0 (bell_mixture_collision). The legacy Pauli Y statement is carried for every integer R with R^2 = k^2 I, k != 0, with no symmetry assumed (no_real_pauli_y). The legacy bilinear interface requires two symmetric factors and homogeneity; the Lean carries one symmetric factor (real_product_orthogonality) and derives homogeneity from additivity over Int (additive_int_linear).",
        "boundaries_assumptions": "Boundary conditions: n = 1 or m = 1 (K_trivial_factor; mutation M3 refutes dropping n >= 2), d = 0 (mutation M7), c = 0 in bell_not_separable (M18), k = 0 in uniform_table_entangled (M20), q = 0 in psiU_product_iff and phase_gate_entangles (M25, M32), non-unitary V in no_signalling (M24), k^2 I square condition in no_real_pauli_y (M33), Kraus sum in no_signalling_channel (M37), d = 0 in der72_case (M40), u = 1 in phase_gate_entangles (M44). Unstated assumption made explicit: the composite pairing tr(rho (A (x) B)) is declared as composite_tensor_pairing_admission and is not derived.",
        "missing_unit": "Unit: (1) a Lean statement of the quaternion span ranks (6, 28, 31, 28, 6), now only in scripts/check_local_tomography.py; (2) the doubled hidden-coordinate countermodel to L in Lean (Python only); (3) Lean statements for the product fiducial frames, the two-qubit tomographic basis determinant and the Tiles certificate; (4) the range-criterion lemma for Tiles; (5) the equivalence of the count equality with product spanning for d in {1, 2}.",
        "missing_integration": "Integration: seam test between this node and DER-62 (GaussianIntQuantumReadout) so that GI here and GaussianInt there are shown isomorphic; seam with TFQ-0695 import5 showing the sum-type split there is the rival excluded by the delta law here.",
        "missing_e2e": "End to end: no test replays the full chain from the count table through the real witness to the complex fix (sigma_y) with one receipt; the receipt docs/wdp_local_tomography_tensor_verification.json is proposed, not generated.",
        "missing_mutation": "Mutation: 44 statement mutations (34 refuted by explicit counterexamples, 10 by decide) all fail to compile; not yet mutated: the Gram identity rho_gram, the linearity lemmas gtr4_add and ptraceB_add, and det2_mul.",
    },
    "DER-260": {
        "soundness": "38 Lean theorems in PauliStrings.lean (axiom tally {\"{propext}\": 35, \"{Quot.sound, propext}\": 3}); every one depends on at most propext and Quot.sound, no Classical.choice. Main statements: act_mul, act_faithful, act_neg, mul_swap, mul_assoc, mul_ident_left, mul_ident_right, mul_self, adj_eq_self_iff, symp_mul_right, symp_mul_left. Vulnerability: a string is symbolic data read through act; the dense matrix is recovered only per basis state, and there are no linear combinations of strings, so sums of operators are not expressible here.",
        "prose_vs_code": "Node statement follows the module docstring. Restatement against the legacy sources: the legacy builds dense GaussianRat matrices by Kronecker products and compares them numerically for small n; here a string stays symbolic, the product is tied to the matrix product by act_mul and act_faithful for every length, and the sign rule is the symplectic form.",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host; the carrier (Fin 4, List Bool, List Bool) read as i^p X^x Z^z with Y = i X Z, Z = diag(1,-1) and basis bit true as the second basis vector; DecidableEq. Boundary cases: length 0 (ident 0 is the scalar 1); lists of unequal length are allowed by the definitions (the operations truncate to the shorter list), and every law that needs equal lengths takes Sized hypotheses, each shown necessary by a mutation refutation (mul_assoc without each one, mul_ident_left/right, act_faithful without either, act_mul without the state length).",
        "missing_unit": "Unit: (1) linear combinations of strings as a carrier, with the trace form; (2) the Clifford group action on strings by conjugation; (3) a dense-matrix reading lemma for every n (act gives it per basis state).",
        "missing_integration": "Integration: seam tests replaying GaussianIntQuantumReadout.xz_anticommutation and ComponentQuantum.pauli_relations through ofWord and act.",
        "missing_e2e": "End-to-End: receipt regeneration for docs/wdp_pauli_strings_verification.json after PauliStrings becomes a lakefile root, then DAG validation; PauliStrings must be registered before CarJordanWigner.",
        "missing_mutation": "Mutation: the 22 statement mutants each name their failing declaration and carry a decide failure or a compiled refutation; the definitions mul, act, adj, herm and symp are pinned by carrier_fixtures, so a definition change breaks it. Open: a definition-mutation run that edits mul and act and confirms the fixtures fail.",
    },
    "DER-261": {
        "soundness": "66 Lean theorems in CarJordanWigner.lean (axiom tally {\"{propext}\": 25, \"{Quot.sound, propext}\": 29, \"none\": 12}); every one depends on at most propext and Quot.sound, no Classical.choice. Main statements: jw_symp, jw_clifford, parityProd_eq, parity_act, parity_anticomm, parity_comm_bilinear, even_sector_card, odd_sector_card, car_anticommute_ne, car_square_zero, car_mixed_eq, car_matrix, car_matrix_same, number_op, low_cre_transpose, two_lowering, two_raising, lowering_gauss, raising_gauss, matOf_comp_two, matOf_comp_three, stringless_first_failure, superselection_countermodel, star_exchange, y_junction_exchange, path_no_exchange. Vulnerability: the operators are finite data read through act (Pauli strings, from PauliStrings) and the sign rule op (occupation lists); the dense-matrix reading is per basis state, with composition as matrix product decided only for two and three modes (matOf_comp_two, matOf_comp_three), and linear combinations of strings are not a carrier, so {gamma_a, gamma_b} = 2 delta I is stated as square = I plus anticommutation, and CAR per basis state.",
        "prose_vs_code": "Node statement follows the module docstrings. Restatements against the legacy sources: the legacy checks n <= 3 or n <= 4 numerically with dense GaussianRat matrices, here the Clifford, parity and CAR relations hold for every n; c_j has integer entries, so CAR needs no 1/2 and only the Majorana link is scaled (2 c_j); the first-failure index (0,2) is 0-based; the parity product is ordered by mode; the superselection countermodel uses J = 2 rho; the Y-junction exchange sign, set by fiat in the legacy, is the computed CAR product; the 64-gauge loop is a telescoping fact. Volume square, chirality, span and minimal central projections are Python checks over Q(i).",
        "boundaries_assumptions": "Admissions and chosen conditions: S0_lean_core_host; the Pauli-string carrier of PauliStrings; occupation lists with true = occupied, site 0 = mode 0 = most significant matrix index; the Jordan-Wigner ordering; length hypotheses where lists could differ in length; GaussInt as Int x Int; DecidableEq. Boundary cases: n = 0 (jw 0 = identity on no sites), modes outside the list (op returns none), lists of unequal length (act_faithful and lowering_gauss need the length hypotheses, shown by the mutation refutations). Not carried: an abstract Clifford-algebra identification, the exterior-algebra Fock construction, spin-statistics, a physical superselection postulate, Majorana braids and the Kitaev chain.",
        "missing_unit": "Unit: (1) a Lean volume-element sign (-1)^(n(n-1)/2) on Pauli strings (Python only); (2) a Lean statement of the full span of the Clifford monomials; (3) a lemma matOf (comp f g) = matMul (matOf f) (matOf g) for every n (decided here for n = 2 and n = 3, all pairs).",
        "missing_integration": "Integration: seam tests replaying the Python Clifford families against jw on Pauli strings through act, connecting TFQ-0616's 8x8 matrix to the three-mode sign-rule matrices, and a Lean lemma matOf (comp f g) = matMul (matOf f) (matOf g) for every n (decided here for n = 2 and n = 3, all pairs).",
        "missing_e2e": "End-to-End: receipt regeneration for docs/wdp_car_jordan_wigner_verification.json after PauliStrings and CarJordanWigner are lakefile roots (PauliStrings first), then DAG validation.",
        "missing_mutation": "Mutation: the 41 statement mutants each name their failing declaration and carry a decide failure or a compiled refutation; the sign rule op is pinned by op_fixtures and mask_rule_matches, so a definition change breaks them. Open: a definition-mutation run that edits op and comp and confirms the fixtures fail.",
    },
    "DER-262": {
        "soundness": "52 Lean theorems in DropOneImports.lean; every one depends on at most propext and Quot.sound. Vulnerability: every carrier is finite or integral with cleared denominators, so only rational and Gaussian-rational data are covered; the countermodels are in dimension two (and four for the realification blocks) and say nothing about other dimensions.",
        "prose_vs_code": "The legacy prose speaks of real square roots, unitary or antiunitary inducers, a U(1) selector that forces C, and derivations of M_n. The Lean carries rational (not real) non-existence, all Gaussian-rational square roots, a unitary obstruction through 3 = 3 (a^2 + b^2) descent and an arithmetic-free antilinear obstruction, finite facts on three 2-dimensional integer algebras, and derivations at d = 2 only. The derivation and realification sections are supporting positive facts at d = 2, not drop-one witnesses; gaussian_ring_endo is narrower than the source, where continuity forces conjugation.",
        "boundaries_assumptions": "Boundary conditions: zero vectors in the ray countermodel (handled: T 0 = 0 and the orthogonality equivalence holds with zero inputs); the zero scalar in condConj_ray (the image is zero); n = 0 in every cleared statement (excluded by hypothesis, and the mutation test shows the hypothesis is needed). Unstated assumption made explicit: the Hermitian form is conjugate-linear in the first argument; the dilation ancilla is prepared at false.",
        "missing_unit": "Unit: (1) a Lean statement that no Gaussian-rational quarter step of the swap exists (the Z[zeta_8] existence is carried, the exclusion is not); (2) derivations of M_3 on nine matrix units.",
        "missing_integration": "Integration: seam with RationalUnitaryReachability (DER for TFQ-0623): normalise a general transition-preserving similarity F^H F = d I to a unitary exactly when d is a sum of two rational squares, and apply it to F3 and to the Hadamard (d = 2).",
        "missing_e2e": "End-to-End: a replay that takes the QM-207..211 proxy models of scripts/check_drop_one_imports.py and the Lean witnesses together, checking that each Lean countermodel is the matrix the Python proxy uses.",
        "missing_mutation": "Mutation: replace the cleared factor 2 in hamiltonian_generator by 1 and confirm the statement fails on the commutator derivation of F3.",
    },
    "DER-263": {
        "soundness": "120 Lean theorems in ShadowPhaseBlindDescent.lean; every one depends on at most propext and Quot.sound (90 on both, 19 on propext only, 3 on Quot.sound only, 8 on none). Vulnerability: every carrier is Int or Z[i] with cleared denominators, so the statements cover rational and Gaussian-rational data only; the phase average is a finite list sum, not a Haar integral; channel statements (Kraus, Choi, CPTP) are exact Python checks, not Lean.",
        "prose_vs_code": "The sources state descent for complex linear maps, a phase average that dephases exactly when the group separates coordinates, Hilbert-space fibres equal to phase classes, the forget law as U(K)U(L), a non-product adaptive fixture and amplitude damping with gamma = 9/25. The Lean carries descent over Int and Z[i], dephasing as a sufficient condition for any zero-sum unit list, fibres as rays (phase classes only at equal totals), the law U(L o K) = U(L) U(K), the source adaptive fixture as differing from each continuation plus a separate reset countermodel for non-product form; Python carries decay probability 16/25.",
        "boundaries_assumptions": "Boundary conditions: zero vectors (kept as their own point in RayEq; M10 and M11 drop the nonzero totals), empty sums (n = 0 in fsum and fnSum), unhit report blocks (descends_iff_lumpable needs no representative), the trivial phase list (does not dephase), signed and leaky kernels (refused in Python). Unstated assumption made explicit: the descent tests quantify over all inputs with equal squares, including the i twist over Z[i]; the decoherence residual needs Hermitian D (M17) and the additivity needs only Re D_jk = 0 (no Hermitian premise).",
        "missing_unit": "Unit: (1) Lean statement of the converse of phase_average_dephases (dephasing forces a separating list); (2) a Lean statement of the measure-and-prepare lift and the Choi diagonal over Gaussian rationals; (3) a general-n statement that a stochastic matrix with stochastic left inverse is a permutation.",
        "missing_integration": "Integration: seam between descends_iff_lumpable and ClassicalPackage lumpability fixtures (TFQ-0687) by instantiating the general statement on those tables; seam between population_action and the PFP population_shadow.rs fixtures replayed from Lean values.",
        "missing_e2e": "End-to-End: receipt regeneration for docs/wdp_shadow_phase_blind_descent_verification.json and a single exporter that feeds the Lean fixture values (337/288, 196, D = [[2,1],[1,3]]) to the Python check instead of two independent recomputations.",
        "missing_mutation": "Mutation: 42 statement mutations fail to compile (tests/test_shadow_phase_blind_descent_mutations.py), each with the declaration where the first error must land: 11 decide mutants on finite fixtures and 31 refute mutants, each refute mutant with an example (H : mutated statement) : False compiled against the unmutated module. Every key theorem has at least one mutant (38 of 38 key theorems named as the first-error declaration). Covered forms: 'always descends' for the Int, Z[i] and lumpability criteria; dropped hypotheses of every main theorem with hypotheses (contraction, rays, equal totals, sparsity, weak decoherence, Hermitian residual, mixtures, weight totals, local instruments, signed bound, Markov descent and forgetting); wrong factors (Rademacher, phase readout, inner product, forget law, signed bound N for 2N); off-diagonals kept in dephasing; the zero clause dropped in the unit-factor statement; flipped fixtures. Not yet covered: mutations of the infrastructure lemmas (fsum, fprod, fnSum algebra) and of the bookkeeping lemmas report_state_iff, blockRow_row_mass and lumpT_descends except through the theorems that use them; the mutation of the sum convention inside forget_law (the order swap is ill-typed at unequal sizes).",
    },
}

_TFQM_PFPRUST_T2A_ADV2 = {
    "DER-257": {
        "id": "DER-257",
        "code": "WDP-TSIRELSON-OPERATOR-SOS",
        "layer": "6_WDP_CANONICAL_REPLAY_AND_BRIDGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Tsirelson by an Operator Sum of Hermitian Squares: Landau Identity and 8 - S^2 as Squares in Any Ring with a Star Map, the State Bound for Integer Positive Functionals, the Z[zeta_8] Certificate and the Parallelogram Form",
        "current_coverage": {
            "lean_theorems_count": 102,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_tsirelson_operator_sos_mutations.py",
                "scripts/check_tsirelson_sos.py",
                "tests/test_tsirelson_sos.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 5,
            "outgoing_edge_count": 1,
        },
        "missing_unit_tests": [
            "Boundary unit tests at the smallest carrier each hypothesis of WitnessedDifference.TsirelsonOperatorSOS allows.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-84, DER-85, OWE-01, TFQ-0595, TFQ-0661.",
            "Receipt integration tests on docs/wdp_tsirelson_operator_sos_verification.json.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
        ],
        "missing_mutation_tests": [
            "Lean theorem removal tests on WitnessedDifference.TsirelsonOperatorSOS.",
        ],
    },
    "DER-258": {
        "id": "DER-258",
        "code": "WDP-NO-CLONING-CLASSICAL-STORAGE",
        "layer": "3_FINITE_OBSTRUCTION_AND_GAUGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "No-Cloning Gram Obstruction over Z[i], Additive and Six-State No-Cloning, and the Sharp 3/4 Bound for Classical Storage of a Qubit",
        "current_coverage": {
            "lean_theorems_count": 52,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_no_cloning_storage_mutations.py",
                "scripts/check_no_cloning_storage.py",
                "tests/test_no_cloning_storage.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 5,
            "outgoing_edge_count": 2,
        },
        "missing_unit_tests": [
            "Boundary unit tests at the smallest carrier each hypothesis of WitnessedDifference.NoCloningStorage allows.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-62, OWE-01, TFQ-0651, TFQ-0694, TFQ-0695.",
            "Receipt integration tests on docs/wdp_no_cloning_storage_verification.json.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
        ],
        "missing_mutation_tests": [
            "Lean theorem removal tests on WitnessedDifference.NoCloningStorage.",
        ],
    },
    "DER-259": {
        "id": "DER-259",
        "code": "WDP-LOCAL-TOMOGRAPHY-TENSOR-COMPOSITION",
        "layer": "3_FINITE_OBSTRUCTION_AND_GAUGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Local-Tomography Dimension Identity for All n, m, the Real Y (x) Y Witness, Pauli Y Needs i, Bell Witness and Entangling Phase over Z[i], No Signalling, Tensor-Premise Countermodels, and the Kronecker Interface on Bool x Bool",
        "current_coverage": {
            "lean_theorems_count": 80,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_local_tomography_tensor_mutations.py",
                "scripts/check_local_tomography.py",
                "tests/test_local_tomography.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 4,
            "outgoing_edge_count": 1,
        },
        "missing_unit_tests": [
            "Boundary unit tests at the smallest carrier each hypothesis of WitnessedDifference.LocalTomographyTensor allows.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-62, DER-72, OWE-01, TFQ-0695.",
            "Receipt integration tests on docs/wdp_local_tomography_tensor_verification.json.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
        ],
        "missing_mutation_tests": [
            "Lean theorem removal tests on WitnessedDifference.LocalTomographyTensor.",
        ],
    },
    "DER-260": {
        "id": "DER-260",
        "code": "PFP-TFQM-PAULI-STRING-CARRIER",
        "layer": "6_WDP_CANONICAL_REPLAY_AND_BRIDGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Pauli Strings over Bool with Phases in Fin 4: Faithful Signed-Monomial Action, Symplectic Commutation Sign and Group Laws for Every Length",
        "current_coverage": {
            "lean_theorems_count": 38,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_pauli_strings_mutations.py",
            ],
            "standalone_python_mechanization": False,
            "meta_validation_only": False,
            "incoming_edge_count": 3,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Boundary unit tests at the smallest carrier each hypothesis of WitnessedDifference.PauliStrings allows.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-62, OWE-01, TFQ-0661.",
            "Receipt integration tests on docs/wdp_pauli_strings_verification.json.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
        ],
        "missing_mutation_tests": [
            "Lean theorem removal tests on WitnessedDifference.PauliStrings.",
        ],
    },
    "DER-261": {
        "id": "DER-261",
        "code": "PFP-TFQM-CAR-JORDAN-WIGNER-PARITY",
        "layer": "6_WDP_CANONICAL_REPLAY_AND_BRIDGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "CAR and Jordan-Wigner Parity for Every Number of Modes on Pauli Strings, with Stringless and Superselection Countermodels and the Star-Graph Exchange Sign",
        "current_coverage": {
            "lean_theorems_count": 66,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_car_jordan_wigner_mutations.py",
                "scripts/check_car_jordan_wigner.py",
                "tests/test_car_jordan_wigner.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 6,
            "outgoing_edge_count": 1,
        },
        "missing_unit_tests": [
            "Boundary unit tests at the smallest carrier each hypothesis of WitnessedDifference.CarJordanWigner allows.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-260, DER-330, DER-75, OWE-01, TFQ-0616, TFQ-0686.",
            "Receipt integration tests on docs/wdp_car_jordan_wigner_verification.json.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
        ],
        "missing_mutation_tests": [
            "Lean theorem removal tests on WitnessedDifference.CarJordanWigner.",
        ],
    },
    "DER-262": {
        "id": "DER-262",
        "code": "WDP-DROP-ONE-DYNAMICS-FIELD-IMPORTS",
        "layer": "3_FINITE_OBSTRUCTION_AND_GAUGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Drop-One Witnesses for the Dynamics and Field Imports: Four Gaussian Half Steps of the Toggle and None over Q, a Transition-Preserving F3 Induced by No Unitary, a Conditional-Conjugation Ray Countermodel, Four Collapse Dilations, Inner Derivations at d = 2, the Complex Carrier and Realification",
        "current_coverage": {
            "lean_theorems_count": 52,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_drop_one_imports_mutations.py",
                "scripts/check_drop_one_imports.py",
                "tests/test_drop_one_imports.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 10,
            "outgoing_edge_count": 1,
        },
        "missing_unit_tests": [
            "Boundary unit tests at the smallest carrier each hypothesis of WitnessedDifference.DropOneImports allows.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from DER-61, OWE-01, TFQ-0615, TFQ-0618, TFQ-0623, TFQ-0651, TFQ-0661, TFQ-0686, TFQ-0695, TFQ-1027.",
            "Receipt integration tests on docs/wdp_drop_one_imports_verification.json.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
        ],
        "missing_mutation_tests": [
            "Lean theorem removal tests on WitnessedDifference.DropOneImports.",
        ],
    },
    "DER-263": {
        "code": "WDP-CLASSICAL-SHADOW-PHASE-BLIND-DESCENT",
        "layer": "3_FINITE_OBSTRUCTION_AND_GAUGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Classical Shadow and Phase-Blind Descent: Row-Sparse Descent over Int and Z[i], Population-Kernel Composition Defect, Phase Averages as Dephasing, l1 Contraction, Decoherence Residual, Instrument Forgetting and Lumpability",
        "current_coverage": {
            "lean_theorems_count": 120,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "tests/test_shadow_phase_blind_descent_mutations.py",
                "scripts/check_shadow_descent.py",
                "tests/test_shadow_descent.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 7,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": [
            "Boundary unit tests at the smallest carrier each hypothesis of WitnessedDifference.ShadowPhaseBlindDescent allows.",
        ],
        "missing_integration_tests": [
            "Upstream integration tests from OWE-01, TFQ-0686, TFQ-0687.",
            "Receipt integration tests on docs/wdp_shadow_phase_blind_descent_verification.json.",
        ],
        "missing_end_to_end_tests": [
            "End-to-end receipt regeneration and verification.",
        ],
        "missing_mutation_tests": [
            "Lean theorem removal tests on WitnessedDifference.ShadowPhaseBlindDescent.",
        ],
        "id": "DER-263",
    },
}
ADV1_WDP_CRITIQUES.update(_TFQM_PFPRUST_T2A_ADV1)
ADV2_WDP_NODES.update(_TFQM_PFPRUST_T2A_ADV2)


# Spine rungs 3 and 4 (2026-11-12): naturals from succession (DER-500), Kraft and the integer
# source coding bound (DER-501, DER-502), and the two obligations DER-500 leaves (OWE-250, OWE-251).
_SPINE_R34_ADV1 = {
    "DER-500": {
        "soundness": "Verified across 79 Lean theorems in WitnessedDifference.SuccessionNaturals (67 with no axiom, 9 with propext, 3 with propext and Quot.sound; no Classical.choice). iter_bijective_iff quantifies over every pointed step structure. The module characterises the naturals and does not construct them: iteration is indexed by the host Nat and histories are host Lists, so natSucc_isSuccession and unitHistory_isSuccession restate properties of host types. Plus and Corr are relations shown total and single-valued under stated clauses; no function on an abstract carrier is defined and no inverse of the iterate map is built. Each price is one named countermodel: it shows the clause does not follow from the other two, not that it is the weakest clause that would do. The step is a hypothesis of every theorem.",
        "prose_vs_code": "Node statement follows the module docstring. 'Bijection' is injective plus surjective on iter. 'The law is forced by the step' is plus_unique_law: an operation with the two laws agrees with Plus where Plus holds; where Plus has no value (twoChain) it says nothing. The node's one minimum (carrier size 2 for O and M without I, among carriers of 1 to 4 elements, cost the number of elements) is a Rust finite check and a Python count, not a Lean statement. The Python check reads the clauses on finite tables whose step may be undefined; that reading is the check's own and is not a Lean statement.",
        "boundaries_assumptions": "Admissions: S0_lean_core_host (Nat as index, List as histories, the host's induction behind natSucc_minimal and unitHistory_minimal). OWE-07 stays open: nothing derives that a step exists or that anything happens next. Not carried: an index or histories built without the host (OWE-250), recursion and the sum as functions (OWE-251), multiplication, order, a reason why occurrences are of one kind (unitHistory chooses Unit), any physical reading of an occurrence. The edges to DER-139 and DER-149 are readings; no theorem links the modules.",
        "missing_unit": "Unit: (1) plus_assoc and plus_cancel_right instantiated on twoChain, which is Coherent and not Minimal; (2) a countermodel with O alone, to read off which laws O alone leaves standing; (3) corr_bijective instantiated between unitHistory and natSucc as a named statement.",
        "missing_integration": "Integration: (1) A seam from history and steps to DER-333's beginning, which OWE-250 names; (2) a theorem, or a recorded refusal, linking the count of DER-139 or the unique length of DER-149 to iter; (3) the commutative cancellative structure that the edge to DER-60 describes, as an instance.",
        "missing_e2e": "End-to-End: (1) Cross-check of one count of the Python check (k! tables with the three clauses on k elements) against a Lean statement; (2) receipt regeneration, the Python check and the Rust check in one run.",
        "missing_mutation": "Mutation: (1) Lean mutants that drop one clause from iter_bijective_iff, plus_total, plus_cancel_left and plus_conical; (2) mutants of the countermodel tables in the Rust check.",
    },
    "DER-501": {
        "soundness": "Verified across 24 Lean theorems in Computation.SourceCoding (1 with no axiom, 6 with propext, 17 with propext and Quot.sound; no Classical.choice). kraft quantifies over every list of Bool words with lengths at most L; kraft_converse builds kraftCode and shows it prefix-free with the given labelled lengths up to the order of the list. The comparison class is prefix-free codes over two marks. McMillan's inequality is not derived, so the Kraft sum is not shown to bound uniquely decodable codes that are not prefix-free. prefix_decode_unique says a concatenation determines the sequence of codewords; no decoder is defined or run.",
        "prose_vs_code": "Node statement follows the module. The Kraft sum is the natural number sum of 2^(L - l) at a chosen level L that bounds the lengths, not the rational sum of 2^(-l); that the condition does not depend on L is not a Lean theorem (the Python check compares the two forms at its bounds). PrefixFree is by position, so a word listed twice is refused. kraft_iff is on length vectors up to permutation. The receipt covers the whole module and is shared with DER-502.",
        "boundaries_assumptions": "Admissions: S0_lean_core_host; toBits and ofBits of Computation.BinaryCoding (DER-184). Chosen: the alphabet Bool, finite lists of words, a level L. Not carried: alphabets of other sizes, infinite codes, uniquely decodable codes that are not prefix-free, the case of equality in Kraft, any cost of building or running a code. No physical reading.",
        "missing_unit": "Unit: (1) kraftL (L + 1) ls = 2 * kraftL L ls for lengths at most L, so feasibility does not depend on the level; (2) equality in kraft exactly when no word can be added; (3) kraft_converse on a source with repeated labels and with the empty list.",
        "missing_integration": "Integration: (1) The fixed-width code of DER-184 as kraftCode on equal lengths; (2) a list of the items of OWE-59 that this node narrows and those it leaves.",
        "missing_e2e": "End-to-End: (1) A decoder function with a round-trip theorem, run on the fixture code 0, 10, 11; (2) cross-check of the number of prefix-free codes at level 2 in the Python check (26) against a decided Lean statement.",
        "missing_mutation": "Mutation: (1) Lean mutants: PrefixFree that lets a word occur twice, kraft without the bound on lengths, canon without the sort; (2) mutants of the canonical code in the Rust check.",
    },
    "DER-502": {
        "soundness": "Verified across 38 Lean theorems in Computation.SourceCoding (12 with no axiom, 5 with propext, 21 with propext and Quot.sound; no Classical.choice). The floor is single-shot and over integer counts: one list of positive counts, one codeword per letter, cost sum n_i l_i. Lean holds the natural-number inequality n^n <= 2^cost * prod n_i^n_i and no entropy, logarithm or real number; the passage to H <= average length is prose. The comparison class is prefix-free codes (source_coding_bound) and length vectors with Kraft sum at most 2^L (shannon_bound); without McMillan it is not a floor for every uniquely decodable code. Shannon lengths meet the floor within the factor 2^n and are not the least cost (fixture_three_one); no minimum is derived (no Huffman).",
        "prose_vs_code": "Node statement follows the module. 'H <= average length' and 'average length < H + 1' are readings of n^n <= 2^cost * prod n_i^n_i and 2^cost * prod n_i^n_i < 2^n * n^n. A source is a list of counts; no probability measure, no sequence of symbols and no encoder acting on a message appear. shannon_code_exists gives the code up to a permutation of the counts. The cases of equality are two fixtures and not a characterisation; the Python check reports equality exactly when n_i * 2^l_i = n at its bounds, and that is not a Lean statement.",
        "boundaries_assumptions": "Admissions: S0_lean_core_host; DER-501 for Kraft and its converse. Chosen: positive counts (fixture_zero_count shows the length search has no answer at a zero count), two marks, cost in bits of the coded letters. Not counted in the cost: the codebook, the counts, encoder and decoder running cost. Not carried: block coding, typical sets, any limit, real-valued entropy, irrational probabilities, channel coding, the exact minimum; these stay with OWE-59.",
        "missing_unit": "Unit: (1) Equality in shannon_bound exactly when n_i * 2^l_i = n for every i; (2) the bound for counts c * n_i compared with the bound for n_i; (3) shLen compared with a closed form on a decided table.",
        "missing_integration": "Integration: (1) The same inequality for the product of two count vectors, as a first block statement; (2) a Lean object for H on rational weights from the finite-probability modules, so the reading has a statement to refer to; (3) the uniform case of DER-184 for every 2^k and not only 8.",
        "missing_e2e": "End-to-End: (1) A concrete message coded with kraftCode on its own counts, decoded, and its length compared with both bounds; (2) cross-check of one count of the Python check against a decided Lean statement.",
        "missing_mutation": "Mutation: (1) Lean mutants: shannon_bound without the Kraft hypothesis, without positive counts, and shannon_lengths_cost with <= in place of <; (2) mutants of the constants in gibbs_two and amgm_step.",
    },
    "OWE-250": {
        "soundness": "Open obligation, no Lean statement. DER-500 indexes iteration by the host Nat and carries histories as host Lists. This node asks for an index and histories built from Codex data and shown to satisfy the three clauses, with the host Nat as a comparison target only. Nothing discharges it. The finite checks of DER-500 do not bear on it: they also count steps with host integers.",
        "prose_vs_code": "Statement in dag/derivation_dag.json and docs/codex_spine.md; no module exists for it. The partial results it names (iter_bijective_iff, unitHistory_isSuccession, count_unique) are theorems of DER-500 about host types.",
        "boundaries_assumptions": "Admission: S0_lean_core_host. Every carrier defined in Lean is a type of the host, so a discharge needs a stated criterion for what counts as built from Codex data; the node does not give one. It also needs the step, which stays supplied (OWE-07). Nat or List under another name does not discharge it.",
        "missing_unit": "Unit: (1) A criterion, checkable on a definition, for a carrier built from Codex data and not from the host.",
        "missing_integration": "Integration: (1) Histories built from DER-333's beginning and supplied occurrences, with the three clauses shown or refused.",
        "missing_e2e": "End-to-End: (1) The recovered structure used in place of Nat in one later node, with the host Nat only in a comparison theorem.",
        "missing_mutation": "Mutation: (1) A check that refuses a candidate carrier that is Nat or List renamed.",
    },
    "OWE-251": {
        "soundness": "Open obligation, no Lean statement. DER-500 shows Corr and Plus total and single-valued as relations and defines no function on an abstract carrier. The reason given, that core Lean without Classical.choice has no unique choice from Prop to Type, is prose: no Lean statement records that the Prop-valued minimality clause cannot yield the function.",
        "prose_vs_code": "Statement in dag/derivation_dag.json and docs/codex_spine.md; no module exists for it. On the concrete carriers of DER-500 (Nat, Fin, List Unit) the functions exist by the host's recursion; the obligation concerns the abstract structure only.",
        "boundaries_assumptions": "Admission: S0_lean_core_host. Two routes are named and neither is taken: a Type-valued eliminator as a further clause with its price, or a recorded proof that the Prop-valued clause cannot do it. Classical.choice or an added axiom of unique choice does not discharge it under the repository's axiom rule.",
        "missing_unit": "Unit: (1) A Type-valued recursion clause as a structure field, with Nat and List Unit as instances.",
        "missing_integration": "Integration: (1) The sum as a function under that clause, shown to agree with the relation Plus of DER-500.",
        "missing_e2e": "End-to-End: (1) Multiplication defined by the recursion and compared with Nat multiplication through Corr.",
        "missing_mutation": "Mutation: (1) A model, or a recorded argument, that separates the Prop-valued clause from the Type-valued one.",
    },
}

_SPINE_R34_ADV2 = {
    "DER-500": {
        "id": "DER-500",
        "code": "SPINE-R3-NATURALS-FROM-SUCCESSION-PRICED-COMPOSITION",
        "layer": "6_WDP_CANONICAL_REPLAY_AND_BRIDGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Naturals Recovered from Succession: Three Priced Clauses, the Forced Composition Law, and Counting as the Count of Occurrences",
        "current_coverage": {
            "lean_theorems_count": 79,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "scripts/check_succession_naturals.py",
                "tests/test_check_succession_naturals.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 2,
            "outgoing_edge_count": 6,
        },
        "missing_unit_tests": [
            "plus_assoc and plus_cancel_right instantiated on twoChain (Coherent, not Minimal).",
            "A countermodel with O alone.",
            "corr_bijective between unitHistory and natSucc as a named statement.",
        ],
        "missing_integration_tests": [
            "Seam from history and steps to DER-333's beginning.",
            "A theorem or recorded refusal linking DER-139 or DER-149 to iter.",
            "The commutative cancellative instance that the edge to DER-60 describes.",
        ],
        "missing_end_to_end_tests": [
            "Cross-check of one count of the Python check against a Lean statement.",
            "Receipt regeneration, the Python check and the Rust check in one run.",
        ],
        "missing_mutation_tests": [
            "Lean mutants dropping one clause from iter_bijective_iff, plus_total, plus_cancel_left, plus_conical.",
            "Mutants of the countermodel tables in the Rust check.",
        ],
    },
    "DER-501": {
        "id": "DER-501",
        "code": "INFO-KRAFT-PREFIX-CODES",
        "layer": "9_COMPUTATION_AND_COMPLEXITY",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Kraft's Inequality for Prefix-Free Binary Codes, Its Converse by the Canonical Code, and Unique Decoding",
        "current_coverage": {
            "lean_theorems_count": 24,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "scripts/check_source_coding.py",
                "tests/test_check_source_coding.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 2,
            "outgoing_edge_count": 2,
        },
        "missing_unit_tests": [
            "kraftL (L + 1) ls = 2 * kraftL L ls for lengths at most L.",
            "Equality in kraft exactly when no word can be added.",
            "kraft_converse with repeated labels and with the empty list.",
        ],
        "missing_integration_tests": [
            "The fixed-width code of DER-184 as kraftCode on equal lengths.",
            "The items of OWE-59 this node narrows and those it leaves.",
        ],
        "missing_end_to_end_tests": [
            "A decoder function with a round-trip theorem on the fixture code.",
            "Cross-check of the number of prefix-free codes at level 2 against a decided Lean statement.",
        ],
        "missing_mutation_tests": [
            "Lean mutants: PrefixFree letting a word occur twice, kraft without the length bound, canon without the sort.",
            "Mutants of the canonical code in the Rust check.",
        ],
    },
    "DER-502": {
        "id": "DER-502",
        "code": "INFO-INTEGER-SOURCE-CODING-BOUND",
        "layer": "9_COMPUTATION_AND_COMPLEXITY",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Single-Shot Source Coding over Integer Counts: n^n <= 2^(sum n_i l_i) * prod n_i^n_i for Prefix Codes, Met within One Bit per Symbol by Shannon Lengths",
        "current_coverage": {
            "lean_theorems_count": 38,
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "scripts/check_source_coding.py",
                "tests/test_check_source_coding.py",
            ],
            "standalone_python_mechanization": True,
            "meta_validation_only": False,
            "incoming_edge_count": 3,
            "outgoing_edge_count": 1,
        },
        "missing_unit_tests": [
            "Equality in shannon_bound exactly when n_i * 2^l_i = n for every i.",
            "The bound for counts c * n_i compared with the bound for n_i.",
            "shLen compared with a closed form on a decided table.",
        ],
        "missing_integration_tests": [
            "The inequality for the product of two count vectors.",
            "A Lean object for H on rational weights from the finite-probability modules.",
            "The uniform case of DER-184 for every 2^k.",
        ],
        "missing_end_to_end_tests": [
            "A concrete message coded with kraftCode, decoded, and its length compared with both bounds.",
            "Cross-check of one count of the Python check against a decided Lean statement.",
        ],
        "missing_mutation_tests": [
            "Lean mutants: shannon_bound without the Kraft hypothesis or positive counts; shannon_lengths_cost with <= in place of <.",
            "Mutants of the constants in gibbs_two and amgm_step.",
        ],
    },
    "OWE-250": {
        "id": "OWE-250",
        "code": "SPINE-R3-HOST-FREE-NATURALS",
        "layer": "6_OWED_BRIDGES",
        "bucket": "OWED",
        "status_detail": "OPEN_PROOF_OBLIGATION",
        "title": "Naturals Recovered without the Host's Nat as Iteration Index or the Host's List as Histories",
        "current_coverage": {
            "lean_theorems_count": 0,
            "python_checks": [],
            "standalone_python_mechanization": False,
            "meta_validation_only": False,
            "incoming_edge_count": 2,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": ["A checkable criterion for a carrier built from Codex data and not from the host."],
        "missing_integration_tests": ["Histories built from DER-333's beginning and supplied occurrences, with the three clauses."],
        "missing_end_to_end_tests": ["The recovered structure in place of Nat in one later node."],
        "missing_mutation_tests": ["A check that refuses Nat or List renamed."],
    },
    "OWE-251": {
        "id": "OWE-251",
        "code": "SPINE-R3-RECURSION-AND-SUM-AS-FUNCTIONS",
        "layer": "6_OWED_BRIDGES",
        "bucket": "OWED",
        "status_detail": "OPEN_PROOF_OBLIGATION",
        "title": "Recursion and the Sum on an Abstract Succession Structure as Functions rather than Relations",
        "current_coverage": {
            "lean_theorems_count": 0,
            "python_checks": [],
            "standalone_python_mechanization": False,
            "meta_validation_only": False,
            "incoming_edge_count": 2,
            "outgoing_edge_count": 0,
        },
        "missing_unit_tests": ["A Type-valued recursion clause as a structure field, with Nat and List Unit as instances."],
        "missing_integration_tests": ["The sum as a function under that clause, agreeing with the relation Plus of DER-500."],
        "missing_end_to_end_tests": ["Multiplication by the recursion compared with Nat multiplication through Corr."],
        "missing_mutation_tests": ["A model or recorded argument separating the Prop-valued clause from the Type-valued one."],
    },
}
ADV1_WDP_CRITIQUES.update(_SPINE_R34_ADV1)
ADV2_WDP_NODES.update(_SPINE_R34_ADV2)
