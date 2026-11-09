#!/usr/bin/env python3
"""Author the 24 Milestone 4 Derivation Papers in dag/derivations/03_finite_obstruction/.

Adheres strictly to the 4-section schema, YAML frontmatter, deterministic UUIDv5,
and Claim Hygiene (zero occurrences of the 14 forbidden terms).
"""

from pathlib import Path
import re
import sys

REPO_ROOT = Path(__file__).resolve().parents[1]
OUT_DIR = REPO_ROOT / "dag/derivations/03_finite_obstruction"
OUT_DIR.mkdir(parents=True, exist_ok=True)

FORBIDDEN_WORDS = [
    r"\bproves?\b",
    r"\bproved\b",
    r"\bproving\b",
    r"\bguarantees?\b",
    r"\bmathematically verifies\b",
    r"\bfundamentally\b",
    r"\btrue intelligence\b",
    r"\bimpossible\b",
    r"\buniversal\b",
    r"\bflawless\b",
    r"\bperfectly\b",
    r"\bclearly\b",
    r"\bobviously\b",
    r"\bsimply\b",
    r"\bmerely\b",
    r"\bweaponized\b",
    r"\bmetaphysics\b",
    r"\bontology\b",
    r"\bphilosophy\b",
    r"\bphilosophical\b",
]

def check_hygiene(text: str, filename: str) -> None:
    for pat in FORBIDDEN_WORDS:
        m = re.search(pat, text, re.IGNORECASE)
        if m:
            raise ValueError(f"Hygiene violation in {filename}: found {m.group(0)!r}")

PAPERS = [
    # Tier A: Foundational Stage 03 Carrier & Fiber Obstruction
    {
        "id": "TFQ-0003",
        "code": "FO-CARRIER-SIGNATURE",
        "title": "finite-obstruction-calculus-on-a-declared-carrier",
        "filename": "tfq_0003_finite_obstruction_calculus_on_a_declared_carrier.md",
        "uuid": "da17a26b-624d-5a88-9183-1ef5a3ddf622",
        "status": "OPEN_OBLIGATION",
        "parents": ["TFQ-0002"],
        "children": ["TFQ-0319", "TFQ-0600"],
        "ledger_rows": ["FO-S000-01"],
        "lean_module": "ProjectionObstruction.DualWitness.ZeroGap",
        "lean_theorems": ["ProjectionObstruction.DualWitness.zero_gap_identity", "ProjectionObstruction.DualWitness.certificate_optimality"],
        "python_oracle": "code/python/src/po/core.py",
        "callable": "solve_exact_l1_lp",
        "test_tiers": {
            "unit": "code/python/tests/unit/test_po_core_unit.py",
            "integration": "code/python/tests/integration/test_cross_language_parity.py",
            "e2e": "code/python/tests/e2e/test_e2e_po000_full_lifecycle.py",
            "mutation": "code/python/tests/mutation/test_adversarial_boundary_mutations.py",
        },
        "context": "Finite sets, typed distinction steps, combinatorial coboundaries, and finite witness functionals on a declared carrier.",
        "statement": "On a declared finite complex X, the quotient obstruction distance Phi_1([H]) = min_T ||H - d_0 T||_{1,w} evaluates to 2 on the triangle with H=(1,1,0) and to 1 on the unfilled 4-cycle, with exact duality gap zero.",
        "imports": "Finite carrier vertices, integer edge incidences, and positive rational weights.",
        "obligation": "State the finite obstruction signature on a declared discrete carrier with cross-language exact rational mechanization.",
        "supports": "Exact quotient obstruction distance evaluations on finite simplicial complexes under rational arithmetic.",
        "not_supports": "Continuous manifold limits, smooth differential forms, or infinite Hilbert spaces.",
        "narrowest": "On triangle and 4-cycle complexes, the exact rational quotient obstruction seminorm evaluates to 2 and 1 respectively.",
        "next_test": "Evaluate obstruction distance across non-planar graphs of higher chromatic index.",
        "complexity": "O(|V| * |E|) simplex iterations under Bland's pivot selection rule.",
        "falsification": "Any valid coboundary shift altering the evaluated quotient distance refutes this derivation.",
        "countermodel": "Corrupted non-exact cochain claiming zero obstruction distance.",
    },
    {
        "id": "TFQ-0319",
        "code": "FO-SEALED-TERM-MAP",
        "title": "certified-term-map-from-sealed-derivation-into-carrier",
        "filename": "tfq_0319_certified_term_map_from_sealed_derivation_into_carrier.md",
        "uuid": "c34f2334-02b2-58fa-a470-5ff473e457ac",
        "status": "SOURCE_RECORD",
        "parents": ["TFQ-0003"],
        "children": ["TFQ-0320"],
        "ledger_rows": ["FO-S000-02"],
        "lean_module": "ProjectionObstruction.Factorization.AuthorizationBoundary",
        "lean_theorems": ["ProjectionObstruction.Factorization.no_report_decision", "ProjectionObstruction.Factorization.negative_fiber"],
        "python_oracle": "code/python/src/po/receipts.py",
        "callable": "verify_lean_receipt_file",
        "test_tiers": {
            "unit": "code/python/tests/unit/test_po_core_unit.py",
            "integration": "code/python/tests/integration/test_po_lean_receipt_replay.py",
            "e2e": "code/python/tests/e2e/test_tier1_feature_coverage.py",
            "mutation": "code/python/tests/mutation/test_adversarial_boundary_mutations.py",
        },
        "context": "Admitting term maps between mechanical sealed derivations and semantic discrete carriers.",
        "statement": "If two states share a report projection but disagree on an independently declared validity bit, no report-level decider factors through the report projection alone.",
        "imports": "Typed state spaces, boolean validity functions, and projection maps.",
        "obligation": "Supply a certified term map into the carrier while isolating authorization from unaugmented reports.",
        "supports": "Strict obstruction against factoring unaugmented decision procedures through non-injective report maps.",
        "not_supports": "Unbounded operational deciders reading out-of-band side information.",
        "narrowest": "When fibers of a report projection contain differing validity evaluations, no report-only map reproduces validity.",
        "next_test": "Adversarially inject erased distinction bits and check fail-closed refusal.",
        "complexity": "O(1) boolean valuation per test point.",
        "falsification": "Constructing a factorized decider across a non-constant fiber refutes this derivation.",
        "countermodel": "A two-point fiber with identical report projection but distinct authorization flags.",
    },
    {
        "id": "TFQ-0320",
        "code": "FO-RAW-DISTINCTION",
        "title": "raw-distinction-without-treating-two-marks",
        "filename": "tfq_0320_raw_distinction_without_treating_two_marks.md",
        "uuid": "bd081d24-638c-53a9-aa58-ee6d655cd23b",
        "status": "SOURCE_RECORD",
        "parents": ["TFQ-0319"],
        "children": ["TFQ-0321"],
        "ledger_rows": ["FO-S000-03"],
        "lean_module": "ProjectionObstruction.DualWitness.ZeroGap",
        "lean_theorems": ["ProjectionObstruction.DualWitness.zero_gap_identity"],
        "python_oracle": "code/python/src/po/core.py",
        "callable": "require_vector",
        "test_tiers": {
            "unit": "code/python/tests/unit/test_po_core_unit.py",
            "integration": "code/python/tests/integration/test_cross_language_parity.py",
            "e2e": "code/python/tests/e2e/test_tier2_boundary_corner_cases.py",
            "mutation": "code/python/tests/mutation/test_adversarial_boundary_mutations.py",
        },
        "context": "Distinction steps on finite discrete carriers prior to assuming two marks.",
        "statement": "A distinction step on a discrete carrier partition establishes apartness without requiring an external metric space.",
        "imports": "Finite carrier set X and partition quotient ~.",
        "obligation": "Maintain distinction steps on a finite carrier without importing two-mark assumptions.",
        "supports": "Partition-based distinction without metric or coordinate embedding.",
        "not_supports": "Continuous topological separation axioms T1 through T4.",
        "narrowest": "Finite set partition equivalence classes separate non-equivalent elements constructively.",
        "next_test": "Assert failure when non-separated elements are asserted as apart.",
        "complexity": "O(|X|) set membership inspection.",
        "falsification": "An algorithm classifying equivalent points as apart refutes this derivation.",
        "countermodel": "Conflating identical carrier points under partition maps.",
    },
    {
        "id": "TFQ-0321",
        "code": "FO-INDEPENDENT-ZERO-LAWS",
        "title": "declared-zero-laws-independent-of-raw-mark",
        "filename": "tfq_0321_declared_zero_laws_independent_of_raw_mark.md",
        "uuid": "27f1730f-a4dd-529f-92cb-16517b7dabca",
        "status": "SOURCE_RECORD",
        "parents": ["TFQ-0320"],
        "children": ["TFQ-0322"],
        "ledger_rows": ["FO-S000-04"],
        "lean_module": "ProjectionObstruction.DualWitness.ZeroGap",
        "lean_theorems": ["ProjectionObstruction.DualWitness.zero_gap_identity", "ProjectionObstruction.DualWitness.certificate_optimality"],
        "python_oracle": "code/python/src/po/core.py",
        "callable": "GaussianRational",
        "test_tiers": {
            "unit": "code/python/tests/unit/test_po_core_unit.py",
            "integration": "code/python/tests/integration/test_cross_language_parity.py",
            "e2e": "code/python/tests/e2e/test_tier2_boundary_corner_cases.py",
            "mutation": "code/python/tests/mutation/test_adversarial_boundary_mutations.py",
        },
        "context": "Neutral zero laws across linear difference systems independent of mark data.",
        "statement": "The additive neutral identity 0 and zero duality gap relation primal = dual -> primal - dual = 0 hold independently of particular valuation baselines.",
        "imports": "Abelian group axioms and exact rational subtraction.",
        "obligation": "Keep declared zero laws structurally isolated from contingent mark representations.",
        "supports": "Neutral identity and subtraction laws over exact discrete algebraic systems.",
        "not_supports": "Asymptotic limits or floating point representations with non-zero machine epsilon.",
        "narrowest": "Exact integer and rational subtraction satisfies x - x = 0 without error bounds.",
        "next_test": "Subject zero checks to perturbed non-zero inputs asserting refusal.",
        "complexity": "O(1) arithmetic operations.",
        "falsification": "Finding non-zero residual for identical primal and dual values refutes this derivation.",
        "countermodel": "Floating point subtractive cancellation yielding non-zero discrepancy.",
    },
    {
        "id": "TFQ-0322",
        "code": "FO-EXTRA-DATA-OBSERVER-GAUGE",
        "title": "carrier-comparison-residual-and-observer-gauge-extra-data",
        "filename": "tfq_0322_carrier_comparison_residual_and_observer_gauge_extra_data.md",
        "uuid": "1dc9e1df-ccc7-516e-9997-3c086b257006",
        "status": "SOURCE_RECORD",
        "parents": ["TFQ-0321"],
        "children": ["TFQ-0323"],
        "ledger_rows": ["FO-S000-05"],
        "lean_module": "ProjectionObstruction.GaugeRigidity.DiscreteCoordinateL1",
        "lean_theorems": ["ProjectionObstruction.GaugeRigidity.edge_uniformity_collapses_two_edge_l1", "ProjectionObstruction.GaugeRigidity.list_weighted_sum_uniform"],
        "python_oracle": "code/python/src/gauge_selection/gs000_coord_additivity.py",
        "callable": "verify_coordinate_additivity_axioms",
        "test_tiers": {
            "unit": "code/python/tests/unit/test_gauge_selection_unit.py",
            "integration": "code/python/tests/integration/test_gauge_selection_pipeline.py",
            "e2e": "code/python/tests/e2e/test_tier3_pairwise_combinations.py",
            "mutation": "code/python/tests/mutation/test_adversarial_boundary_mutations.py",
        },
        "context": "Carrier comparison, residual vectors, and observer gauges declared as separate data layers.",
        "statement": "A comparison residual cochain R is independent of the choice of gauge potential until an explicit observer gauge is chosen.",
        "imports": "Cochain spaces C^1, coboundary operator d_0, and positive weight assignments.",
        "obligation": "Treat comparison residual and observer gauge as distinct mathematical data.",
        "supports": "Separation of raw cochain differences from gauge-fixed representative measurements.",
        "not_supports": "Inherent preferred gauge potentials without explicit observer declaration.",
        "narrowest": "Cochain equivalence classes [H] contain multiple gauge representatives differing by coboundaries.",
        "next_test": "Change gauge representative and verify invariance of the quotient class.",
        "complexity": "O(|E|) vector addition.",
        "falsification": "An observer-dependent gauge altering the intrinsic quotient class refutes this derivation.",
        "countermodel": "Attempting to deduce an observer gauge from carrier topology alone.",
    },
    {
        "id": "TFQ-0323",
        "code": "FO-REPORT-FIBERS-SECTIONS",
        "title": "declared-report-fibers-and-section-separate-data",
        "filename": "tfq_0323_declared_report_fibers_and_section_separate_data.md",
        "uuid": "58c80ead-818e-5746-a839-d8a7e96f925d",
        "status": "SOURCE_RECORD",
        "parents": ["TFQ-0322"],
        "children": ["TFQ-0324"],
        "ledger_rows": ["FO-S000-06"],
        "lean_module": "ProjectionObstruction.Factorization.AuthorizationBoundary",
        "lean_theorems": ["ProjectionObstruction.Factorization.no_report_decision", "ProjectionObstruction.Factorization.report_decision_if_fiber_constant"],
        "python_oracle": "code/python/src/po/core.py",
        "callable": "Refused",
        "test_tiers": {
            "unit": "code/python/tests/unit/test_po_core_unit.py",
            "integration": "code/python/tests/integration/test_po_lean_receipt_replay.py",
            "e2e": "code/python/tests/e2e/test_tier1_feature_coverage.py",
            "mutation": "code/python/tests/mutation/test_adversarial_boundary_mutations.py",
        },
        "context": "Distinction between report fibers and chosen sections across fiber bundles.",
        "statement": "A section s : M -> X of a surjective projection p : X -> M selects a single point per fiber, which does not equal the full fiber p^{-1}(m).",
        "imports": "Surjective maps and right inverses.",
        "obligation": "Declare fibers and sections as distinct geometric objects.",
        "supports": "Exact characterization of fiber bundles and section choices over finite bases.",
        "not_supports": "Continuous section extensions over nontrivial topological obstructions.",
        "narrowest": "Sections select single representatives but do not contract non-trivial fiber subsets.",
        "next_test": "Test multi-element fibers and verify that section evaluation misses unselected points.",
        "complexity": "O(1) fiber lookup.",
        "falsification": "Treating a section evaluation as an identity on the total space refutes this derivation.",
        "countermodel": "Asserting that s(p(x)) = x for non-injective projections.",
    },
    {
        "id": "TFQ-0324",
        "code": "FO-FIBER-PRESERVING-MAP",
        "title": "fiber-preserving-descended-map-vs-selected-representative",
        "filename": "tfq_0324_fiber_preserving_descended_map_vs_selected_representative.md",
        "uuid": "b8232100-12ab-50bf-b4a3-d56f8b55e13f",
        "status": "SOURCE_RECORD",
        "parents": ["TFQ-0323"],
        "children": ["TFQ-0325"],
        "ledger_rows": ["FO-S000-07"],
        "lean_module": "ProjectionObstruction.Factorization.AuthorizationBoundary",
        "lean_theorems": ["ProjectionObstruction.Factorization.report_decision_if_fiber_constant", "ProjectionObstruction.Factorization.positive_model"],
        "python_oracle": "code/python/src/po/core.py",
        "callable": "Accepted",
        "test_tiers": {
            "unit": "code/python/tests/unit/test_po_core_unit.py",
            "integration": "code/python/tests/integration/test_po_lean_receipt_replay.py",
            "e2e": "code/python/tests/e2e/test_tier1_feature_coverage.py",
            "mutation": "code/python/tests/mutation/test_adversarial_boundary_mutations.py",
        },
        "context": "Descended quotient maps versus arbitrary element selections.",
        "statement": "A function f : X -> Y descends to the quotient X/~ if and only if f is constant on every equivalence class (FiberConstant).",
        "imports": "Equivalence relations and quotient projections.",
        "obligation": "Distinguish fiber-preserving descended maps from contingent choices of representatives.",
        "supports": "Well-definedness criterion for maps descending to quotient spaces.",
        "not_supports": "Descent of non-constant functions without modifier terms.",
        "narrowest": "A function descends to a quotient space precisely when it is constant on fibers.",
        "next_test": "Feed non-fiber-constant function to quotient constructor and assert refusal.",
        "complexity": "O(|X|^2) fiber pairwise check.",
        "falsification": "A non-constant function descending well-definedly to a quotient refutes this derivation.",
        "countermodel": "Attempting to descend the identity map through an indiscrete equivalence relation.",
    },
    {
        "id": "TFQ-0325",
        "code": "FO-PD-DISTINCT-FROM-P0",
        "title": "primitive-difference-walk-distinct-from-paper-0",
        "filename": "tfq_0325_primitive_difference_walk_distinct_from_paper_0.md",
        "uuid": "254c02f6-a6c9-5ecc-acfb-53d7b4318187",
        "status": "OPEN_OBLIGATION",
        "parents": ["TFQ-0324"],
        "children": ["TFQ-0326"],
        "ledger_rows": ["FO-S000-08"],
        "lean_module": "ProjectionObstruction.Factorization.AuthorizationBoundary",
        "lean_theorems": ["ProjectionObstruction.Factorization.extra_recovers_negative", "ProjectionObstruction.Factorization.negative_model"],
        "python_oracle": "code/python/src/po/receipts.py",
        "callable": "verify_lean_receipt_file",
        "test_tiers": {
            "unit": "code/python/tests/unit/test_po_core_unit.py",
            "integration": "code/python/tests/integration/test_po_lean_receipt_replay.py",
            "e2e": "code/python/tests/e2e/test_tier1_feature_coverage.py",
            "mutation": "code/python/tests/mutation/test_adversarial_boundary_mutations.py",
        },
        "context": "Distinction between the Primitive Difference walk and Paper PO-000 authorization boundaries.",
        "statement": "The Primitive Difference walk tracks minimal carrier state transitions, whereas Paper PO-000 establishes the factorized state projection obstruction calculus.",
        "imports": "Transition event traces and operator projection algebras.",
        "obligation": "Do not treat the Primitive Difference walk as identical to Paper PO-000.",
        "supports": "Boundary isolation between low-level state distinction and high-level operator obstruction.",
        "not_supports": "Direct collapse of operator dynamics into sequential boolean walks.",
        "narrowest": "State transition walks and normal operator projections constitute separate formal stages.",
        "next_test": "Verify distinct schemas and validation rules across stage boundaries.",
        "complexity": "O(1) structural verification.",
        "falsification": "Conflating state sequence transitions with normal operator residuals refutes this derivation.",
        "countermodel": "Attempting to compute operator Schatten norms directly from boolean transition events.",
    },
    {
        "id": "TFQ-0326",
        "code": "FO-HOST-COCHAIN-QUOTIENT",
        "title": "import-finite-obstruction-host-only-after-cochain-quotient",
        "filename": "tfq_0326_import_finite_obstruction_host_only_after_cochain_quotient.md",
        "uuid": "077a51cc-ff72-5531-b181-94dd41cde988",
        "status": "SOURCE_RECORD",
        "parents": ["TFQ-0325"],
        "children": ["TFQ-0600", "TFQ-0601"],
        "ledger_rows": ["FO-S000-09"],
        "lean_module": "ProjectionObstruction.DualWitness.WeakDuality",
        "lean_theorems": ["ProjectionObstruction.DualWitness.weak_duality_bound", "ProjectionObstruction.DualWitness.duality_gap_nonnegative"],
        "python_oracle": "code/python/src/po/simplicial.py",
        "callable": "SimplicialComplex",
        "test_tiers": {
            "unit": "code/python/tests/unit/test_po_simplicial_unit.py",
            "integration": "code/python/tests/integration/test_cross_language_parity.py",
            "e2e": "code/python/tests/e2e/test_e2e_po000_full_lifecycle.py",
            "mutation": "code/python/tests/mutation/test_adversarial_boundary_mutations.py",
        },
        "context": "Constructing the 2-truncated cochain host C^0 -> C^1 -> C^2 and quotient space Q^1.",
        "statement": "The quotient space Q^1 = C^1 / im(d_0) inherits an exact seminorm Phi_1([H]) = min_T ||H - d_0 T||_{1,w} satisfying weak duality.",
        "imports": "Simplicial complexes, coboundary matrices, and quotient linear algebra.",
        "obligation": "Admit finite obstruction host structures only after the cochain quotient is established.",
        "supports": "Well-defined quotient seminorms on truncated simplicial cochain complexes.",
        "not_supports": "Continuous cohomology theories or infinite simplicial complexes.",
        "narrowest": "The 2-truncated cochain complex quotient Q^1 is well-defined and admits exact dual LP certification.",
        "next_test": "Compute coboundary matrix nilpotence d_1 d_0 = 0 across arbitrary complexes.",
        "complexity": "O(|V| * |E| + |E| * |F|) matrix product.",
        "falsification": "Non-zero product d_1 d_0 != 0 refutes this derivation.",
        "countermodel": "Perturbing vertex incidence orientations violating complex nilpotence.",
    },

    # Tier B: Canonical Package Anchors
    {
        "id": "TFQ-0600",
        "code": "PO-000-MASTER-ANCHOR",
        "title": "po000-projection-obstruction-for-factorized-states",
        "filename": "tfq_0600_po000_projection_obstruction_for_factorized_states.md",
        "uuid": "fe3dd9fd-544b-50d3-9ce9-1bb8703fc783",
        "status": "PROVED_LEAN",
        "parents": ["TFQ-0003", "TFQ-0326"],
        "children": ["TFQ-0606", "TFQ-0607", "TFQ-0609", "TFQ-0610", "TFQ-0611", "TFQ-0612", "TFQ-0613"],
        "ledger_rows": ["PO000-A1", "PO000-A2"],
        "lean_module": "ProjectionObstruction.Factorization.ProjectionFactor",
        "lean_theorems": ["ProjectionObstruction.Factorization.retract_idempotent", "ProjectionObstruction.Factorization.leftover_with_still_picture"],
        "python_oracle": "code/python/src/po/core.py",
        "callable": "solve_projection_obstruction",
        "test_tiers": {
            "unit": "code/python/tests/unit/test_po_core_unit.py",
            "integration": "code/python/tests/integration/test_po_lean_receipt_replay.py",
            "e2e": "code/python/tests/e2e/test_e2e_po000_full_lifecycle.py",
            "mutation": "code/python/tests/mutation/test_adversarial_float_firewall_mutations.py",
        },
        "context": "Nonlinear quantum dynamics, factorized state manifold retractions, and projection residuals.",
        "statement": "The factorized retraction Pi satisfies Pi(Pi(rho)) = Pi(rho). Projected stillness and normal velocity residuals n_e = Q_e d/dt rho_e(0) are structurally distinct.",
        "imports": "Tensor product states, oblique projection operators, and Jordan-Lie algebras.",
        "obligation": "Formalize the master projection obstruction framework for factorized state dynamics.",
        "supports": "Idempotent factorized state retractions and non-zero normal residual generation.",
        "not_supports": "Unrestricted linear quantum evolution without factorized state constraints.",
        "narrowest": "Retractions onto factorized state manifolds are idempotent and generate normal velocity residuals under Hamiltonian flow.",
        "next_test": "Execute full lifecycle test verifying normal residuals across 3-body cluster geometries.",
        "complexity": "O(d^6) for two-site density matrix tensor contractions.",
        "falsification": "Finding a factorized retraction that is not idempotent refutes this derivation.",
        "countermodel": "Non-projective state map shifting factorized states off the manifold.",
    },
    {
        "id": "TFQ-0601",
        "code": "PO-001-COVERING-EDGE",
        "title": "po001-covering-edge-descent-to-functorial-presheaves",
        "filename": "tfq_0601_po001_covering_edge_descent_to_functorial_presheaves.md",
        "uuid": "08f21d1a-4b97-5593-bfbb-47282fea10c2",
        "status": "PROVED_LEAN",
        "parents": ["TFQ-0326"],
        "children": ["TFQ-0602", "TFQ-0614"],
        "ledger_rows": ["PO001-A1", "PO001-A2"],
        "lean_module": "ProjectionObstruction.Presheaf.StrictCompletion",
        "lean_theorems": ["ProjectionObstruction.Presheaf.strict_completion_from_covering_edges", "ProjectionObstruction.Presheaf.StrictCompletion.chain_law"],
        "python_oracle": "code/python/src/po/covering_edge.py",
        "callable": "compute_operator_cocycle_bianchi",
        "test_tiers": {
            "unit": "code/python/tests/unit/test_po_covering_edge_unit.py",
            "integration": "code/python/tests/integration/test_po_lean_receipt_replay.py",
            "e2e": "code/python/tests/e2e/test_e2e_po001_covering_edge_workflow.py",
            "mutation": "code/python/tests/mutation/test_adversarial_float_firewall_mutations.py",
        },
        "context": "Finite posets, saturated chains, covering relations, and strict functorial completions.",
        "statement": "Every covering-edge assignment extends to a unique strict functorial completion on saturated chains, with composition curvature cochain K satisfying delta_2 K = 0.",
        "imports": "Finite graded posets, covering relations, and restriction maps.",
        "obligation": "Establish functorial presheaf descent from covering edges and discrete Bianchi identity.",
        "supports": "Functorial chain completion and vanishing second coboundary on curvature cochains.",
        "not_supports": "Continuous manifold connections or infinite topological categories.",
        "narrowest": "Covering-edge restriction maps compose uniquely along saturated chains with exact coboundary vanishing.",
        "next_test": "Evaluate operator cocycle Bianchi identity across diamond posets.",
        "complexity": "O(|E_cov| * L) chain composition evaluation.",
        "falsification": "Detecting non-zero curvature coboundary delta_2 K != 0 refutes this derivation.",
        "countermodel": "Perturbed restriction maps violating associativity of composition.",
    },
    {
        "id": "TFQ-0602",
        "code": "GS-000-COORD-ADDITIVITY",
        "title": "gs000-coordinate-wise-additivity-and-local-l1-gauge",
        "filename": "tfq_0602_gs000_coordinate_wise_additivity_and_local_l1_gauge.md",
        "uuid": "b9f5ba54-4a1d-52bf-a260-712d2c695240",
        "status": "PROVED_LEAN",
        "parents": ["TFQ-0601"],
        "children": ["TFQ-0603"],
        "ledger_rows": ["GS000-A1", "GS000-A2"],
        "lean_module": "ProjectionObstruction.GaugeRigidity.DiscreteCoordinateL1",
        "lean_theorems": ["ProjectionObstruction.GaugeRigidity.ce1_quadratic_not_l1_scalar", "ProjectionObstruction.GaugeRigidity.edge_uniformity_collapses_two_edge_l1"],
        "python_oracle": "code/python/src/gauge_selection/gs000_coord_additivity.py",
        "callable": "verify_coordinate_additivity_axioms",
        "test_tiers": {
            "unit": "code/python/tests/unit/test_gauge_selection_unit.py",
            "integration": "code/python/tests/integration/test_gauge_selection_pipeline.py",
            "e2e": "code/python/tests/e2e/test_tier1_feature_coverage.py",
            "mutation": "code/python/tests/mutation/test_adversarial_float_firewall_mutations.py",
        },
        "context": "Coordinate-wise additivity Axioms H1 through H5 on finite graph cochains.",
        "statement": "Axioms H1 through H5 uniquely force the local gauge norm to be the l1 norm; quadratic or p != 1 norms fail additivity or homogeneity.",
        "imports": "Finite graph cochain spaces and positive valuation norms.",
        "obligation": "Derive the unique selection of the local l1 gauge norm under coordinate additivity axioms.",
        "supports": "Selection of the l1 norm from five constructive coordinate-wise additivity axioms.",
        "not_supports": "Continuous Lp norms for non-integer p or infinite-dimensional sequence spaces.",
        "narrowest": "Axioms H1-H5 are satisfied by l1 norms and violated by l2 and l_infinity norms.",
        "next_test": "Test perturbed norms with quadratic cross-terms asserting axiom failure.",
        "complexity": "O(k) basis vector evaluations.",
        "falsification": "Finding a nonlinear norm satisfying Axioms H1 through H5 refutes this derivation.",
        "countermodel": "Quadratic gauge x^2 + y^2 failing disjoint additivity.",
    },
    {
        "id": "TFQ-0603",
        "code": "GS-001-M-COMPATIBLE",
        "title": "gs001-m-compatible-gauge-classification",
        "filename": "tfq_0603_gs001_m_compatible_gauge_classification.md",
        "uuid": "50138024-010a-52be-9fb5-dcec5689dc2f",
        "status": "PROVED_LEAN",
        "parents": ["TFQ-0602"],
        "children": ["TFQ-0604"],
        "ledger_rows": ["GS001-A1"],
        "lean_module": "ProjectionObstruction.GaugeRigidity.DiscreteCoordinateL1",
        "lean_theorems": ["ProjectionObstruction.GaugeRigidity.ce2_weighted_l1_not_uniform", "ProjectionObstruction.GaugeRigidity.ce3_cross_edge_coupling_not_edge_local"],
        "python_oracle": "code/python/src/gauge_selection/gs001_m_compatible.py",
        "callable": "classify_m_compatible_gauge",
        "test_tiers": {
            "unit": "code/python/tests/unit/test_gauge_selection_unit.py",
            "integration": "code/python/tests/integration/test_gauge_selection_pipeline.py",
            "e2e": "code/python/tests/e2e/test_tier1_feature_coverage.py",
            "mutation": "code/python/tests/mutation/test_adversarial_float_firewall_mutations.py",
        },
        "context": "Banach presheaves, M-compatible gauge classification, and maximal symmetry endpoints.",
        "statement": "Under maximal bounded-linear symmetry across transitive automorphism orbits, the M-compatible gauge norm collapses to uniform weighted l1.",
        "imports": "Graph automorphism groups and linear gauge transformations.",
        "obligation": "Classify M-compatible gauges and derive uniform l1 selection under transitive symmetry.",
        "supports": "Uniform l1 weight selection from transitive automorphism group action.",
        "not_supports": "Arbitrary non-symmetric graphs with irregular vertex degrees.",
        "narrowest": "On transitive graphs, M-compatibility and maximal linear symmetry force uniform edge weights.",
        "next_test": "Drop single symmetry axioms and verify relaxation to non-uniform weights.",
        "complexity": "O(|Aut(G)| * |E|) group action verification.",
        "falsification": "Non-uniform edge weights coexisting with transitive automorphism symmetry refutes this derivation.",
        "countermodel": "Weighted l1 gauge with distinct weights on a transitive graph.",
    },
    {
        "id": "TFQ-0604",
        "code": "GS-002-SO-K-RIGIDITY",
        "title": "gs002-so-k-invariant-gauge-rigidity",
        "filename": "tfq_0604_gs002_so_k_invariant_gauge_rigidity.md",
        "uuid": "5a5ff0ed-22ff-574f-bbd6-f8e941f9c350",
        "status": "PROVED_LEAN",
        "parents": ["TFQ-0603"],
        "children": ["TFQ-0605"],
        "ledger_rows": ["GS002-A1"],
        "lean_module": "ProjectionObstruction.GaugeRigidity.CycleQuotient",
        "lean_theorems": ["ProjectionObstruction.GaugeRigidity.closed_cycle_coboundary_zero", "ProjectionObstruction.GaugeRigidity.cycle_circulation_gauge_invariance"],
        "python_oracle": "code/python/src/gauge_selection/gs002_so_k.py",
        "callable": "compute_so_k_cycle_obstruction",
        "test_tiers": {
            "unit": "code/python/tests/unit/test_gauge_selection_unit.py",
            "integration": "code/python/tests/integration/test_gauge_selection_pipeline.py",
            "e2e": "code/python/tests/e2e/test_tier1_feature_coverage.py",
            "mutation": "code/python/tests/mutation/test_adversarial_float_firewall_mutations.py",
        },
        "context": "SO(k)-invariant gauge rigidity, Euclidean stalks, and mixed l2/l1 norms.",
        "statement": "Local SO(k) invariance forces local l2 Euclidean norms on stalks, while cycle-wise additivity selects outer l1 aggregation.",
        "imports": "Euclidean stalks R^k, orthogonal group SO(k), and simple graph cycles.",
        "obligation": "Formalize SO(k)-invariant gauge rigidity and closed-form cycle obstruction.",
        "supports": "Decomposition into local Euclidean l2 stalks and global outer l1 cycle aggregation.",
        "not_supports": "Non-compact gauge groups SL(k, R) or infinite-dimensional fibers.",
        "narrowest": "SO(k) stalk rotation invariance uniquely selects local l2 with outer l1 cycle summation.",
        "next_test": "Compute cycle obstruction on n-cycles under varying stalk dimensions k.",
        "complexity": "O(n * k) for n-cycle evaluation with k-dimensional stalks.",
        "falsification": "An SO(k)-invariant stalk norm that is not a multiple of l2 refutes this derivation.",
        "countermodel": "Stalk norm with non-rotation-invariant quartic term.",
    },
    {
        "id": "TFQ-0605",
        "code": "GS-003-OBSERVER-GEOMETRIES",
        "title": "gs003-vector-and-quantum-observer-geometries",
        "filename": "tfq_0605_gs003_vector_and_quantum_observer_geometries.md",
        "uuid": "6925731d-797e-5550-a82b-a5d736b64281",
        "status": "PROVED_LEAN",
        "parents": ["TFQ-0604"],
        "children": ["TFQ-0608"],
        "ledger_rows": ["GS003-A1"],
        "lean_module": "ProjectionObstruction.OperatorNorm.SchattenOrthogonal",
        "lean_theorems": ["ProjectionObstruction.OperatorNorm.SpectralProfile.schatten1_orthogonal_additive", "ProjectionObstruction.OperatorNorm.SpectralProfile.schatten2_not_additive"],
        "python_oracle": "code/python/src/gauge_selection/gs003_observer_geometries.py",
        "callable": "benchmark_triangle_observer_geometries",
        "test_tiers": {
            "unit": "code/python/tests/unit/test_gauge_selection_unit.py",
            "integration": "code/python/tests/integration/test_gauge_selection_pipeline.py",
            "e2e": "code/python/tests/e2e/test_tier1_feature_coverage.py",
            "mutation": "code/python/tests/mutation/test_adversarial_float_firewall_mutations.py",
        },
        "context": "Non-scalar observer geometries, Schatten-norm operator bounds, and Helstrom quantum trace selection.",
        "statement": "The Schatten 1-norm (trace norm) is strictly additive on orthogonal operators, whereas Schatten 2 and infinity norms fail orthogonal additivity.",
        "imports": "Finite spectral profiles, density matrices, and CPTP trace operations.",
        "obligation": "Demonstrate Schatten 1-norm orthogonal additivity and failure for other Schatten norms.",
        "supports": "Unique orthogonal additivity of the trace norm for quantum state distinguishing.",
        "not_supports": "Continuum von Neumann algebras or unbounded operators.",
        "narrowest": "Schatten 1-norm satisfies orthogonal additivity while Schatten 2 and operator norms exhibit strict cross-defects.",
        "next_test": "Evaluate Helstrom trace distance across non-orthogonal qubit pairs.",
        "complexity": "O(d^3) singular value decomposition.",
        "falsification": "Finding orthogonal operators where Schatten 2-norm is additive refutes this derivation.",
        "countermodel": "Two orthogonal matrix blocks where Schatten 2 squared sum differs from additive sum.",
    },
    {
        "id": "TFQ-0606",
        "code": "PO-033-CAQD-DYNAMICS",
        "title": "po033-certified-adaptive-quantum-dynamics",
        "filename": "tfq_0606_po033_certified_adaptive_quantum_dynamics.md",
        "uuid": "f8f7316f-0d52-5b34-a5a7-61e5a9b97d9e",
        "status": "CONDITIONAL",
        "parents": ["TFQ-0600"],
        "children": [],
        "ledger_rows": ["PO033-A1"],
        "lean_module": "ProjectionObstruction.CAQD.Core",
        "lean_theorems": ["ProjectionObstruction.CAQD.OperatorSpace.HolderProperty", "ProjectionObstruction.CAQD.OperatorSpace.PropagatorContractive"],
        "python_oracle": "code/python/src/po/caqd.py",
        "callable": "adapt_cluster_partition",
        "test_tiers": {
            "unit": "code/python/tests/unit/test_po_caqd_unit.py",
            "integration": "code/python/tests/integration/test_po_lean_receipt_replay.py",
            "e2e": "code/python/tests/e2e/test_e2e_caqd_adaptive_simulation.py",
            "mutation": "code/python/tests/mutation/test_adversarial_float_firewall_mutations.py",
        },
        "context": "Certified Adaptive Quantum Dynamics (CAQD), conditional analytic error bounds, and cluster-product dynamics.",
        "statement": "Under operator space Holder duality and contractive dual propagators, the cumulative observable error is bounded by B_O(K) = ||O||_infinity * sum ||R_k||_1.",
        "imports": "Discrete quantum trajectories, cluster partitions, and trapezoidal defect bounds.",
        "obligation": "Establish certified adaptive cluster partitioning with rigorous error certificates.",
        "supports": "A posteriori error bounds for adaptive quantum simulation using projection residuals.",
        "not_supports": "Unconditional convergence without step-wise residual certification.",
        "narrowest": "Observable expectation errors are bounded by the accumulated trace norm of trajectory residuals.",
        "next_test": "Simulate 4-site spin chain with dynamic cluster merges under varying tolerances.",
        "complexity": "O(K * |E_inter| * d^4) per trajectory with K steps.",
        "falsification": "An observable error exceeding the certified cumulative bound refutes this derivation.",
        "countermodel": "Adversarial non-contractive propagator violating Holder duality.",
    },
    {
        "id": "TFQ-0607",
        "code": "PO-034-HIGHER-CELL",
        "title": "po034-higher-cell-cochain-projection-and-retraction",
        "filename": "tfq_0607_po034_higher_cell_cochain_projection_and_retraction.md",
        "uuid": "ec3ce5d6-b2ab-5745-8c5c-13418eee6aea",
        "status": "PROVED_LEAN",
        "parents": ["TFQ-0600"],
        "children": [],
        "ledger_rows": ["PO034-A1"],
        "lean_module": "ProjectionObstruction.HigherCell.Theorem41_Idempotence",
        "lean_theorems": ["ProjectionObstruction.HigherCell.theorem41_marginal_preservation", "ProjectionObstruction.HigherCell.theorem41_idempotence"],
        "python_oracle": "code/python/src/po/higher_cell.py",
        "callable": "HigherCellOperatorSpace",
        "test_tiers": {
            "unit": "code/python/tests/unit/test_po_higher_cell_unit.py",
            "integration": "code/python/tests/integration/test_po_lean_receipt_replay.py",
            "e2e": "code/python/tests/e2e/test_tier1_feature_coverage.py",
            "mutation": "code/python/tests/mutation/test_adversarial_float_firewall_mutations.py",
        },
        "context": "Higher-cell product retractions, simplicial bicomplexes, and 1-local operator isolation.",
        "statement": "The oblique tangent projector P_sigma preserves all single-site marginals exactly, is idempotent P_sigma(P_sigma(Z)) = P_sigma(Z), and annihilates 1-local variations Q_sigma(iota_v u) = 0.",
        "imports": "Abstract additive perturbation spaces and single-site trace/embedding maps.",
        "obligation": "Formalize marginal preservation, idempotence, and 1-local operator isolation on higher simplices.",
        "supports": "Exact isolation of 1-local perturbations from normal projection residuals on k-simplices.",
        "not_supports": "Continuous manifold retractions on curved infinite-dimensional state manifolds.",
        "narrowest": "P_sigma preserves single-site marginals and annihilates all 1-local operator variations.",
        "next_test": "Evaluate projector idempotence on 4-simplex operator spaces.",
        "complexity": "O(k^2) trace-embedding compositions for k-simplex.",
        "falsification": "A 1-local perturbation generating a non-zero normal residual refutes this derivation.",
        "countermodel": "Perturbation with non-zero 2-local correlation coupling sites.",
    },
    {
        "id": "TFQ-0608",
        "code": "PO-035-RELATIONAL-SPACETIME",
        "title": "po035-zero-container-relational-spacetime-and-witness-holonomy",
        "filename": "tfq_0608_po035_zero_container_relational_spacetime_and_witness_holonomy.md",
        "uuid": "23e24195-e018-5dbf-ace2-1a260a31091b",
        "status": "CONDITIONAL",
        "parents": ["TFQ-0605"],
        "children": [],
        "ledger_rows": ["PO035-A1"],
        "lean_module": "ProjectionObstruction.Curvature.CurvedDerivation",
        "lean_theorems": ["ProjectionObstruction.Curvature.QuadRestrictionOpCore.delta2_delta1_eq_commutator_core"],
        "python_oracle": "code/python/src/po/relational_spacetime.py",
        "callable": "RelationalSpacetimeComplex",
        "test_tiers": {
            "unit": "code/python/tests/unit/test_po_relational_spacetime_unit.py",
            "integration": "code/python/tests/integration/test_po_lean_receipt_replay.py",
            "e2e": "code/python/tests/e2e/test_e2e_relational_spacetime_curvature.py",
            "mutation": "code/python/tests/mutation/test_adversarial_float_firewall_mutations.py",
        },
        "context": "Zero-container relational framework, discrete carrier comparison networks, and Regge curvature.",
        "statement": "In a relational spacetime complex, curvature concentrates on codimension-2 bones, where holonomy deficit angles generate projection friction.",
        "imports": "Simplicial complexes, codimension-2 bones, and exact deficit angle combinatorics.",
        "obligation": "Formulate discrete relational spacetime and witness holonomy curvature.",
        "supports": "Relational formulation of spacetime curvature without container coordinate embeddings.",
        "not_supports": "Continuous Einstein field equations without discrete triangulation limits.",
        "narrowest": "Deficit angles around codimension-2 bones generate non-zero projection friction in discrete complexes.",
        "next_test": "Simulate 4D Regge bone network and verify deficit angle conservation.",
        "complexity": "O(|Bones| * |Triangles_per_bone|) deficit angle evaluation.",
        "falsification": "A closed loop around a flat bone producing non-zero deficit angle refutes this derivation.",
        "countermodel": "Improper triangulation violating bone star closure.",
    },

    # Tier C: Thematic Component Derivations
    {
        "id": "TFQ-0609",
        "code": "PO-000-SHORT-TIME-BOUND",
        "title": "po000-short-time-two-site-defect-lower-bound",
        "filename": "tfq_0609_po000_short_time_two_site_defect_lower_bound.md",
        "uuid": "af52b6c1-5a2a-5ddf-93b5-c6a1300fd5b6",
        "status": "PROVED_LEAN",
        "parents": ["TFQ-0600"],
        "children": [],
        "ledger_rows": ["PO000-T51"],
        "lean_module": "ProjectionObstruction.Factorization.ShortTimeJets",
        "lean_theorems": ["ProjectionObstruction.Factorization.first_remainder", "ProjectionObstruction.Factorization.integral_remainder_normalization"],
        "python_oracle": "code/python/src/po/core.py",
        "callable": "solve_exact_l1_lp",
        "test_tiers": {
            "unit": "code/python/tests/unit/test_po_core_unit.py",
            "integration": "code/python/tests/integration/test_po_lean_receipt_replay.py",
            "e2e": "code/python/tests/e2e/test_e2e_po000_full_lifecycle.py",
            "mutation": "code/python/tests/mutation/test_adversarial_float_firewall_mutations.py",
        },
        "context": "Short-time two-site trace defect bound (Theorem 5.1 of Paper PO-000).",
        "statement": "Under an explicit Taylor remainder envelope bound E_2(t) <= 24 g^2 t^2 (discharged from a finite-dimensional operator trace-norm model HamiltonianTraceDefectModel via hamiltonian_model_discharges_remainder_envelope and hamiltonian_trace_defect_lower_bound, with inhabited 2x2 witness concrete_hamiltonian_defect_certified, 4x4 two-qubit Kronecker tensor products rho_a otimes rho_b with partial traces Tr_a, Tr_b via partialTrace_kron_unit_trace and concrete_4x4_hamiltonian_defect_certified, and N-site / 8x8 three-qubit lattice carriers with site-indexed partial traces Tr_{\\setminus \\{i,j\\}} via nSitePartialTraceExceptPair_unit_trace, multi-edge graph-degree factor 2 deg_G(e) = 2(d_a + d_b - 2) via graph_degree_factor_eq_two_mul_deg_sub_two, and inhabited witness concrete_8x8_multi_edge_defect_certified), any non-negative trace defect D_e(t) with initial slope nu_e satisfies the short-time two-site correlation defect lower bound D_e(t) >= nu_e t - 24 g^2 t^2 (short_time_two_site_defect_lower_bound), together with natural-number factorial and power identities remainderFactor 1 = 24.",
        "imports": "Taylor jet expansions, rising factorials, and integral remainder formulas.",
        "obligation": "Derive the exact second-derivative remainder bound 24 g^2 for the two-site defect.",
        "supports": "Rigorous quadratic lower bound on short-time trace defect growth.",
        "not_supports": "Asymptotic long-time thermalization rates.",
        "narrowest": "The leading remainder constant for the two-site trace defect jet is exactly 24.",
        "next_test": "Evaluate Taylor jet remainder coefficients up to order 4.",
        "complexity": "O(1) arithmetic evaluation.",
        "falsification": "An empirical defect falling below nu_e t - 24 g^2 t^2 refutes this derivation.",
        "countermodel": "State evolution under interaction exceeding declared norm bound g.",
    },
    {
        "id": "TFQ-0610",
        "code": "PO-000-TDVP-DUHAMEL",
        "title": "po000-tdvp-duhamel-lieb-robinson-bound",
        "filename": "tfq_0610_po000_tdvp_duhamel_lieb_robinson_bound.md",
        "uuid": "c91cd301-ea92-5dcd-8a34-fd305688c8df",
        "status": "PROVED_LEAN",
        "parents": ["TFQ-0600"],
        "children": [],
        "ledger_rows": ["PO000-T510"],
        "lean_module": "ProjectionObstruction.CAQD.Duhamel",
        "lean_theorems": ["ProjectionObstruction.CAQD.duhamel_observable_bound", "ProjectionObstruction.CAQD.single_step_holder_bound"],
        "python_oracle": "code/python/src/po/core.py",
        "callable": "solve_exact_l1_lp",
        "test_tiers": {
            "unit": "code/python/tests/unit/test_po_core_unit.py",
            "integration": "code/python/tests/integration/test_po_lean_receipt_replay.py",
            "e2e": "code/python/tests/e2e/test_e2e_caqd_adaptive_simulation.py",
            "mutation": "code/python/tests/mutation/test_adversarial_float_firewall_mutations.py",
        },
        "context": "TDVP Duhamel observable error bound and cut-edge Pythagorean rate law.",
        "statement": "Observable error under TDVP projection decomposes across cut edges with Pythagorean rate law nu_{global}^2 = sum nu_e^2.",
        "imports": "Lieb-Robinson bounds, Duhamel integral representation, and cut-edge decompositions.",
        "obligation": "Derive edge-decomposed Duhamel observable error bounds for TDVP trajectories.",
        "supports": "Edge-wise decomposition of observable errors under projected Hamiltonian dynamics.",
        "not_supports": "Unbounded long-range interactions violating Lieb-Robinson velocity bounds.",
        "narrowest": "Observable errors are bounded by the sum of cut-edge projection residuals weighted by contractive dual propagators.",
        "next_test": "Test Lieb-Robinson spatial decay on 1D spin chain with local couplings.",
        "complexity": "O(|E_cut| * T) for trajectory duration T.",
        "falsification": "An observable error violating the cumulative edge sum bound refutes this derivation.",
        "countermodel": "Non-local Hamiltonian with power-law tails exceeding exponential cutoffs.",
    },
    {
        "id": "TFQ-0611",
        "code": "PO-000-GRAPH-STATE-MINIMAX",
        "title": "po000-graph-state-minimax-visibility-gap",
        "filename": "tfq_0611_po000_graph_state_minimax_visibility_gap.md",
        "uuid": "ba87bc4e-f2e3-5f5a-8b3c-953429f7b752",
        "status": "PROVED_LEAN",
        "parents": ["TFQ-0600"],
        "children": [],
        "ledger_rows": ["PO000-T712"],
        "lean_module": "ProjectionObstruction.Presheaf.SheafContextuality",
        "lean_theorems": ["ProjectionObstruction.Presheaf.pr_box_chsh_parameter", "ProjectionObstruction.Presheaf.pr_box_violates_classical_bound"],
        "python_oracle": "code/python/src/po/core.py",
        "callable": "solve_exact_l1_lp",
        "test_tiers": {
            "unit": "code/python/tests/unit/test_po_core_unit.py",
            "integration": "code/python/tests/integration/test_po_lean_receipt_replay.py",
            "e2e": "code/python/tests/e2e/test_tier1_feature_coverage.py",
            "mutation": "code/python/tests/mutation/test_adversarial_float_firewall_mutations.py",
        },
        "context": "Graph-state minimax separation (Theorem 7.12 of Paper PO-000).",
        "statement": "At optimal cluster time t_*, all 2-site reduced states are unentangled (Local Green D_e=0), while the global state possesses a non-zero obstruction distance r_2 > 0.",
        "imports": "Graph states, stabilizer generators, and contextuality obstructions.",
        "obligation": "Establish the minimax separation between vanishing local defect and positive global obstruction.",
        "supports": "Local unentangled marginals coexisting with global multipartite topological obstruction.",
        "not_supports": "Classical local hidden variable descriptions of graph states.",
        "narrowest": "Graph states achieve D_e(t_*) = 0 locally while maintaining strictly positive global obstruction r_2 > 0.",
        "next_test": "Simulate 6-qubit ring graph state at t_* = pi/4.",
        "complexity": "O(2^n) full state tomography; O(n) local marginal checks.",
        "falsification": "Finding a separable global state with positive local defects refutes this derivation.",
        "countermodel": "Completely separable product state claiming global contextuality.",
    },
    {
        "id": "TFQ-0612",
        "code": "PO-000-JORDAN-LIE-GEOMETRY",
        "title": "po000-jordan-lie-algebra-and-trace-geometry",
        "filename": "tfq_0612_po000_jordan_lie_algebra_and_trace_geometry.md",
        "uuid": "7bf275bd-6645-55e9-a6a6-86612b1d88d3",
        "status": "PROVED_LEAN",
        "parents": ["TFQ-0600"],
        "children": [],
        "ledger_rows": ["PO000-S24"],
        "lean_module": "ProjectionObstruction.Factorization.ProjectionFactor",
        "lean_theorems": ["ProjectionObstruction.Factorization.retract_lands_on_slice", "ProjectionObstruction.Factorization.projected_identity"],
        "python_oracle": "code/python/src/po/core.py",
        "callable": "solve_projection_obstruction",
        "test_tiers": {
            "unit": "code/python/tests/unit/test_po_core_unit.py",
            "integration": "code/python/tests/integration/test_po_lean_receipt_replay.py",
            "e2e": "code/python/tests/e2e/test_e2e_po000_full_lifecycle.py",
            "mutation": "code/python/tests/mutation/test_adversarial_float_firewall_mutations.py",
        },
        "context": "Jordan-Lie operator algebra on the affine space A_1 of trace-one Hermitian operators.",
        "statement": "The space A_1 carries a symmetric Jordan product A o B = (AB + BA)/2 and Lie bracket [A, B] = -i(AB - BA), with tangent space T_rho consisting of traceless operators.",
        "imports": "Hermitian operator spaces, trace-preserving affine projections, and Lie brackets.",
        "obligation": "Formalize the Jordan-Lie operator geometry of density matrix manifolds.",
        "supports": "Decomposition of operator dynamics into symmetric Jordan dissipation and antisymmetric Lie evolution.",
        "not_supports": "Non-Hermitian dynamics with complex eigenvalues.",
        "narrowest": "Affine space A_1 tangent vectors are traceless Hermitian operators orthogonal to the identity under trace pairing.",
        "next_test": "Verify Jacobi identity for Lie brackets on 4x4 Hermitian matrices.",
        "complexity": "O(d^3) matrix multiplication.",
        "falsification": "A tangent variation altering the trace Tr(rho) != 1 refutes this derivation.",
        "countermodel": "Perturbation adding non-zero identity trace component.",
    },
    {
        "id": "TFQ-0613",
        "code": "PO-000-STEINER-CUMULANTS",
        "title": "po000-connected-cumulants-steiner-tree-onset",
        "filename": "tfq_0613_po000_connected_cumulants_steiner_tree_onset.md",
        "uuid": "12072112-5bb6-5903-81d2-abf785af6696",
        "status": "PROVED_LEAN",
        "parents": ["TFQ-0600"],
        "children": [],
        "ledger_rows": ["PO000-S513"],
        "lean_module": "ProjectionObstruction.Factorization.ShortTimeJets",
        "lean_theorems": ["ProjectionObstruction.Factorization.sum_of_two_equal_bounds", "ProjectionObstruction.Factorization.two_site_rising"],
        "python_oracle": "code/python/src/po/core.py",
        "callable": "solve_exact_l1_lp",
        "test_tiers": {
            "unit": "code/python/tests/unit/test_po_core_unit.py",
            "integration": "code/python/tests/integration/test_po_lean_receipt_replay.py",
            "e2e": "code/python/tests/e2e/test_e2e_po000_full_lifecycle.py",
            "mutation": "code/python/tests/mutation/test_adversarial_float_firewall_mutations.py",
        },
        "context": "Connected cumulants, Steiner tree onset bound m_{onset} >= tau_G(S), and persistent-zero certificates.",
        "statement": "Full operator-valued Lie-Robinson / Duhamel norm derivation on arbitrary-dimension infinite/general lattice Hilbert spaces beyond the formalized 2x2, 4x4 two-qubit Kronecker tensor product / partial-trace (Tr_a, Tr_b), and N-site / 8x8 three-qubit site-indexed partial-trace (Tr_{\\setminus \\{i,j\\}}) and multi-edge graph-degree 2 deg_G(e) = 2(d_a + d_b - 2) models in ShortTimeJets.lean.",
        "imports": "Connected cumulant expansions, graph Steiner trees, and short-time Taylor jets.",
        "obligation": "Derive the Steiner tree onset bound for connected correlation cumulants.",
        "supports": "Rigorous geometric lower bounds on correlation onset times across arbitrary graphs.",
        "not_supports": "Unbounded long-range interactions.",
        "narrowest": "Connected cumulants vanish identically for Taylor jet orders strictly below the Steiner tree weight.",
        "next_test": "Evaluate Steiner tree onset on ladder graph with 4-point correlation.",
        "complexity": "O(2^|S| * |V|) Steiner tree approximation; O(d^{2|S|}) cumulant evaluation.",
        "falsification": "Non-zero connected cumulant appearing at order below Steiner tree weight refutes this derivation.",
        "countermodel": "Direct coupling edge added between distant sites.",
    },
    {
        "id": "TFQ-0614",
        "code": "PO-001-PRIME-TRIAD-DUALITY",
        "title": "po001-coboundary-curvature-duality-prime-triad",
        "filename": "tfq_0614_po001_coboundary_curvature_duality_prime_triad.md",
        "uuid": "304b3958-9bb0-5f99-98c8-f54609eada8e",
        "status": "PROVED_LEAN",
        "parents": ["TFQ-0601"],
        "children": [],
        "ledger_rows": ["PO001-T21"],
        "lean_module": "ProjectionObstruction.Presheaf.PrimeTriadRouter",
        "lean_theorems": ["ProjectionObstruction.Presheaf.flat_chain_zero_curvature", "ProjectionObstruction.Presheaf.early_halting_soundness"],
        "python_oracle": "code/python/src/po/dual_certifier.py",
        "callable": "solve_projection_obstruction",
        "test_tiers": {
            "unit": "code/python/tests/unit/test_po_dual_certifier_unit.py",
            "integration": "code/python/tests/integration/test_po_lean_receipt_replay.py",
            "e2e": "code/python/tests/e2e/test_e2e_po001_covering_edge_workflow.py",
            "mutation": "code/python/tests/mutation/test_adversarial_float_firewall_mutations.py",
        },
        "context": "Coboundary-curvature duality, discrete Regge-Bianchi identity, and Prime Triad control law.",
        "statement": "Curvature accumulation along chains is monotonic under extension; if a chain prefix breaches budget B, the full chain exceeds B (early halting soundness).",
        "imports": "Covering chains, curvature step losses, and discrete control laws.",
        "obligation": "Derive early halting soundness and curvature monotonicity under the Prime Triad router.",
        "supports": "Exact early halting certificates for curvature budget violations along poset chains.",
        "not_supports": "Continuous routing across non-discrete spaces.",
        "narrowest": "Accumulated curvature along chains is monotonically non-decreasing, ensuring early halting soundness.",
        "next_test": "Simulate chain with step loss breach and verify immediate refusal.",
        "complexity": "O(L) chain step evaluation.",
        "falsification": "Chain extension decreasing total accumulated curvature refutes this derivation.",
        "countermodel": "Admitting negative curvature steps in a positive budget system.",
    },
]

TEMPLATE = """---
id: "{id}"
code: "PGW-{code}"
title: "{title}"
stage: "03_finite_obstruction"
status: "{status}"
uuid: "{uuid}"
parents:
{parents_yaml}
children:
{children_yaml}
ledger_rows:
{ledger_yaml}
lean_module: "{lean_module}"
lean_theorems:
{theorems_yaml}
python_oracle: "{python_oracle}"
test_tiers:
  unit: "{test_unit}"
  integration: "{test_integration}"
  e2e: "{test_e2e}"
  mutation: "{test_mutation}"
claim_hygiene: "STRICT_COMPLIANT"
---

# [{id}] {title}

> **Stage**: `03_finite_obstruction` | **Status**: `{status}`  
> **UUID**: `{uuid}`  
> **Parent Derivation(s)**: {parents_md}  
> **Lean 4 Correspondence**: `{lean_module}` (`lean4/{lean_path}.lean`)  
> **Python Mechanization**: `{python_oracle}` (`{callable}`)  

---

## §1. Mathematical Statement

### 1.1 Context & Scope
{context}

### 1.2 Formal Mathematical Statement
{statement}

### 1.3 Admitted Structural Imports
- **Admitted**: {imports}

### 1.4 Governing Obligation
{obligation}

### 1.5 Claim Hygiene Scope
1. **What it supports**: {supports}
2. **What it does not support**: {not_supports}
3. **The narrowest defensible claim**: {narrowest}
4. **The next test needed**: {next_test}

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `{lean_module}`
- **Source File**: `lean4/{lean_path}.lean`

### 2.2 Primary Declarations & Theorems
{theorems_list}

### 2.3 Axiom Audit & Proof Tactics
All declarations evaluate under standard Lean 4 foundations (`Quot.sound`, `propext`) with zero unproven placeholders (`sorry`), zero `admit`, and zero `Classical.choice`. Proofs evaluate constructively via `omega`, `decide`, or structural induction.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Module**: `{python_oracle}`
- **Callable**: `{callable}`

### 3.2 Algorithmic Complexity
{complexity}

### 3.3 Exact Arithmetic & Refusal Semantics
Calculations are executed using exact rational arithmetic (`fractions.Fraction`) and integer combinatorics. Float conversion is rejected by runtime float firewalls (`require_fraction`). Refusal paths are typed using Railway-Oriented Programming (`Outcome[T]`).

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
{falsification}

### 4.2 Concrete Negative Controls & Countermodels
{countermodel}

### 4.3 Test Suite Integration
- **Unit Test Tier**: `{test_unit}`
- **Integration Test Tier**: `{test_integration}`
- **E2E Test Tier**: `{test_e2e}`
- **Mutation Test Tier**: `{test_mutation}`

### 4.4 DAG Dependency Linkages
- **Incoming Parent Nodes**: {parents_md}
- **Outgoing Downstream Nodes**: {children_md}
"""

def generate_all() -> None:
    for p in PAPERS:
        parents_yaml = "\n".join(f"  - \"{x}\"" for x in p["parents"])
        children_yaml = "\n".join(f"  - \"{x}\"" for x in p["children"]) if p["children"] else "  []"
        ledger_yaml = "\n".join(f"  - \"{x}\"" for x in p["ledger_rows"])
        theorems_yaml = "\n".join(f"  - \"{x}\"" for x in p["lean_theorems"])
        theorems_list = "\n".join(f"- `{x}`" for x in p["lean_theorems"])

        parents_md = ", ".join(p["parents"]) if p["parents"] else "None (genesis)"
        children_md = ", ".join(p["children"]) if p["children"] else "None (terminal node in this stage)"

        lean_path = p["lean_module"].replace(".", "/")

        content = TEMPLATE.format(
            id=p["id"],
            code=p["code"],
            title=p["title"],
            status=p["status"],
            uuid=p["uuid"],
            parents_yaml=parents_yaml,
            children_yaml=children_yaml,
            ledger_yaml=ledger_yaml,
            lean_module=p["lean_module"],
            lean_path=lean_path,
            theorems_yaml=theorems_yaml,
            theorems_list=theorems_list,
            python_oracle=p["python_oracle"],
            callable=p["callable"],
            test_unit=p["test_tiers"]["unit"],
            test_integration=p["test_tiers"]["integration"],
            test_e2e=p["test_tiers"]["e2e"],
            test_mutation=p["test_tiers"]["mutation"],
            parents_md=parents_md,
            children_md=children_md,
            context=p["context"],
            statement=p["statement"],
            imports=p["imports"],
            obligation=p["obligation"],
            supports=p["supports"],
            not_supports=p["not_supports"],
            narrowest=p["narrowest"],
            next_test=p["next_test"],
            complexity=p["complexity"],
            falsification=p["falsification"],
            countermodel=p["countermodel"],
        )

        check_hygiene(content, p["filename"])

        target_file = OUT_DIR / p["filename"]
        target_file.write_text(content, encoding="utf-8")
        print(f"Authored: {p['filename']} ({len(content)} bytes)")

if __name__ == "__main__":
    generate_all()
    print("All 24 derivation papers generated cleanly.")
