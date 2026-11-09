#!/usr/bin/env python3
"""Idempotent builder updating dag/derivation_dag.json with Slices S1-S8 (One Way of Seeing).

Registers:
- Five Lean 4.33.0 core modules and their source-bound verification receipts in `lean_inventory`:
  - `WitnessedDifference.CountingCost` (`docs/wdp_counting_cost_verification.json`)
  - `WitnessedDifference.CountingFailure` (`docs/wdp_counting_failure_verification.json`)
  - `WitnessedDifference.ReadoutPlurality` (`docs/wdp_readout_plurality_verification.json`)
  - `WitnessedDifference.BookkeepingObstruction` (`docs/wdp_bookkeeping_obstruction_verification.json`)
  - `WitnessedDifference.TwoMoves` (`docs/wdp_two_moves_verification.json`)
- Three OWED admission bridge nodes (`OWE-14`, `OWE-15`, `OWE-16`; avoiding `OWE-11`):
  - `reciprocity_admission` (`OWE-14`)
  - `capacity_conservation_admission` (`OWE-15`)
  - `sqrt2_scalar_action_admission` (`OWE-16`)
- Seven DERIVED nodes (`DER-76` through `DER-82`) covering Slices S1-S8.
- Written reasons on `IMG-03` and `IMG-04` explaining why they remain `IMAGINED` until the three admissions are discharged.
"""
from __future__ import annotations

import json
from pathlib import Path
import sys
from typing import Any

ROOT = Path(__file__).resolve().parents[1]
DAG_PATH = ROOT / "dag/derivation_dag.json"

NEW_LEAN_INVENTORY: list[dict[str, Any]] = [
    {
        "module": "WitnessedDifference.CountingCost",
        "source": "lean4/WitnessedDifference/CountingCost.lean",
        "receipt": "docs/wdp_counting_cost_verification.json",
        "theorems_checked": 6,
        "allowed_axioms": ["Quot.sound", "propext"],
    },
    {
        "module": "WitnessedDifference.CountingFailure",
        "source": "lean4/WitnessedDifference/CountingFailure.lean",
        "receipt": "docs/wdp_counting_failure_verification.json",
        "theorems_checked": 14,
        "allowed_axioms": ["Quot.sound", "propext"],
    },
    {
        "module": "WitnessedDifference.ReadoutPlurality",
        "source": "lean4/WitnessedDifference/ReadoutPlurality.lean",
        "receipt": "docs/wdp_readout_plurality_verification.json",
        "theorems_checked": 10,
        "allowed_axioms": ["Quot.sound", "propext"],
    },
    {
        "module": "WitnessedDifference.BookkeepingObstruction",
        "source": "lean4/WitnessedDifference/BookkeepingObstruction.lean",
        "receipt": "docs/wdp_bookkeeping_obstruction_verification.json",
        "theorems_checked": 3,
        "allowed_axioms": ["Quot.sound", "propext"],
    },
    {
        "module": "WitnessedDifference.TwoMoves",
        "source": "lean4/WitnessedDifference/TwoMoves.lean",
        "receipt": "docs/wdp_two_moves_verification.json",
        "theorems_checked": 9,
        "allowed_axioms": ["Quot.sound", "propext"],
    },
]

NEW_ADMISSIONS_CATALOG: dict[str, str] = {
    "reciprocity_admission": "OWE-14",
    "capacity_conservation_admission": "OWE-15",
    "sqrt2_scalar_action_admission": "OWE-16",
}

NEW_NODES: list[dict[str, Any]] = [
    {
        "id": "OWE-14",
        "code": "WDP-RECIPROCITY-ADMISSION-BRIDGE",
        "bucket": "OWED",
        "status_detail": "OPEN_PROOF_OBLIGATION",
        "layer": "6_OWED_BRIDGES",
        "title": "Presentation-Observation Reciprocity Admission Bridge (Move 1)",
        "statement": (
            "OWED: Under bare counting cost on two sectors (DER-76), probe independence is not "
            "symmetric (DER-78: independent_of_probe vs. independence_not_symmetric). Admitting "
            "presentation-observation reciprocity (Reciprocity in WitnessedDifference.TwoMoves) "
            "prices the symmetry of mutual probe independence across presentation and observation roles."
        ),
        "research_map_refs": ["N20", "RT-07"],
        "unpriced_inputs_or_admissions": ["reciprocity_admission"],
        "defines_admissions": ["reciprocity_admission"],
        "artifacts": {
            "lean_file": None,
            "lean_module": None,
            "receipt_json": None,
            "lean_theorems": [],
            "python_checks": ["scripts/check_one_way_of_seeing.py"],
            "doc_refs": ["docs/research_map.md"],
        },
    },
    {
        "id": "OWE-15",
        "code": "WDP-CAPACITY-CONSERVATION-ADMISSION-BRIDGE",
        "bucket": "OWED",
        "status_detail": "OPEN_PROOF_OBLIGATION",
        "layer": "6_OWED_BRIDGES",
        "title": "Witness Capacity Conservation Admission Bridge (Move 2)",
        "statement": (
            "OWED: Bare counting cost exhibits a +4 two-sector quadratic capacity defect "
            "(DER-77: counting_defect_two_sector) and allows a four-probe table reaching score 4 "
            "that violates quadratic capacity 8 > 4 (DER-79: ceiling_table_violates_capacity). "
            "Admitting witness capacity conservation under two-sector re-presentation "
            "(CapacityConservation and UpperCapacity in WitnessedDifference.TwoMoves) prices "
            "the quadratic conservation law."
        ),
        "research_map_refs": ["N20", "RT-11"],
        "unpriced_inputs_or_admissions": ["capacity_conservation_admission"],
        "defines_admissions": ["capacity_conservation_admission"],
        "artifacts": {
            "lean_file": None,
            "lean_module": None,
            "receipt_json": None,
            "lean_theorems": [],
            "python_checks": ["scripts/check_one_way_of_seeing.py"],
            "doc_refs": ["docs/research_map.md"],
        },
    },
    {
        "id": "OWE-16",
        "code": "WDP-SQRT2-SCALAR-ACTION-ADMISSION-BRIDGE",
        "bucket": "OWED",
        "status_detail": "OPEN_PROOF_OBLIGATION",
        "layer": "6_OWED_BRIDGES",
        "title": "Quadratic-Surd Scalar Action and Fixed Real Embedding Admission Bridge",
        "statement": (
            "OWED: Because 2 * a^2 != b^2 over nonzero integers (DER-62: int_two_mul_sq_ne_sq), "
            "normalized two-sector comparison requires quadratic-surd scalars in Z[sqrt(2)], where "
            "Galois conjugation produces a distinct normalized nonnegative readout "
            "(DER-80: qs2_both_readouts_normalise, qs2_readouts_diverge, qs2_order_reversal) and "
            "integer homogeneity (DER-82: polar_int_homogeneous) does not automatically select an "
            "embedding. Admitting a fixed real-embedded sqrt(2) scalar action prices the passage "
            "from integer polarization to IMG-03."
        ),
        "research_map_refs": ["N29", "RT-07"],
        "unpriced_inputs_or_admissions": ["sqrt2_scalar_action_admission"],
        "defines_admissions": ["sqrt2_scalar_action_admission"],
        "artifacts": {
            "lean_file": None,
            "lean_module": None,
            "receipt_json": None,
            "lean_theorems": [],
            "python_checks": ["scripts/check_one_way_of_seeing.py"],
            "doc_refs": ["docs/research_map.md"],
        },
    },
    {
        "id": "DER-76",
        "code": "WDP-COUNTING-COST-FORCED-DECLARED-WINDOW",
        "layer": "6_WDP_CANONICAL_REPLAY_AND_BRIDGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Bare Counting with Disjoint Additivity Forces an l1 Cost on a Declared Window",
        "statement": (
            "Constructive Lean 4.33.0 formalization in WitnessedDifference.CountingCost "
            "(Slice S1, 6 theorems, zero placeholders, zero Classical.choice): bare counting with "
            "disjoint additivity forces an l1 cost on a declared window with declared weights "
            "(iabs_nonneg, iabs_of_nonneg, iabs_neg, cost_nonneg, counting_cost_forced, "
            "counting_cost_forced_weighted)."
        ),
        "research_map_refs": ["N14", "OQ-07", "RT-11"],
        "unpriced_inputs_or_admissions": ["S0_lean_core_host", "S5_additive_cost_target"],
        "defines_admissions": [],
        "artifacts": {
            "lean_file": "lean4/WitnessedDifference/CountingCost.lean",
            "lean_module": "WitnessedDifference.CountingCost",
            "receipt_json": "docs/wdp_counting_cost_verification.json",
            "lean_theorems": [
                "iabs_nonneg",
                "iabs_of_nonneg",
                "iabs_neg",
                "cost_nonneg",
                "counting_cost_forced",
                "counting_cost_forced_weighted",
            ],
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "scripts/check_one_way_of_seeing.py",
            ],
            "doc_refs": ["docs/research_map.md", "dag/README.md"],
        },
    },
    {
        "id": "DER-77",
        "code": "WDP-COUNTING-ACCOUNT-CEILING-FOUR-AND-DEFECT",
        "layer": "6_WDP_CANONICAL_REPLAY_AND_BRIDGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Two-Setting Counting Readout Reaches Algebraic Ceiling 4 with +4 Capacity Defect",
        "statement": (
            "Constructive Lean 4.33.0 formalization in WitnessedDifference.CountingFailure "
            "(Slice S2, 6 theorems, zero placeholders, zero Classical.choice): exhibits an explicit "
            "two-setting integer table over declared denominator 4 with nonnegative entries, "
            "normalised totals, and even marginals that reaches four-probe total 16/4 = 4, "
            "alongside the +4 two-sector counting capacity defect "
            "(tbl_nonneg, tbl_normalised, marginal_first, marginal_second, readout_reaches_four, "
            "counting_defect_two_sector)."
        ),
        "research_map_refs": ["N20", "RT-11"],
        "unpriced_inputs_or_admissions": ["S0_lean_core_host", "S5_additive_cost_target"],
        "defines_admissions": [],
        "artifacts": {
            "lean_file": "lean4/WitnessedDifference/CountingFailure.lean",
            "lean_module": "WitnessedDifference.CountingFailure",
            "receipt_json": "docs/wdp_counting_failure_verification.json",
            "lean_theorems": [
                "tbl_nonneg",
                "tbl_normalised",
                "marginal_first",
                "marginal_second",
                "readout_reaches_four",
                "counting_defect_two_sector",
            ],
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "scripts/check_one_way_of_seeing.py",
            ],
            "doc_refs": ["docs/research_map.md", "dag/README.md"],
        },
    },
    {
        "id": "DER-78",
        "code": "WDP-COUNTING-COST-ONE-WAY-INDEPENDENCE",
        "layer": "6_WDP_CANONICAL_REPLAY_AND_BRIDGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Asymmetry of Probe Independence Under Two-Sector Counting Cost",
        "statement": (
            "Constructive Lean 4.33.0 formalization in WitnessedDifference.CountingFailure "
            "(Slice S3, 2 theorems, zero placeholders, zero Classical.choice): shows that under "
            "the two-sector counting cost, presentation [1,0] is independent of probe [1,-1] "
            "across all rational scalings p/q with q > 0 (independent_of_probe), whereas [1,-1] "
            "fails reverse independence at t = -1 (independence_not_symmetric)."
        ),
        "research_map_refs": ["N20", "RT-07"],
        "unpriced_inputs_or_admissions": ["S0_lean_core_host", "S5_additive_cost_target"],
        "defines_admissions": [],
        "artifacts": {
            "lean_file": "lean4/WitnessedDifference/CountingFailure.lean",
            "lean_module": "WitnessedDifference.CountingFailure",
            "receipt_json": "docs/wdp_counting_failure_verification.json",
            "lean_theorems": [
                "independent_of_probe",
                "independence_not_symmetric",
            ],
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "scripts/check_one_way_of_seeing.py",
            ],
            "doc_refs": ["docs/research_map.md", "dag/README.md"],
        },
    },
    {
        "id": "DER-79",
        "code": "WDP-WITNESS-CAPACITY-VIOLATION-AND-BOUND",
        "layer": "6_WDP_CANONICAL_REPLAY_AND_BRIDGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Witness Capacity Violation by Ceiling-4 Table and Integer Capacity Bound",
        "statement": (
            "Constructive Lean 4.33.0 formalization in WitnessedDifference.CountingFailure "
            "(Slice S4, 6 theorems, zero placeholders, zero Classical.choice): establishes that "
            "the ceiling-4 table yields squared sector sum 8 > 4 whereas the all-agree table "
            "respects 4 <= 4, and derives the integer inequality (a+b)^2 <= 2*(a^2+b^2) bounding "
            "any capacity-respecting readout by s^2 <= 8 (ceiling_table_violates_capacity, "
            "all_agree_table_respects_capacity, int_sq_nonneg, two_point_sq_identity, "
            "sum_sq_le_two_mul, readout_sq_le_eight)."
        ),
        "research_map_refs": ["N20", "RT-11"],
        "unpriced_inputs_or_admissions": ["S0_lean_core_host", "S5_additive_cost_target"],
        "defines_admissions": [],
        "artifacts": {
            "lean_file": "lean4/WitnessedDifference/CountingFailure.lean",
            "lean_module": "WitnessedDifference.CountingFailure",
            "receipt_json": "docs/wdp_counting_failure_verification.json",
            "lean_theorems": [
                "ceiling_table_violates_capacity",
                "all_agree_table_respects_capacity",
                "int_sq_nonneg",
                "two_point_sq_identity",
                "sum_sq_le_two_mul",
                "readout_sq_le_eight",
            ],
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "scripts/check_one_way_of_seeing.py",
            ],
            "doc_refs": ["docs/research_map.md", "dag/README.md"],
        },
    },
    {
        "id": "DER-80",
        "code": "WDP-READOUT-PLURALITY-QUARTIC-AND-QS2-CONJUGATE",
        "layer": "6_WDP_CANONICAL_REPLAY_AND_BRIDGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Readout Non-Uniqueness: Quartic Conservation Failure and Z[sqrt(2)] Galois Conjugate Plurality",
        "statement": (
            "Constructive Lean 4.33.0 formalization in WitnessedDifference.ReadoutPlurality "
            "(Slice S5, 10 theorems, zero placeholders, zero Classical.choice): shows that "
            "two-sector comparison on [3,4,0] conserves the quadratic total (50 = 50) but breaks "
            "the quartic total (1348 != 2402), while over QS2 (Z[sqrt(2)]) both the standard "
            "quadratic readout and its Galois conjugate are nonnegative, conserve two-sector totals, "
            "and normalise to 289/289 = 1 on 17*c = (-(3+8*sqrt(2)), 12-2*sqrt(2)) yet diverge with "
            "reversed sector ordering, and the equal-weight average g_half(a+b*sqrt(2)) = a^2 + 2*b^2 "
            "fails multiplicativity (17 != 9)."
        ),
        "research_map_refs": ["N29", "RT-07"],
        "unpriced_inputs_or_admissions": [
            "S0_lean_core_host",
            "S5_additive_cost_target",
            "M1_carrier_multiplicity",
        ],
        "defines_admissions": [],
        "artifacts": {
            "lean_file": "lean4/WitnessedDifference/ReadoutPlurality.lean",
            "lean_module": "WitnessedDifference.ReadoutPlurality",
            "receipt_json": "docs/wdp_readout_plurality_verification.json",
            "lean_theorems": [
                "quadratic_conserved_two_sector",
                "quartic_not_conserved_two_sector",
                "qs2_weights",
                "qs2_weights_nonneg",
                "qs2_both_readouts_normalise",
                "qs2_readouts_diverge",
                "qs2_order_reversal",
                "g_half_nonneg",
                "g_half_two_sector_conserved",
                "g_half_sq_ne",
            ],
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "scripts/check_one_way_of_seeing.py",
            ],
            "doc_refs": ["docs/research_map.md", "dag/README.md"],
        },
    },
    {
        "id": "DER-81",
        "code": "WDP-REDUCIBLE-BOOKKEEPING-AND-FINITE-SYMMETRY-OBSTRUCTION",
        "layer": "6_WDP_CANONICAL_REPLAY_AND_BRIDGE",
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
        "title": "Self-Dual Nonnegative Cone Reducibility and Order-8 Counting Symmetry Obstruction",
        "statement": (
            "Constructive Lean 4.33.0 formalization in WitnessedDifference.BookkeepingObstruction "
            "(Slice S6, 3 theorems, zero placeholders, zero Classical.choice): shows that the "
            "two-sector nonnegative cone is self-dual (nonneg_pairs_self_dual), decomposes into "
            "single-sector components with zero cross-pairing (nonneg_splits_with_zero_pairing), "
            "and admits only 8 cost-preserving integer linear automorphisms "
            "(cost_preserving_is_signed_permutation)."
        ),
        "research_map_refs": ["N20", "RT-11"],
        "unpriced_inputs_or_admissions": ["S0_lean_core_host", "S5_additive_cost_target"],
        "defines_admissions": [],
        "artifacts": {
            "lean_file": "lean4/WitnessedDifference/BookkeepingObstruction.lean",
            "lean_module": "WitnessedDifference.BookkeepingObstruction",
            "receipt_json": "docs/wdp_bookkeeping_obstruction_verification.json",
            "lean_theorems": [
                "nonneg_pairs_self_dual",
                "nonneg_splits_with_zero_pairing",
                "cost_preserving_is_signed_permutation",
            ],
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "scripts/check_one_way_of_seeing.py",
            ],
            "doc_refs": ["docs/research_map.md", "dag/README.md"],
        },
    },
    {
        "id": "DER-82",
        "code": "WDP-TWO-MOVES-POLAR-PAIRING-AND-UNIQUENESS",
        "layer": "6_WDP_CANONICAL_REPLAY_AND_BRIDGE",
        "bucket": "DERIVED",
        "status_detail": "DERIVED_CONDITIONALLY",
        "title": "Conditional Closure Under the Two Moves: Polar Bi-Additivity, Integer Homogeneity, Capacity Bound, Reciprocity, and Readout Uniqueness",
        "statement": (
            "Constructive Lean 4.33.0 formalization in WitnessedDifference.TwoMoves "
            "(Slices S7-S8, 9 theorems, zero placeholders, zero Classical.choice): conditional on "
            "presentation-observation reciprocity (OWE-14), witness capacity conservation (OWE-15), "
            "and quadratic-surd scalar action (OWE-16), derives full capacity conservation from its "
            "upper half (upper_implies_law), bi-additivity and integer homogeneity of the polarised "
            "pairing (polar_additive, polar_additive_right, polar_int_homogeneous, "
            "polar_int_homogeneous_right, four_N_linear_comb), the discrete integer Cauchy-Schwarz "
            "capacity bound polar(u,v)^2 <= 16*N(u)*N(v) (law_implies_capacity_bound), "
            "presentation-observation reciprocity (law_implies_reciprocity), and uniqueness of the "
            "polarised readout on the integer carrier (polar_is_the_readout)."
        ),
        "research_map_refs": ["N20", "N29", "RT-07"],
        "unpriced_inputs_or_admissions": [
            "S0_lean_core_host",
            "S5_additive_cost_target",
            "reciprocity_admission",
            "capacity_conservation_admission",
            "sqrt2_scalar_action_admission",
        ],
        "defines_admissions": [],
        "artifacts": {
            "lean_file": "lean4/WitnessedDifference/TwoMoves.lean",
            "lean_module": "WitnessedDifference.TwoMoves",
            "receipt_json": "docs/wdp_two_moves_verification.json",
            "lean_theorems": [
                "upper_implies_law",
                "polar_additive",
                "polar_additive_right",
                "polar_int_homogeneous",
                "polar_int_homogeneous_right",
                "four_N_linear_comb",
                "law_implies_capacity_bound",
                "law_implies_reciprocity",
                "polar_is_the_readout",
            ],
            "python_checks": [
                "scripts/check_primitive_difference.py",
                "scripts/check_one_way_of_seeing.py",
            ],
            "doc_refs": ["docs/research_map.md", "dag/README.md"],
        },
    },
]

NEW_EDGES: list[dict[str, str]] = [
    # Required admission edges for DER-76 .. DER-82
    {
        "from": "OWE-01",
        "to": "DER-76",
        "kind": "requires_admission",
        "note": "CountingCost requires the Lean 4.33.0 core host substrate (S0).",
    },
    {
        "from": "OWE-03",
        "to": "DER-76",
        "kind": "requires_admission",
        "note": "CountingCost requires the additive integer cost target (S5).",
    },
    {
        "from": "OWE-01",
        "to": "DER-77",
        "kind": "requires_admission",
        "note": "CountingFailure Slice S2 requires the Lean 4.33.0 core host substrate (S0).",
    },
    {
        "from": "OWE-03",
        "to": "DER-77",
        "kind": "requires_admission",
        "note": "CountingFailure Slice S2 requires the additive integer cost target (S5).",
    },
    {
        "from": "OWE-01",
        "to": "DER-78",
        "kind": "requires_admission",
        "note": "CountingFailure Slice S3 requires the Lean 4.33.0 core host substrate (S0).",
    },
    {
        "from": "OWE-03",
        "to": "DER-78",
        "kind": "requires_admission",
        "note": "CountingFailure Slice S3 requires the additive integer cost target (S5).",
    },
    {
        "from": "OWE-01",
        "to": "DER-79",
        "kind": "requires_admission",
        "note": "CountingFailure Slice S4 requires the Lean 4.33.0 core host substrate (S0).",
    },
    {
        "from": "OWE-03",
        "to": "DER-79",
        "kind": "requires_admission",
        "note": "CountingFailure Slice S4 requires the additive integer cost target (S5).",
    },
    {
        "from": "OWE-01",
        "to": "DER-80",
        "kind": "requires_admission",
        "note": "ReadoutPlurality Slice S5 requires the Lean 4.33.0 core host substrate (S0).",
    },
    {
        "from": "OWE-03",
        "to": "DER-80",
        "kind": "requires_admission",
        "note": "ReadoutPlurality Slice S5 requires the additive integer cost target (S5).",
    },
    {
        "from": "OWE-04",
        "to": "DER-80",
        "kind": "requires_admission",
        "note": "ReadoutPlurality Slice S5 requires multi-sector carrier multiplicity (M1).",
    },
    {
        "from": "OWE-01",
        "to": "DER-81",
        "kind": "requires_admission",
        "note": "BookkeepingObstruction Slice S6 requires the Lean 4.33.0 core host substrate (S0).",
    },
    {
        "from": "OWE-03",
        "to": "DER-81",
        "kind": "requires_admission",
        "note": "BookkeepingObstruction Slice S6 requires the additive integer cost target (S5).",
    },
    {
        "from": "OWE-01",
        "to": "DER-82",
        "kind": "requires_admission",
        "note": "TwoMoves Slices S7-S8 require the Lean 4.33.0 core host substrate (S0).",
    },
    {
        "from": "OWE-03",
        "to": "DER-82",
        "kind": "requires_admission",
        "note": "TwoMoves Slices S7-S8 require the additive integer cost target (S5).",
    },
    {
        "from": "OWE-14",
        "to": "DER-82",
        "kind": "requires_admission",
        "note": "TwoMoves Slices S7-S8 price presentation-observation reciprocity via OWE-14.",
    },
    {
        "from": "OWE-15",
        "to": "DER-82",
        "kind": "requires_admission",
        "note": "TwoMoves Slices S7-S8 price witness capacity conservation via OWE-15.",
    },
    {
        "from": "OWE-16",
        "to": "DER-82",
        "kind": "requires_admission",
        "note": "TwoMoves Slices S7-S8 price the fixed real-embedded sqrt(2) scalar action via OWE-16.",
    },
    # Derivation edges across S1-S8
    {
        "from": "DER-14",
        "to": "DER-76",
        "kind": "derives",
        "note": "Sign-invariance and unit normalisation in DER-14 feed the declared-window counting cost in DER-76.",
    },
    {
        "from": "DER-27",
        "to": "DER-76",
        "kind": "derives",
        "note": "Orbit-decomposed sector weights in DER-27 feed weighted counting cost in DER-76.",
    },
    {
        "from": "DER-76",
        "to": "DER-77",
        "kind": "derives",
        "note": "Declared-window counting cost in DER-76 evaluates the +4 two-sector defect and ceiling-4 table in DER-77.",
    },
    {
        "from": "DER-48",
        "to": "DER-77",
        "kind": "derives",
        "note": "Bounded dual probe evaluation in DER-48 supplies the four-probe correlator structure in DER-77.",
    },
    {
        "from": "DER-76",
        "to": "DER-78",
        "kind": "derives",
        "note": "Two-sector counting cost in DER-76 witnesses one-way probe independence in DER-78.",
    },
    {
        "from": "DER-77",
        "to": "DER-79",
        "kind": "derives",
        "note": "The ceiling-4 table from DER-77 violates the quadratic witness capacity bound in DER-79.",
    },
    {
        "from": "DER-76",
        "to": "DER-80",
        "kind": "derives",
        "note": "Declared-window sector totals from DER-76 contrast with quartic and Z[sqrt(2)] readouts in DER-80.",
    },
    {
        "from": "DER-62",
        "to": "DER-80",
        "kind": "derives",
        "note": "Two-point Parseval identity and 2-adic sqrt(2) obstruction in DER-62 motivate QS2 readout plurality in DER-80.",
    },
    {
        "from": "DER-76",
        "to": "DER-81",
        "kind": "derives",
        "note": "Two-sector counting cost in DER-76 restricts cost-preserving integer maps to the order-8 group in DER-81.",
    },
    {
        "from": "DER-55",
        "to": "DER-81",
        "kind": "derives",
        "note": "Higher cochain sector splitting in DER-55 parallels reducible nonnegative bookkeeping in DER-81.",
    },
    {
        "from": "DER-78",
        "to": "DER-82",
        "kind": "derives",
        "note": "Failure of counting-cost independence symmetry in DER-78 motivates reciprocity in DER-82.",
    },
    {
        "from": "DER-79",
        "to": "DER-82",
        "kind": "derives",
        "note": "Witness capacity bound in DER-79 motivates capacity conservation and the polar Cauchy-Schwarz bound in DER-82.",
    },
    {
        "from": "DER-80",
        "to": "DER-82",
        "kind": "derives",
        "note": "Readout plurality in DER-80 scopes integer polar uniqueness in DER-82 to a declared scalar embedding.",
    },
    {
        "from": "DER-81",
        "to": "DER-82",
        "kind": "derives",
        "note": "Reducible nonnegative bookkeeping in DER-81 motivates cross-sector polar pairing in DER-82.",
    },
    {
        "from": "DER-51",
        "to": "DER-82",
        "kind": "derives",
        "note": "Weak-strong duality pairing in DER-51 connects to the polarised pairing in DER-82.",
    },
    {
        "from": "DER-61",
        "to": "DER-82",
        "kind": "derives",
        "note": "Dagger observer pairing in DER-61 aligns with symmetric polar readout uniqueness in DER-82.",
    },
    {
        "from": "DER-62",
        "to": "DER-82",
        "kind": "derives",
        "note": "Two-point quadratic conservation in DER-62 instantiates capacity conservation in DER-82.",
    },
    # Motivates-bridge edges to IMG-03 and IMG-04
    {
        "from": "DER-79",
        "to": "IMG-04",
        "kind": "motivates_bridge",
        "note": "Quadratic witness capacity bound s^2 <= 8 in DER-79 motivates the finite quantum frame additivity stage in IMG-04.",
    },
    {
        "from": "DER-82",
        "to": "IMG-03",
        "kind": "motivates_bridge",
        "note": "Conditional polar uniqueness over Int in DER-82 motivates IMG-03 while keeping IMG-03 IMAGINED pending OWE-14, OWE-15, and OWE-16.",
    },
]


def _build_wave2_and_po_extension() -> tuple[list[dict[str, Any]], list[dict[str, Any]], list[dict[str, Any]]]:
    import re
    if str(ROOT / "scripts") not in sys.path:
        sys.path.insert(0, str(ROOT / "scripts"))
    import author_m4_papers as m4
    import author_m5_papers as m5
    import check_primitive_difference as cpd
    import generate_all_missing_derivation_papers as g_ext
    import generate_wdp_derivation_papers as g_w1
    import register_m5_dag_nodes as r5
    import register_wave2_dag_nodes as r2

    ext_inventory: list[dict[str, Any]] = []
    for mod, rec_rel in cpd.RECEIPTS.items():
        rec_data = json.loads((ROOT / rec_rel).read_text(encoding="utf-8"))
        ext_inventory.append(
            {
                "module": mod,
                "source": rec_data["source"],
                "receipt": rec_rel,
                "theorems_checked": rec_data["theorems_checked"],
                "allowed_axioms": rec_data["allowed_axioms"],
            }
        )

    ext_nodes: list[dict[str, Any]] = []
    ext_edges: list[dict[str, Any]] = []

    # 1. 25 Wave 2 Canonical Chapter nodes (TFQ-0537 .. TFQ-0557)
    papers_w2_dir = ROOT / "dag" / "derivations" / "06_wdp"
    w1_ids = [s["id"] for s in g_w1.NODES_SPEC]
    for idx, nid in enumerate(r2.ORDERED_NODE_IDS):
        num = nid.split("-")[1]
        paper_file = sorted(papers_w2_dir.glob(f"tfq_{num}_*.md"))[0]
        content = paper_file.read_text(encoding="utf-8")
        uuid_val = re.search(r'uuid:\s*"([^"]+)"', content).group(1)
        code_val = re.search(r'code:\s*"([^"]+)"', content).group(1)
        mod_val = re.search(r'lean_module:\s*"([^"]+)"', content).group(1)
        py_val = re.search(r'python_oracle:\s*"([^"]+)"', content).group(1)
        rec_rel = cpd.RECEIPTS[mod_val]
        rec_data = json.loads((ROOT / rec_rel).read_text(encoding="utf-8"))
        thm_names = list(rec_data["dependencies"].keys())
        doc_rel = f"dag/derivations/06_wdp/{paper_file.name}"
        children_w2 = [r2.ORDERED_NODE_IDS[idx + 1]] if idx + 1 < len(r2.ORDERED_NODE_IDS) else [w1_ids[0]]

        ext_nodes.append(
            {
                "id": nid,
                "code": code_val,
                "uuid": uuid_val,
                "parents": ["DER-06"] if idx == 0 else [r2.ORDERED_NODE_IDS[idx - 1]],
                "children": children_w2,
                "stage": "06_wdp",
                "claim_type": "SOURCE_RECORD",
                "bucket": "DERIVED",
                "layer": "6_WDP_CANONICAL_CHAPTER",
                "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
                "title": r2.CLEAN_TITLES[nid],
                "statement": r2.CLEAN_STATEMENTS[nid],
                "research_map_refs": ["N14", "RT-07"],
                "unpriced_inputs_or_admissions": ["S0_lean_core_host"],
                "defines_admissions": [],
                "lean_module": mod_val,
                "lean_theorems": thm_names,
                "python_module": py_val,
                "artifacts": {
                    "lean_file": rec_data["source"],
                    "lean_module": mod_val,
                    "receipt_json": rec_rel,
                    "lean_theorems": thm_names,
                    "python_checks": [
                        "scripts/check_primitive_difference.py",
                        "scripts/check_wave2_and_po.py",
                    ],
                    "doc_refs": [
                        "docs/research_map.md",
                        doc_rel,
                    ],
                },
            }
        )
        ext_edges.append(
            {
                "from": "OWE-01",
                "to": nid,
                "kind": "requires_admission",
                "note": f"Node {nid} requires explicit admission(s) provided by OWE-01.",
            }
        )
        if idx == 0:
            ext_edges.append(
                {
                    "from": "DER-06",
                    "to": nid,
                    "kind": "derives",
                    "note": "Pointed relation apartness extends minimal separation regime.",
                }
            )
        else:
            prev_nid = r2.ORDERED_NODE_IDS[idx - 1]
            ext_edges.append(
                {
                    "from": prev_nid,
                    "to": nid,
                    "kind": "derives",
                    "note": f"Canonical progression derives {nid} from {prev_nid}.",
                }
            )

    # 2. 36 Wave 1 WDP Batch Derivation nodes (TFQ-0293 .. TFQ-1027)
    for idx, spec in enumerate(g_w1.NODES_SPEC):
        nid = spec["id"]
        paper_file = papers_w2_dir / spec["filename"]
        mod_val = spec["lean_mod"]
        py_val = spec["py_mod"]
        rec_rel = cpd.RECEIPTS[mod_val]
        rec_data = json.loads((ROOT / rec_rel).read_text(encoding="utf-8"))
        thm_names = list(rec_data["dependencies"].keys())
        doc_rel = f"dag/derivations/06_wdp/{spec['filename']}"
        parent_id = "TFQ-0557" if idx == 0 else w1_ids[idx - 1]
        children_ids = [w1_ids[idx + 1]] if idx + 1 < len(w1_ids) else []
        title_human = " ".join(w.capitalize() for w in spec["title"].split("-"))
        stmt_human = g_ext.sanitize_hygiene(f"{spec['ctx']} {spec['narrowest']}")

        ext_nodes.append(
            {
                "id": nid,
                "code": spec["code"],
                "uuid": spec["uuid"],
                "parents": [parent_id],
                "children": children_ids,
                "stage": "06_wdp",
                "claim_type": spec["status"],
                "bucket": "DERIVED",
                "layer": "6_WDP_CANONICAL_CHAPTER",
                "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
                "title": title_human,
                "statement": stmt_human,
                "research_map_refs": ["N14", "RT-07"],
                "unpriced_inputs_or_admissions": ["S0_lean_core_host"],
                "defines_admissions": [],
                "lean_module": mod_val,
                "lean_theorems": thm_names,
                "python_module": py_val,
                "artifacts": {
                    "lean_file": rec_data["source"],
                    "lean_module": mod_val,
                    "receipt_json": rec_rel,
                    "lean_theorems": thm_names,
                    "python_checks": [
                        "scripts/check_primitive_difference.py",
                        "scripts/check_wave2_and_po.py",
                    ],
                    "doc_refs": [
                        "docs/research_map.md",
                        doc_rel,
                    ],
                },
            }
        )
        ext_edges.append(
            {
                "from": "OWE-01",
                "to": nid,
                "kind": "requires_admission",
                "note": f"Node {nid} requires explicit admission(s) provided by OWE-01.",
            }
        )
        ext_edges.append(
            {
                "from": parent_id,
                "to": nid,
                "kind": "derives",
                "note": f"Wave 1 WDP progression derives {nid} from {parent_id}.",
            }
        )

    # 3. 24 Milestone 4 Finite Obstruction & Gauge Selection nodes
    papers_m4_dir = ROOT / "dag" / "derivations" / "03_finite_obstruction"
    for p in m4.PAPERS:
        nid = p["id"]
        paper_file = papers_m4_dir / p["filename"]
        content = paper_file.read_text(encoding="utf-8")
        code_val = re.search(r'code:\s*"([^"]+)"', content).group(1)
        title_h1 = re.search(r"^#\s+TFQ-\d+:\s*(.+)$", content, re.M)
        title_val = title_h1.group(1).strip() if title_h1 else p["title"].replace("-", " ").title()
        mod_val = p["lean_module"]
        rec_rel = cpd.RECEIPTS[mod_val]
        rec_data = json.loads((ROOT / rec_rel).read_text(encoding="utf-8"))
        thm_names = list(rec_data["dependencies"].keys())
        doc_rel = f"dag/derivations/03_finite_obstruction/{p['filename']}"
        parents = ["DER-09" if par == "TFQ-0002" else par for par in p["parents"]]
        children = list(p["children"])
        if nid == "TFQ-0614" and "TFQ-0615" not in children:
            children.append("TFQ-0615")

        ext_nodes.append(
            {
                "id": nid,
                "code": code_val,
                "uuid": p["uuid"],
                "parents": parents,
                "children": children,
                "stage": "03_finite_obstruction",
                "claim_type": p["status"],
                "bucket": "DERIVED",
                "layer": "3_FINITE_OBSTRUCTION_AND_GAUGE",
                "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
                "title": title_val,
                "statement": p["statement"],
                "research_map_refs": ["N08", "RT-03"],
                "unpriced_inputs_or_admissions": ["S0_lean_core_host"],
                "defines_admissions": [],
                "lean_module": mod_val,
                "lean_theorems": thm_names,
                "python_module": p["python_oracle"],
                "artifacts": {
                    "lean_file": rec_data["source"],
                    "lean_module": mod_val,
                    "receipt_json": rec_rel,
                    "lean_theorems": thm_names,
                    "python_checks": [
                        "scripts/check_primitive_difference.py",
                        "scripts/check_wave2_and_po.py",
                    ],
                    "doc_refs": [
                        "docs/research_map.md",
                        doc_rel,
                    ],
                },
            }
        )
        ext_edges.append(
            {
                "from": "OWE-01",
                "to": nid,
                "kind": "requires_admission",
                "note": f"Node {nid} requires explicit admission(s) provided by OWE-01.",
            }
        )
        for par in parents:
            ext_edges.append(
                {
                    "from": par,
                    "to": nid,
                    "kind": "derives",
                    "note": f"Finite obstruction progression derives {nid} from {par}.",
                }
            )

    # 4. 64 Milestone 5 WDP nodes (TFQ-0615 .. TFQ-0678)
    m5_ids = [p[0] for p in m5.PAPERS]
    wdp_ext_ids = [s[0] for s in g_ext.NEW_24_SPECS if s[3] == "06_wdp"]
    for idx, (nid, filename, code, title_slug, lean_mod, lean_thms, _ledger_rows, py_oracle, _p_decl, _c_decl) in enumerate(m5.PAPERS):
        paper_file = papers_w2_dir / filename
        content = paper_file.read_text(encoding="utf-8")
        m_uuid = re.search(r'uuid:\s*"([^"]+)"', content)
        uuid_val = m_uuid.group(1) if m_uuid else ""
        rec_rel = cpd.RECEIPTS[lean_mod]
        rec_data = json.loads((ROOT / rec_rel).read_text(encoding="utf-8"))
        thm_names = list(rec_data["dependencies"].keys())
        doc_rel = f"dag/derivations/06_wdp/{filename}"
        parent_id = "TFQ-0614" if idx == 0 else m5_ids[idx - 1]
        children_ids = [m5_ids[idx + 1]] if idx + 1 < len(m5_ids) else [wdp_ext_ids[0]]

        ext_nodes.append(
            {
                "id": nid,
                "code": code,
                "uuid": uuid_val,
                "parents": [parent_id],
                "children": children_ids,
                "stage": "06_wdp",
                "claim_type": "SOURCE_RECORD",
                "bucket": "DERIVED",
                "layer": "6_WDP_CANONICAL_CHAPTER",
                "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
                "title": r5.clean_title(title_slug),
                "statement": r5.clean_statement(title_slug, lean_thms),
                "research_map_refs": ["N14", "RT-07"],
                "unpriced_inputs_or_admissions": ["S0_lean_core_host"],
                "defines_admissions": [],
                "lean_module": lean_mod,
                "lean_theorems": thm_names,
                "python_module": py_oracle,
                "artifacts": {
                    "lean_file": rec_data["source"],
                    "lean_module": lean_mod,
                    "receipt_json": rec_rel,
                    "lean_theorems": thm_names,
                    "python_checks": [
                        "scripts/check_primitive_difference.py",
                        "scripts/check_wave2_and_po.py",
                    ],
                    "doc_refs": [
                        "docs/research_map.md",
                        doc_rel,
                    ],
                },
            }
        )
        ext_edges.append(
            {
                "from": "OWE-01",
                "to": nid,
                "kind": "requires_admission",
                "note": f"Node {nid} requires explicit admission(s) provided by OWE-01.",
            }
        )
        ext_edges.append(
            {
                "from": parent_id,
                "to": nid,
                "kind": "derives",
                "note": f"Canonical progression derives {nid} from {parent_id}.",
            }
        )

    # 5. 24 Newly Registered PO & WDP Module Nodes (TFQ-0679 .. TFQ-0702)
    po_ext_ids = [s[0] for s in g_ext.NEW_24_SPECS if s[3] == "03_finite_obstruction"]
    for spec in g_ext.NEW_24_SPECS:
        nid, code, title_slug, stage, lean_mod, py_oracle, _u, _i, _e, _m, desc = spec
        num = nid.split("-")[1]
        filename = f"tfq_{num}_{g_ext.slugify(title_slug)}.md"
        doc_rel = f"dag/derivations/{stage}/{filename}"
        paper_file = ROOT / doc_rel
        content = paper_file.read_text(encoding="utf-8")
        uuid_val = re.search(r'uuid:\s*"([^"]+)"', content).group(1)
        rec_rel = cpd.RECEIPTS[lean_mod]
        rec_data = json.loads((ROOT / rec_rel).read_text(encoding="utf-8"))
        thm_names = list(rec_data["dependencies"].keys())

        if stage == "03_finite_obstruction":
            idx = po_ext_ids.index(nid)
            parent_id = "DER-09" if idx == 0 else po_ext_ids[idx - 1]
            children_ids = [po_ext_ids[idx + 1]] if idx + 1 < len(po_ext_ids) else []
            layer_val = "3_FINITE_OBSTRUCTION_AND_GAUGE"
            rm_refs = ["N08", "RT-03"]
        else:
            idx = wdp_ext_ids.index(nid)
            parent_id = "TFQ-0678" if idx == 0 else wdp_ext_ids[idx - 1]
            children_ids = [wdp_ext_ids[idx + 1]] if idx + 1 < len(wdp_ext_ids) else []
            layer_val = "6_WDP_CANONICAL_CHAPTER"
            rm_refs = ["N14", "RT-07"]

        title_human = " ".join(w.capitalize() for w in title_slug.split("-"))
        stmt = g_ext.sanitize_hygiene(
            f"{desc} Constructively formalized in Lean 4.33.0 module {lean_mod} "
            f"across {len(thm_names)} checked declaration(s)."
        )

        ext_nodes.append(
            {
                "id": nid,
                "code": code,
                "uuid": uuid_val,
                "parents": [parent_id],
                "children": children_ids,
                "stage": stage,
                "claim_type": "DERIVED",
                "bucket": "DERIVED",
                "layer": layer_val,
                "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
                "title": title_human,
                "statement": stmt,
                "research_map_refs": rm_refs,
                "unpriced_inputs_or_admissions": ["S0_lean_core_host"],
                "defines_admissions": [],
                "lean_module": lean_mod,
                "lean_theorems": thm_names,
                "python_module": py_oracle,
                "artifacts": {
                    "lean_file": rec_data["source"],
                    "lean_module": lean_mod,
                    "receipt_json": rec_rel,
                    "lean_theorems": thm_names,
                    "python_checks": [
                        "scripts/check_primitive_difference.py",
                        "scripts/check_wave2_and_po.py",
                        *(
                            [py_oracle]
                            if py_oracle == "code/python/src/wdp/standalone_calculi/witnessed_reasoning.py"
                            else []
                        ),
                    ],
                    "doc_refs": [
                        "docs/research_map.md",
                        doc_rel,
                    ],
                },
            }
        )
        ext_edges.append(
            {
                "from": "OWE-01",
                "to": nid,
                "kind": "requires_admission",
                "note": f"Node {nid} requires explicit admission(s) provided by OWE-01.",
            }
        )
        ext_edges.append(
            {
                "from": parent_id,
                "to": nid,
                "kind": "derives",
                "note": f"Canonical progression derives {nid} from {parent_id}.",
            }
        )

    # 6. DER-86 OccurrenceLadder node
    occ_rec_rel = cpd.RECEIPTS["OccurrenceLadder"]
    occ_rec_data = json.loads((ROOT / occ_rec_rel).read_text(encoding="utf-8"))
    occ_thms = list(occ_rec_data["dependencies"].keys())
    ext_nodes.append(
        {
            "id": "DER-86",
            "code": "OCCURRENCE-LADDER-POSSIBLE-OCCURRED-WITNESSED-RETAINED",
            "bucket": "DERIVED",
            "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
            "layer": "1_MINIMAL_CHAIN_CORE",
            "title": "Occurrence Ladder: Asserted, Irreflexive, Readout-Separated, Occurred, and Retained Witnessing",
            "statement": (
                "In lean4/OccurrenceLadder.lean: separates asserted difference, irreflexive difference, "
                "readout separation, recorded occurrence, and retained observable consequence across the EvModel "
                "witness schema, LogState reread dynamics, and ReceiptState event-time receipts. Establishes that "
                "possible witnessing reduces to irreflexivity via the identity readout (irrefl_iff_possibly_witnessed), "
                "per-pair weak decidability or locatedness suffices for constructive cotransitivity of readout apartness "
                "while cotransitivity of the identity readout on Prop is equivalent to weak excluded middle "
                "(apart_isApart_of_ne_dec, apart_isApart_of_located, id_readout_on_prop_isApart_iff_wem), occurrence is "
                "not decodable from (W, Q) and readout-only runs record nothing (occurrence_not_decodable_from_W_Q, "
                "second_occurrence_not_decodable_from_W_Q, readout_only_run_records_nothing), current separation under "
                "reread persists iff the new readout preserves separation on logged pairs "
                "(observable_retained_under_reread_iff, guarded_run_retains_observable), and event-time receipts persist "
                "across all subsequent runs while separating from present-day observability in both directions "
                "(witnessedAt_persists, observableNow_ne_witnessedAt, witnessedAt_ne_observableNow)."
            ),
            "research_map_refs": ["N03", "N04", "N08", "N09", "N12", "RT-09"],
            "unpriced_inputs_or_admissions": [
                "S0_lean_core_host",
                "S1_off_diagonal_pair_witness",
                "S4_retention_state_bit",
                "M3_step_history_dynamics",
            ],
            "defines_admissions": [],
            "artifacts": {
                "lean_file": "lean4/OccurrenceLadder.lean",
                "lean_module": "OccurrenceLadder",
                "receipt_json": occ_rec_rel,
                "lean_theorems": occ_thms,
                "python_checks": [
                    "scripts/check_primitive_difference.py",
                    "tests/test_occurrence_ladder_mutations.py",
                ],
                "doc_refs": [
                    "docs/occurrence_ladder.md",
                    "docs/research_map.md",
                ],
            },
        }
    )
    ext_edges.extend(
        [
            {
                "from": "OWE-01",
                "to": "DER-86",
                "kind": "requires_admission",
                "note": "OccurrenceLadder requires Lean core host S0_lean_core_host.",
            },
            {
                "from": "OWE-02",
                "to": "DER-86",
                "kind": "requires_admission",
                "note": "OccurrenceLadder requires off-diagonal pair witness S1_off_diagonal_pair_witness.",
            },
            {
                "from": "OWE-03",
                "to": "DER-86",
                "kind": "requires_admission",
                "note": "OccurrenceLadder requires retention state bit S4_retention_state_bit.",
            },
            {
                "from": "OWE-04",
                "to": "DER-86",
                "kind": "requires_admission",
                "note": "OccurrenceLadder requires step history dynamics M3_step_history_dynamics.",
            },
            {
                "from": "DER-01",
                "to": "DER-86",
                "kind": "derives",
                "note": "OccurrenceLadder imports PrimitiveDifference.",
            },
            {
                "from": "DER-02",
                "to": "DER-86",
                "kind": "derives",
                "note": "OccurrenceLadder imports TorsorAndOperations (IsApart).",
            },
            {
                "from": "DER-05",
                "to": "DER-86",
                "kind": "derives",
                "note": "OccurrenceLadder extends RetentionAndRefusal log and reread semantics.",
            },
        ]
    )

    return ext_inventory, ext_nodes, ext_edges


def build_dag(dag_path: Path = DAG_PATH) -> dict[str, Any]:
    import copy
    import warnings
    if str(ROOT / "scripts") not in sys.path:
        sys.path.insert(0, str(ROOT / "scripts"))
    with warnings.catch_warnings():
        warnings.simplefilter("ignore", SyntaxWarning)
        import generate_all_missing_derivation_papers as g_ext

    data = json.loads(dag_path.read_text(encoding="utf-8"))
    with warnings.catch_warnings():
        warnings.simplefilter("ignore", SyntaxWarning)
        ext_inventory, ext_nodes, ext_edges = _build_wave2_and_po_extension()
    all_new_nodes = copy.deepcopy(NEW_NODES) + ext_nodes
    all_new_edges = NEW_EDGES + ext_edges

    # 1. Update lean_inventory idempotently from check_primitive_difference.RECEIPTS
    data["lean_inventory"] = ext_inventory

    # 2. Update admissions_catalog idempotently
    data["admissions_catalog"].update(NEW_ADMISSIONS_CATALOG)

    # 3. Update nodes idempotently and record written reasons on IMG-03 / IMG-04
    new_node_ids = {n["id"] for n in all_new_nodes}
    nodes = [
        n
        for n in data["nodes"]
        if n["id"] not in new_node_ids and not n["id"].startswith("TFQ-")
    ]
    for node in nodes:
        if node["id"] == "IMG-03":
            suffix = (
                " Remains IMAGINED: integer polarization uniqueness (DER-82) requires "
                "pricing reciprocity (OWE-14), capacity conservation (OWE-15), and a fixed "
                "real-embedded sqrt(2) scalar action (OWE-16) to cross the Z[sqrt(2)] Galois "
                "plurality boundary (DER-80)."
            )
            if "OWE-14" not in node["statement"]:
                node["statement"] = node["statement"].rstrip() + suffix
        elif node["id"] == "IMG-04":
            suffix = (
                " Remains IMAGINED: while DER-79 bounds capacity-respecting two-setting "
                "readouts by s^2 <= 8, full frame additivity across multi-outcome projectors "
                "still requires discharging frame_additivity_admission."
            )
            if "DER-79" not in node["statement"]:
                node["statement"] = node["statement"].rstrip() + suffix
    nodes.extend(all_new_nodes)

    # Bind DER-01 .. DER-86 to their derivation manuscripts in dag/derivations/
    for node in nodes:
        nid = node["id"]
        if nid.startswith("DER-"):
            num = int(nid.split("-")[1])
            stage_dir = "01_pregenesis" if (num <= 30 or num == 86) else "06_wdp"
            title_slug = g_ext.slugify(node["code"])
            der_doc = f"dag/derivations/{stage_dir}/der_{num:02d}_{title_slug}.md"
            doc_refs = node.setdefault("artifacts", {}).setdefault("doc_refs", [])
            if der_doc not in doc_refs:
                doc_refs.append(der_doc)

    data["nodes"] = nodes

    # 4. Update edges idempotently
    valid_node_ids = {n["id"] for n in nodes}
    new_edge_keys = {(e["from"], e["to"]) for e in all_new_edges}
    edges = [
        e
        for e in data["edges"]
        if (e["from"], e["to"]) not in new_edge_keys
        and e["from"] in valid_node_ids
        and e["to"] in valid_node_ids
    ]
    edges.extend(all_new_edges)
    data["edges"] = edges

    # 5. Recompute bucket counts
    for bucket in ("DERIVED", "OWED", "IMAGINED"):
        data["buckets"][bucket]["count"] = sum(
            1 for n in data["nodes"] if n["bucket"] == bucket
        )

    dag_path.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
    return data


if __name__ == "__main__":
    updated = build_dag()
    print(
        json.dumps(
            {
                "updated": True,
                "total_nodes": len(updated["nodes"]),
                "buckets": {k: v["count"] for k, v in updated["buckets"].items()},
                "lean_inventory_count": len(updated["lean_inventory"]),
                "total_edges": len(updated["edges"]),
            },
            indent=2,
        )
    )
    sys.exit(0)
