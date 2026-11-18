#!/usr/bin/env python3
"""Register the finite-to-continuum slices (F1-F8 DERIVED, G1-G4 OWED) in the derivation DAG.

Append-only and re-runnable. Ids are taken from the DAG it runs against: the next free DER and
OWE numbers after the largest present, skipping any id passed with --reserve (ids held by open
pull requests). A re-run first removes the nodes, edges, inventory rows, admissions and
critique blocks it added before (matched by node code and by the marker comment), so after a
merge of another branch it renumbers in place:

    python3 research/integration/finite_to_continuum_2026-11-11/register_ftc_nodes.py --reserve DER-173

With --in-place it keeps the ids of ids.json and rewrites only the texts of its rows where they
stand (for a DAG where later merges have appended other nodes after these).

It edits dag/derivation_dag.json and scripts/wdp_adversarial_critiques.py, and writes the id
map to research/integration/finite_to_continuum_2026-11-11/ids.json. Generators and count
literals in tests are updated separately (see REPORT.md).
"""
from __future__ import annotations

import argparse
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
DAG = ROOT / "dag" / "derivation_dag.json"
CRIT = ROOT / "scripts" / "wdp_adversarial_critiques.py"
HERE = Path(__file__).resolve().parent
DOC = "docs/ftc_finite_to_continuum.md"
OWED_DOC = "research/integration/finite_to_continuum_2026-11-11/FTC_OWED.md"
MARK_BEGIN = "# --- finite-to-continuum integration (register_ftc_nodes.py) begin ---"
MARK_END = "# --- finite-to-continuum integration (register_ftc_nodes.py) end ---"
AX = ["Quot.sound", "propext"]

MODULES = {
    "F1": ("FiniteToContinuum.FiniteCyclicDuality", "ftc_finite_cyclic_duality"),
    "F2": ("FiniteToContinuum.CharacterOrthogonality", "ftc_character_orthogonality"),
    "F3": ("FiniteToContinuum.DyadicCharacterStabilization", "ftc_dyadic_character_stabilization"),
    "F4": ("FiniteToContinuum.DyadicDualThreads", "ftc_dyadic_dual_threads"),
    "F5": ("FiniteToContinuum.CochainSymmetry", "ftc_cochain_symmetry"),
    "F6": ("FiniteToContinuum.EnclosureAlgebra", "ftc_enclosure_algebra"),
}
ANCHOR_THEOREMS = {
    "F6": ["add_encloses", "neg_encloses", "sub_encloses", "mul_encloses_nonneg", "round_down_le",
           "round_up_ge"],
    "F7": ["carrier_encloses", "refinement_encloses", "trapScaled_square", "trapezoid_square_error",
           "understated_constant_misses"],
    "F8": ["neville_two_node_exact", "neville_wrong_power"],
}
MUT = "tests/test_ftc_lean_mutations.py"
PYT = "tests/test_check_ftc_python_slices.py"
CPD = "scripts/check_primitive_difference.py"
SRC = "atlas/archive/030_finite_to_continuum"

# Node texts. {F1} .. {G4} are replaced by the assigned ids.
NODES = {
    "F1": dict(
        code="FTC-FINITE-CYCLIC-PONTRYAGIN-DUALITY",
        layer="3_FINITE_OBSTRUCTION_AND_GAUGE",
        title="Finite Cyclic Duality: Additive Characters of Z/N and of Z/N1 x Z/N2 Correspond to Index Pairings, and Characters Separate Points",
        statement=(
            "In lean4/FiniteToContinuum/FiniteCyclicDuality.lean (new statements for the finite stages 0 and 1 of "
            f"{SRC}/code/pontryagin_duality.py and of {SRC}/code/coda_2d_pontryagin.py, whose classes "
            "DiscreteLatticeFourier and Discrete2DTorusFourier loop without evaluating a character). A character of Z/N "
            "takes values in the turns j/N of the circle, written as the residue j < N; the circle is not constructed. "
            "The pairing pair N k x = k x mod N is bounded, symmetric, additive in each argument, invariant under reducing "
            "either argument mod N, and nondegenerate (pair_lt, pair_symm, pair_add_left, pair_add_right, pair_mod_left, "
            "pair_mod_right, pair_one, pair_period, nondegenerate). A character is an additive map Nat -> Z/N (structure "
            "Character); it kills the period, so it factors through Z/N (Character.period), and it equals pair N (chi 1), "
            "so the index map Z/N -> Hom(Z/N, Z/N) is an additive bijection (Character.map_zero, Character.eq_pair, "
            "character_is_index, index_injective, index_additive); characters separate points, i.e. the bidual "
            "evaluation is injective, its surjectivity is not stated (points_separated). For Z/N1 x Z/N2 the "
            "circle-valued pairing k1 x1/N1 + k2 x2/N2 mod 1, written as a residue mod N1 N2, restricts to each axis, is "
            "symmetric in index and point, nondegenerate and separates points (pair2_axis1, pair2_axis2, pair2_symm, "
            "nondegenerate2, points_separated2); every additive map on Nat x Nat that kills both periods is the pairing "
            "with an index pair, which may be reduced below the periods, every index pair gives such a character, and "
            "index pairs below the periods give distinct characters, so these characters correspond one to one to "
            "index pairs below the periods (split_axes, period_forces_multiple, character2_is_pairing, pair2_mod, "
            "character2_is_bounded_pairing, ofIndex2, index2_injective). "
            "Admissions: S0_lean_core_host; chosen carrier: residues as Nat with explicit bounds. OPEN/OWED, not carried: "
            "the circle group itself and characters valued in it (OWED {G2}); finite abelian groups other than one or two "
            "cyclic factors."
        ),
        refs=["N23", "N30"],
    ),
    "F2": dict(
        code="FTC-EXACT-CHARACTER-ORTHOGONALITY",
        layer="3_FINITE_OBSTRUCTION_AND_GAUGE",
        title="Exact Character Orthogonality over Scalars without Zero Divisors, with a Group-Ring Negative Control",
        statement=(
            "In lean4/FiniteToContinuum/CharacterOrthogonality.lean (core-only port, for Z/N, of the three lemmas of "
            f"{SRC}/lean4/CharacterOrthogonality.lean, which state them for any finite abelian group with Mathlib and "
            "Classical.propDecidable; the field there is replaced by Scalars, a structure whose fields are the "
            "commutative ring laws, and the absence of zero divisors is the separate premise NoZeroDivisors). A "
            "character of Z/N is chi : Nat -> R with chi 0 = 1, chi (x+y) = chi x chi y and chi N = 1; "
            "sumTo f N = f 0 + ... + f (N-1). Ring consequences zero_add, add_right_cancel, mul_zero, neg_unique, "
            "mul_neg_one, shift_sum, periodic_shift, mul_sum; translation invariance of the character sum (translate); a "
            "character with one value different from 1 sums to zero, the step that uses NoZeroDivisors "
            "(nontrivial_sum_zero); the trivial character sums to N copies of 1 (trivial_sum); the legacy single "
            "statement with an if, split in two: with an inverse of N ones the trivial sum normalizes to 1, and a "
            "nontrivial sum is zero after any scaling (normalized_trivial, normalized_nontrivial). Fixtures: the "
            "integers form Scalars without zero divisors (int_no_zero_divisors) and the sign character of Z/2 sums to "
            "zero, an application of nontrivial_sum_zero (sign_character_sum_zero); over the Gaussian integers the "
            "characters x -> i^(k x) of Z/4 sum to 4, 0, 0, 0, a direct computation on Gaussian-integer pairs, not an "
            "instance of Scalars (gaussian_z4_sums). Negative control: the group ring Z[C2] satisfies every Scalars law, "
            "has zero divisors, and its character x -> g^x has chi 1 different from 1 and sum 1 + g different from 0 "
            "(group_ring_cancellation_fails), so the cancellation needs the premise. Admissions: S0_lean_core_host; the "
            "ring laws and NoZeroDivisors are hypotheses of each statement, not axioms. OPEN/OWED, not carried: finite "
            "abelian groups other than Z/N; the pairwise form sum chi_k conj(chi_m) = N [k = m]; the normalized sum as "
            "an integral over the circle (OWED {G2})."
        ),
        refs=["N23", "N30", "N31"],
    ),
    "F3": dict(
        code="FTC-DYADIC-CHARACTER-SUM-STABILIZATION",
        layer="6_WDP_CANONICAL_REPLAY_AND_BRIDGE",
        title="Normalized Character Sums Equal [k = 0] at Every Level Above the Frequency, Given Primitive Roots of Unity",
        statement=(
            "In lean4/FiniteToContinuum/DyadicCharacterStabilization.lean (port, with new statements, of the finite part "
            f"of {SRC}/lean4/circle_haar.lean and of sections 1 and 2 of {SRC}/code/continuous_haar_limit.py, whose "
            "discrete_sum_at_level returns the indicator by definition and evaluates no character). Given Scalars without "
            "zero divisors and zeta with zeta^N = 1 and zeta^j different from 1 for 0 < j < N (structure PrimitiveRoot), "
            "the character of an integer frequency k is x -> zeta^(e x) with e = k mod N (pow, one_mul, pow_add, one_pow, "
            "pow_mul, pow_mod, expo_lt, expo_zero_iff); it is trivial exactly when N divides k (freq_trivial_iff, the "
            "legacy circleCharacter_trivial_iff); its sum over Z/N is zero when N does not divide k and N copies of 1 "
            "when it does (freq_sum_nonmultiple, freq_sum_multiple); for |k| < N the sum is N ones at k = 0 and zero "
            "otherwise (alias_free), and normalized by an inverse of N ones it is [k = 0], a value that does not depend "
            "on N (normalized_alias_free, the finite form of the legacy finiteCircleAverage_eq). With a primitive 2^n-th "
            "root at each level (structure DyadicRoots, one root per level, no compatibility between levels assumed) "
            "and an inverse of 2^n ones, the normalized level-n sum is [k = 0] at every level with 2^n > |k|, so it is "
            "constant from the first such level on (dyadic_normalized_stabilization); unnormalized, the sum is zero "
            "for k different from 0 and 2^n ones for k = 0 (level_bound, dyadic_stabilization, "
            "dyadic_stabilization_from_abs). Every finite Laurent polynomial with coefficients in the scalars sums at "
            "such a level to its constant coefficient times 2^n ones, and normalized to its constant coefficient "
            "(add_four, sum_add, sum_zero, poly_sum, dyadic_polynomial_stabilization, dyadic_polynomial_normalized, "
            "the legacy polynomial_haar_limit in finite form). A primitive 2^(m+2)-th root gives a primitive fourth root "
            "(fourth_root_of_dyadic); over the integers -1 is a primitive square root and no level n >= 2 has a "
            "primitive 2^n-th root (neg_one_primitive, no_integer_fourth_root, no_integer_dyadic_root, "
            "int_level_one_sums), so no scalar ring of the repository instantiates DyadicRoots. Admissions: "
            "S0_lean_core_host; the primitive roots and inverses are hypotheses. OPEN/OWED, not carried: one scalar "
            "ring with a compatible primitive 2^n-th root for every n (OWED {G3}); the identification of the "
            "normalized value with the Haar integral on the circle (OWED {G2})."
        ),
        refs=["N23", "OQ-05"],
    ),
    "F4": dict(
        code="FTC-DYADIC-DUAL-THREADS-AND-INTEGER-NONSELECTION",
        layer="6_WDP_CANONICAL_REPLAY_AND_BRIDGE",
        title="Compatible Character Threads of the Dyadic Tower Include the Inverse-of-Three Thread, Which Is the Thread of No Integer",
        statement=(
            "In lean4/FiniteToContinuum/DyadicDualThreads.lean (new statements for stage 2 of "
            f"{SRC}/code/pontryagin_duality.py, which records the passage to an unbounded period as a modelling choice, "
            "and for the first point of section 4 of atlas/finite_obstruction_calculus/witnessed_difference_programme/"
            "docs/01_substantiated/cs_q_presentation_completion.md, that no finite prefix separates integer threads from "
            "the others, written there and not mechanized; section 3 there, the topology argument, and the family "
            "sum_{2r<n} 4^r of section 4, which is -1/3, are not carried). Along the dyadic tower Z/2^n -> Z/2^(n+1), "
            "m -> 2m of DER-67, restricting the character of index k at level n+1 gives the character of index "
            "k mod 2^n at level n (restriction_is_reduction, order_eq_pow, from tower_pairing and pairing_restriction "
            "of DER-67). A compatible choice of one index per level is a Thread. Every integer, negative ones included, "
            "gives a thread (integer_thread_compat, integer_thread_bounds, intThread). The inverse-of-three thread, "
            "3 t n = 1 mod 2^n at every level, is a thread (third_spec, with the helpers fiber and two_pow_succ), and it "
            "is the thread of no integer (eq_zero_of_all_pow_dvd, third_not_integer, third_thread_not_integer); yet "
            "each finite prefix of every thread, this one included, agrees with the thread of a natural number "
            "(prefix_agrees_with_natural, third_prefix_is_natural). So the finite tower does not single out the "
            "integers among its dual threads, and reading the dual as Z, hence its dual as the circle, is a further "
            "choice. Admissions: S0_lean_core_host. OPEN/OWED, not carried: the 2-adic integers as a completed object, "
            "the topology on Z[1/2]/Z, the selection of integer threads, and the discrete topology on them, two separate admissions (OWED {G1})."
        ),
        refs=["N23", "N25", "N26", "OQ-05"],
    ),
    "F5": dict(
        code="FTC-COCHAIN-SYMMETRY-PRESERVES-COCYCLES",
        layer="3_FINITE_OBSTRUCTION_AND_GAUGE",
        title="Maps Commuting with Both Coboundaries Fix the Top Zero and Preserve Cocycles and Coboundaries",
        statement=(
            "In lean4/FiniteToContinuum/CochainSymmetry.lean (core-only port of "
            f"{SRC}/lean4/finite_presentation.lean, whose rational cochain presentation uses Mathlib Q-linear "
            "equivalences; linearity and invertibility are used by none of the three legacy statements and are "
            "dropped). A Presentation has three cochain levels, a chosen element z0 of the bottom level, a chosen zero "
            "z2 of the top level, and maps d0, d1 with d1 (d0 x) = z2 for every x; a Symmetry is a triple of maps "
            "commuting with d0 and d1. A symmetry fixes z2, from the commutation laws alone (symmetry_fixes_zero2), "
            "maps cocycles to cocycles and coboundaries to coboundaries (symmetry_preserves_cocycles, "
            "symmetry_preserves_coboundaries), and every coboundary is a cocycle (coboundary_is_cocycle). For any map D "
            "on a type with a point z and a map P fixing z and commuting with D, P maps the kernel of D into itself "
            "(difference_symmetry_preserves_kernel, as in the legacy file). Fixtures on the triangle with Int cochains: "
            "the reflection fixing one vertex is a symmetry and, by symmetry_preserves_cocycles, keeps the cocycle "
            "(1, 2, 3) a cocycle (reflection_preserves_a_cocycle); a map that does not commute with d1 sends it to a "
            "non-cocycle (noncommuting_map_breaks_cocycle). Admissions: S0_lean_core_host. As in the source, these are "
            "model statements about a supplied presentation; OPEN, not carried: which presentations and symmetries a "
            "witnessed difference supplies."
        ),
        refs=["N23", "N26"],
    ),
    "F6": dict(
        code="FTC-CERTIFIED-RATIONAL-INTERVAL-ENCLOSURES",
        layer="6_WDP_CANONICAL_REPLAY_AND_BRIDGE",
        title="Certified Rational Interval Enclosures of pi, exp, ln and sqrt, with Two Legacy Logarithm Defects Fixed",
        statement=(
            "Finite computation with exact rationals in scripts/ftc_rational_intervals.py (port of "
            f"{SRC}/code/interval_calculus.py) and scripts/check_ftc_interval_calculus.py, anchored by Lean statements "
            "over Int with cleared denominators in lean4/FiniteToContinuum/EnclosureAlgebra.lean: sums, negatives and "
            "differences of enclosures enclose, products of nonnegative enclosures enclose, and outward rounding to a "
            "grid (floor of the lower end, ceiling of the upper end) only widens (add_encloses, neg_encloses, "
            "sub_encloses, mul_encloses_nonneg, round_down_le, round_up_ge). The port fixes two defects of the source: "
            "the order-1 alternating enclosure of ln(1+u) was [0, 0] (orders below 2 are now refused), and for "
            "-1 < u < 0 the atanh branch used an upper bound as its lower end, raising on points and returning a false "
            "enclosure on intervals such as [-1/2, 1/2] (the tail is now ordered by the sign of z). The check, at the "
            "stated points and orders: the Machin enclosures of pi for 2..12 terms lie inside the Archimedes bracket "
            "223/71 < pi < 22/7, meet a reference bracket of width 10^-30 from the published digits of pi, and meet "
            "pairwise (11, 11 and 55); ln(exp x) contains x for 17 rationals in [-4, 4]; exp(ln y) and sqrt(y)^2 contain "
            "y for 15 positive rationals; exp(ln1p u) contains 1 + u and the two ln1p routes meet for 9 values in "
            "(-1, 1); the enclosure of ln1p on [-1/2, 1/2] has its lower end below ln(1/2); four broken variants are "
            "refused. The stage-5 amplitudes 3/pi and 9/pi^2 of the source are checked against the reference digits and "
            "reported as HOST_VALUE enclosures, numbers of the continuum host and not outputs of a finite cochain. "
            "Admissions: S0_lean_core_host. OPEN, not carried: soundness at other points or orders (each function's "
            "written certificate covers it, not a Lean statement); products of enclosures of mixed sign in Lean; any "
            "physical reading of 3/pi."
        ),
        refs=["N23", "N24"],
    ),
    "F7": dict(
        code="FTC-DISCRETIZATION-DEFECT-CARRIERS",
        layer="6_WDP_CANONICAL_REPLAY_AND_BRIDGE",
        title="Discretization Defect Carriers Enclose the Exact Value Whenever the Declared Constant Is a True Bound; the Trapezoid Error on x^2 Is Exactly h^2/6",
        statement=(
            "Finite computation with exact rationals in scripts/check_ftc_discretization_defect.py (port of the carrier "
            f"and mesh refinement of {SRC}/code/discretization_defect.py), anchored by Lean statements over Int in "
            "lean4/FiniteToContinuum/EnclosureAlgebra.lean: a value within B of v lies in [v - B, v + B], and a value "
            "in two enclosures lies in their intersection (carrier_encloses, refinement_encloses); the trapezoid sum on "
            "[0, 1] with N panels, defined and scaled by 2 N^3 (trapScaled), is N^2 + 2 (0^2 + ... + (N-1)^2) for x^2 "
            "(trapScaled_square), its error against 1/3 is exactly 1/(6 N^2) = (M2/12) h^2 with M2 = 2 for every N "
            "(trapezoid_square_error, by induction), and with the understated constant M2 = 1 the enclosure misses 1/3 "
            "at every N >= 1 (understated_constant_misses). The check: for x^2, x^3, x^4 with M2 = 2, 6, 12 the "
            "enclosure contains the exact integral for N = 1..64; for x^2 it is tight and for x^3 the error is h^2/4; "
            "refinement along N = 1, 2, 4, .., 64 returns exactly the finer enclosure, whose lower end is 1/3, and the "
            "defect bound shrinks by 4 per halving; the understated constant misses at all 64 levels and its refinement "
            "is refused; sixteen malformed claims raise, among them two carriers of different declared observables: each "
            "carrier names the one exact value it is about, and refinement refuses carriers whose observables differ, since "
            "carriers about 0 with enclosure [-1, 1] and about 2 with enclosure [1, 3] are each valid and meet in {1}, "
            "which contains neither value (refinement_encloses assumes the same value in both enclosures; equal names "
            "are a declaration of that premise, not a check of it). A trapezoid carrier has no name: its observable is "
            "a PolynomialIntegral, an immutable specification of the integrand by exact coefficients, which the rule "
            "evaluates, so x^2 at N = 1 and x^3 at N = 2, each valid and meeting in [1/3, 7/16] (which misses 1/4), are "
            "two observables and their refinement is refused; an anonymous integrand, M2 = 0.1, n = True, n = 4.0 and "
            "n = 0 are refused before any arithmetic. Admissions: S0_lean_core_host. OPEN/OWED, not carried: that a "
            "declared constant is a true bound for any other observable (OWED {G4}); the harmonic solver of the source, "
            "whose remainder formula has no derivation there; any continuum limit."
        ),
        refs=["N23", "N24"],
    ),
    "F8": dict(
        code="FTC-NEVILLE-EXTRAPOLATION-EXACTNESS",
        layer="6_WDP_CANONICAL_REPLAY_AND_BRIDGE",
        title="Neville Extrapolation in L^-p Is Exact on Polynomial Data and Encloses the Corner Extrapolants of Interval Data; Its Output Is an Uncertified Proxy",
        statement=(
            f"Finite computation with exact rationals in scripts/check_ftc_neville_extrapolation.py (port of {SRC}/code/"
            "wilsonian_extrapolator.py), anchored by Lean statements over Int in "
            "lean4/FiniteToContinuum/EnclosureAlgebra.lean: for data A_i g_i = f A_i + c the two-node tableau numerator "
            "A2 g2 - A1 g1 equals f (A2 - A1) (neville_two_node_exact); data f + c / L^3 with c different from 0, "
            "extrapolated as if the power were 1, do not return f for any two lengths 0 < L1 < L2 "
            "(neville_wrong_power). The check: Neville's tableau at x = 0 returns f exactly on 40 polynomials of degree "
            "< n in x = L^-p (n = 2..5 nodes, p = 1, 2, lengths from {4, 6, 8, 12, 16}); on the 8 interval cases checked "
            "the apex contains the extrapolant of all 120 corner choices; wrong-power data and too few nodes for the "
            "degree do not return f; one node, a repeated length and a non-positive length raise, and the input "
            "contract is exact: p must be an int >= 1 (0, -1, 1/2, a float or a bool are refused, since 6 ** 0.5 is a "
            "float), lengths and values must be exact, and there must be one value per length. Every output is "
            "labelled UNCERTIFIED_EXTRACTION_PROXY: the value at x = 0 of the interpolating polynomial, not a certified "
            "limit. The label travels with the value: neville_at_zero returns an immutable Extraction holding the "
            "value, the status, the assumptions (polynomial expansion in L^-p, no remainder bound) and the provenance "
            "(method, script, p, lengths, values), never a bare number; all 48 extractions of the check carry it, an "
            "Extraction with another status or with no assumptions is refused, and 15 malformed claims raise in all. "
            "Admissions: S0_lean_core_host. OPEN/OWED, not carried: that an observable has a polynomial "
            "finite-size expansion, or the size of its remainder (OWED {G4}); extensive data and the finite-size "
            "residuals of the source; the Meron numbers of the source bridge, whose model module is not in the source "
            "folder."
        ),
        refs=["N23", "N24"],
    ),
    "G1": dict(
        code="FTC-INTEGER-SELECTION-ON-DYADIC-DUAL",
        admission=["dyadic_integer_thread_selection_admission", "integer_thread_discrete_topology_admission"],
        title="Integer Threads on the Dyadic Dual: Selecting the Subgroup Z of Z_2 and Giving It the Discrete Topology Are Two Admissions; the Topological Route (Circle Topology, Completion U(1)) Is a Third Construction",
        statement=(
            "OWED: Three constructions must be kept apart. (a) Discrete route. For the discrete Pruefer group "
            "A = Z[1/2]/Z, the direct limit of the dyadic tower, the dual is the compact group of compatible character "
            "threads, the 2-adic integers Z_2, and the dual of Z_2 is A again, not U(1). The integer threads form a "
            "proper subgroup Z of Z_2; {F4} carries that the inverse-of-three thread is a thread of no integer while "
            "every finite prefix of it agrees with a natural number, so the finite tower alone does not pick out Z. "
            "Reaching U(1) from here takes two separate admissions. (a1) Selection "
            "(dyadic_integer_thread_selection_admission): choose the subgroup Z of Z_2. Selected, Z carries the 2-adic "
            "topology it inherits, in which the subgroups 2^n Z are the neighbourhoods of 0 and Z is dense in Z_2. A "
            "character chi of Z is continuous there exactly when chi(2^n) = chi(1)^(2^n) tends to 1, that is, when "
            "chi(1) is a root of unity of order a power of 2 (write chi(1) = exp(2 pi i t): for t = m / 2^k, chi is "
            "trivial on 2^k Z; for t not a dyadic rational the binary digits of t change infinitely often, and at "
            "each change, digits n + 1 and n + 2 differing, the fractional part of 2^n t lies in [1/4, 3/4], so "
            "chi(2^n) stays away from 1); so the continuous dual of the selected Z is A again, and selection alone changes "
            "no dual. (a2) Retopologization (integer_thread_discrete_topology_admission): give the selected Z the "
            "discrete topology. Every character is then continuous, and the dual is U(1). This step, not the "
            "selection, produces the circle, and it does not follow from (a1). (b) Topological route. Give A the "
            "topology it inherits as the dyadic roots of unity inside the circle. A continuous character of A is "
            "uniformly continuous on a dense subgroup and extends to the completion U(1), so the continuous characters "
            "are indexed by Z. But A with this topology is not locally compact, so the reflexivity of locally compact "
            "Pontryagin duality does not apply to A: the dual of the discrete Z is the completion U(1), not A. Owed for "
            "(b): the topology, the characterization of the continuous characters as Z, and the completion of A to "
            "U(1) with its relation to the dual of Z. Reading the dual as Z and its dual as U(1) is therefore a priced "
            "input on either route, and on the discrete route it costs both (a1) and (a2). Written argument: "
            "atlas/finite_obstruction_calculus/witnessed_difference_programme/docs/01_substantiated/"
            "cs_q_presentation_completion.md sections 3-4 and lane_e_character_duality_completion.md. Discharge: for "
            "(a1), a Lean statement naming the integer selection as a hypothesis, with the inverse-of-three thread as "
            "the countermodel; for (a2), a statement that the characters of Z continuous for the 2-adic topology are "
            "those trivial on some 2^n Z (finite at each n), with the discrete topology as a separately named "
            "hypothesis under which the dual is U(1); for (b), the topology, the continuous dual and the completion as "
            "named hypotheses or constructions. Admissions: dyadic_integer_thread_selection_admission and "
            "integer_thread_discrete_topology_admission."
        ),
        refs=["N23", "N26", "OQ-05"],
    ),
    "G2": dict(
        code="FTC-CIRCLE-DUAL-AND-HAAR-INTEGRAL",
        admission="circle_haar_integral_admission",
        title="Circle Dual U(1) and the Haar Integral of Characters, Integral of e_k Equal to [k = 0]",
        statement=(
            "OWED: The circle group U(1), its characters e_k, the normalized Haar measure, and the integral of e_k equal "
            "to 1 for k = 0 and 0 otherwise, as the value that the normalized dyadic sums of {F3} and the normalized "
            "finite sums of {F2} take. Carried today only in the Mathlib-dependent legacy file "
            f"{SRC}/lean4/circle_haar.lean (finiteCircleAverage_eq_haar, dyadic_character_haar_limit), which this "
            "repository's core-only Lean cannot import. Discharge: a statement over a declared analysis host with the "
            "circle and its measure supplied, plus the identification with the finite sums of {F3}. Admission: "
            "circle_haar_integral_admission."
        ),
        refs=["N23", "N30"],
    ),
    "G3": dict(
        code="FTC-PRIMITIVE-DYADIC-ROOT-TOWER",
        admission="primitive_dyadic_root_tower_admission",
        title="A Scalar Ring with a Primitive 2^n-th Root of Unity for Every n",
        statement=(
            "OWED: {F3} takes a primitive 2^n-th root at each level as a hypothesis, and over the integers no level "
            "n >= 2 has one (no_integer_dyadic_root). Owed: one exact scalar ring without zero divisors "
            "carrying a compatible family zeta_n with "
            "zeta_(n+1)^2 = zeta_n, primitive at every level. A constructive route: the cyclotomic quotients "
            "Z[x]/(x^(2^(n-1)) + 1) with x as zeta_n, and their direct limit, with the absence of zero divisors shown "
            "for each quotient. Discharge: a core-only Lean construction meeting the PrimitiveRoot structure of {F3} at "
            "every n. Admission: primitive_dyadic_root_tower_admission."
        ),
        refs=["N23", "OQ-05"],
    ),
    "G4": dict(
        code="FTC-DECLARED-REGULARITY-CONSTANTS",
        admission="declared_regularity_constant_admission",
        title="Declared Regularity Constants: a Bound on the Defect or Remainder of an Observable",
        statement=(
            "OWED: The defect carriers of {F7} enclose the exact value only when the declared constant C bounds the "
            "defect (for the trapezoid rule, M2 bounds |f''|), and the Neville output of {F8} is a limit only when the "
            "data have a polynomial finite-size expansion with a bounded remainder. Neither is derived for any "
            "observable of the programme; the source modules supply them as constructor arguments. Discharge: for a "
            "named observable, a statement of its regularity bound, or a finite certificate of the constant, with the "
            "understated-constant countermodel of {F7} showing it is needed. Admission: "
            "declared_regularity_constant_admission."
        ),
        refs=["N23", "N24"],
    ),
}

DERIVES = [  # (from, to, kind, note)
    ("OWE-01", "F1", "requires_admission", "Lean 4.33 core is the host logic (S0_lean_core_host)."),
    ("OWE-01", "F2", "requires_admission", "Lean 4.33 core is the host logic (S0_lean_core_host)."),
    ("OWE-01", "F3", "requires_admission", "Lean 4.33 core is the host logic (S0_lean_core_host)."),
    ("OWE-01", "F4", "requires_admission", "Lean 4.33 core is the host logic (S0_lean_core_host)."),
    ("OWE-01", "F5", "requires_admission", "Lean 4.33 core is the host logic (S0_lean_core_host)."),
    ("OWE-01", "F6", "requires_admission", "Lean 4.33 core is the host logic (S0_lean_core_host)."),
    ("OWE-01", "F7", "requires_admission", "Lean 4.33 core is the host logic (S0_lean_core_host)."),
    ("OWE-01", "F8", "requires_admission", "Lean 4.33 core is the host logic (S0_lean_core_host)."),
    ("F2", "F3", "derives", "imports CharacterOrthogonality and uses Scalars, NoZeroDivisors, sumTo and nontrivial_sum_zero"),
    ("DER-67", "F4", "derives", "imports DyadicPresentation and uses order, tower_pairing and pairing_restriction"),
    ("F6", "F7", "derives", "the defect check imports the interval library scripts/ftc_rational_intervals.py"),
    ("F6", "F8", "derives", "the extrapolation check imports the interval library scripts/ftc_rational_intervals.py"),
    ("F1", "IMG-03", "extends_to", "finite character duality is the finite side of the Parseval phase bridge"),
    ("F2", "IMG-03", "extends_to", "exact orthogonality of finite characters is the finite side of the Parseval phase bridge"),
    ("F4", "G1", "motivates_bridge", "the inverse-of-three thread is a dual thread of no integer, so integer selection is a priced input"),
    ("F2", "G2", "motivates_bridge", "the normalized finite sums are the finite side of the Haar integral of characters"),
    ("F3", "G2", "motivates_bridge", "the normalized dyadic sums take the value [k = 0] owed as the Haar integral"),
    ("F3", "G3", "motivates_bridge", "the primitive root at each level is a hypothesis of every statement"),
    ("F7", "G4", "motivates_bridge", "the enclosure holds only when the declared constant is a true bound"),
    ("F8", "G4", "motivates_bridge", "the extrapolant is a limit only under a polynomial expansion with bounded remainder"),
    ("G1", "OWE-10", "motivates_bridge", "integer selection on the dyadic dual is one face of the continuum completion admission"),
    ("G3", "G2", "motivates_bridge", "a primitive root tower is the algebraic side of the circle characters"),
    ("G1", "G2", "motivates_bridge", "the integers selected by G1 and given the discrete topology (G1 a2) have the circle as their dual"),
]


def admissions_of(spec):
    a = spec["admission"]
    return list(a) if isinstance(a, (list, tuple)) else [a]


def strip_previous(dag, crit_text):
    codes = {v["code"] for v in NODES.values()}
    old = {n["id"] for n in dag["nodes"] if n["code"] in codes}
    dag["nodes"] = [n for n in dag["nodes"] if n["id"] not in old]
    dag["edges"] = [e for e in dag["edges"] if e["from"] not in old and e["to"] not in old]
    mods = {m for m, _ in MODULES.values()}
    dag["lean_inventory"] = [r for r in dag["lean_inventory"] if r["module"] not in mods]
    adms = {a for v in NODES.values() if "admission" in v for a in admissions_of(v)}
    dag["admissions_catalog"] = {k: v for k, v in dag["admissions_catalog"].items() if k not in adms}
    if MARK_BEGIN in crit_text:
        a = crit_text.index(MARK_BEGIN)
        b = crit_text.index(MARK_END) + len(MARK_END)
        crit_text = crit_text[:a].rstrip("\n") + "\n" + crit_text[b:].lstrip("\n")
    return crit_text


def next_ids(dag, prefix, count, reserved):
    nums = [int(n["id"][len(prefix):]) for n in dag["nodes"] if n["id"].startswith(prefix)]
    nums += [int(r[len(prefix):]) for r in reserved if r.startswith(prefix)]
    start = max(nums) + 1
    return [f"{prefix}{start + i}" for i in range(count)]


def receipt(key):
    mod, stem = MODULES[key]
    rel = f"docs/{stem}_verification.json"
    rec = json.loads((ROOT / rel).read_text(encoding="utf-8"))
    return mod, f"lean4/{mod.replace('.', '/')}.lean", rel, rec


# The audit's PERFECTED says that each facet passes, not that the facets correspond. F1-F5: the
# node's claim is the Lean statement itself. F6-F8: the Lean anchor holds the exact algebra the
# Python check relies on; the Python implementation (in particular the transcendental
# enclosures) is not shown correct in Lean, and its checks are sampled.
EVIDENCE_CLASS = {f"F{i}": "FORMALLY_CORRESPONDENT" for i in range(1, 6)} | {
    f"F{i}": "LEAN_ANCHORED_COMPUTATIONAL_CHECK" for i in range(6, 9)}


def build(dag, reserved, ids=None):
    if ids is None:
        der = next_ids(dag, "DER-", 8, reserved)
        owe = next_ids(dag, "OWE-", 4, reserved)
        ids = {f"F{i + 1}": der[i] for i in range(8)} | {f"G{i + 1}": owe[i] for i in range(4)}
    sub = lambda s: re.sub(r"\{([FG]\d)\}", lambda m: ids[m.group(1)], s)  # noqa: E731

    for key in MODULES:
        mod, src, rel, rec = receipt(key)
        dag["lean_inventory"].append({"module": mod, "source": src, "receipt": rel,
                                      "theorems_checked": rec["theorems_checked"], "allowed_axioms": AX})
    for key, spec in NODES.items():
        nid = ids[key]
        if key.startswith("F"):
            if key in ("F6", "F7", "F8"):
                mod, src, rel, _ = receipt("F6")
                thms = ANCHOR_THEOREMS[key]
                check = {"F6": "scripts/check_ftc_interval_calculus.py",
                         "F7": "scripts/check_ftc_discretization_defect.py",
                         "F8": "scripts/check_ftc_neville_extrapolation.py"}[key]
                py = [CPD, check, PYT, MUT]
            else:
                mod, src, rel, rec = receipt(key)
                thms = list(rec["dependencies"])
                py = [CPD, MUT]
            node = {
                "id": nid, "code": spec["code"], "bucket": "DERIVED",
                "status_detail": "LEAN4_AND_PYTHON_VERIFIED", "layer": spec["layer"],
                "title": spec["title"], "statement": sub(spec["statement"]),
                "research_map_refs": spec["refs"],
                "evidence_class": EVIDENCE_CLASS[key],
                "unpriced_inputs_or_admissions": ["S0_lean_core_host"],
                "defines_admissions": [],
                "artifacts": {"lean_file": src, "lean_module": mod, "receipt_json": rel,
                              "lean_theorems": thms, "python_checks": py,
                              "doc_refs": ["docs/research_map.md", DOC]},
            }
        else:
            node = {
                "id": nid, "code": spec["code"], "bucket": "OWED",
                "status_detail": "OPEN_PROOF_OBLIGATION", "layer": "6_OWED_BRIDGES",
                "title": spec["title"], "statement": sub(spec["statement"]),
                "research_map_refs": spec["refs"],
                "unpriced_inputs_or_admissions": admissions_of(spec),
                "defines_admissions": admissions_of(spec),
                "artifacts": {"lean_file": None, "lean_module": None, "receipt_json": None,
                              "lean_theorems": [], "python_checks": [], "doc_refs": [OWED_DOC]},
            }
            for adm in admissions_of(spec):
                dag["admissions_catalog"][adm] = nid
        dag["nodes"].append(node)
    for a, b, kind, note in DERIVES:
        dag["edges"].append({"from": ids.get(a, a), "to": ids.get(b, b), "kind": kind,
                             "note": re.sub(r"\b([FG]\d)\b", lambda m: ids[m.group(1)], note)})
    counts = {k: 0 for k in dag["buckets"]}
    for n in dag["nodes"]:
        counts[n["bucket"]] += 1
    for k, v in counts.items():
        dag["buckets"][k]["count"] = v
    return ids


def critiques(dag, ids):
    node = {n["id"]: n for n in dag["nodes"]}
    inc = lambda i: sum(1 for e in dag["edges"] if e["to"] == i)  # noqa: E731
    out = lambda i: sum(1 for e in dag["edges"] if e["from"] == i)  # noqa: E731
    adv1, adv2 = {}, {}
    for key, nid in ids.items():
        n = node[nid]
        a = n["artifacts"]
        if key.startswith("F"):
            k = len(a["lean_theorems"])
            adv1[nid] = {
                "soundness": f"Verified across {k} Lean theorems in {a['lean_module']} under propext and Quot.sound, no Classical.choice; the statement mutants in {MUT} fail to compile. Ported from {SRC} in one session by one author and reviewed by one independent reader.",
                "prose_vs_code": "Node statement follows the module docstring and the check script docstring; the theorem names listed are those of the receipt.",
                "boundaries_assumptions": "Admission: S0_lean_core_host. Not carried: the items named OPEN/OWED in the statement, each with its own OWED node where one is owed.",
                "missing_unit": "Unit: (1) boundary instances at the smallest period or level; (2) a Python cross-check of each Lean fixture.",
                "missing_integration": f"Integration: Seam test running {a['lean_module']} with the upstream module it imports or extends on one shared instance.",
                "missing_e2e": f"End-to-End: Receipt regeneration plus DAG validation run covering {a['receipt_json']}.",
                "missing_mutation": f"Mutation: Extend the statement mutants in {MUT} with hypothesis-removal mutants for every theorem of the node.",
            }
            cov = {"lean_theorems_count": k, "python_checks": a["python_checks"],
                   "standalone_python_mechanization": key in ("F6", "F7", "F8"),
                   "meta_validation_only": key not in ("F6", "F7", "F8"),
                   "incoming_edge_count": inc(nid), "outgoing_edge_count": out(nid)}
            tests = (
                ["Unit tests at the smallest period, level or mesh.", "Boundary unit tests at zero frequency and at the period.", "Property unit tests on random inputs within the stated bound."],
                [f"Upstream integration tests from the nodes with edges into {nid}.", f"Receipt integration tests on {a['receipt_json']}.", "Admission integration tests for S0_lean_core_host."],
                ["End-to-end receipt regeneration and verification.", "Cross-check of the Lean fixtures against the source module outputs.", f"Full mutation suite execution via {MUT}."],
                ["Hypothesis removal tests on every theorem.", f"Lean theorem removal tests on {a['lean_module']}.", "Enumeration mutation tests of the check scripts."],
            )
        else:
            adm = " and ".join(n["defines_admissions"])
            many = len(n["defines_admissions"]) > 1
            adm_phrase = (f"the admissions {adm} stay named hypotheses" if many
                          else f"the admission {adm} stays a named hypothesis")
            srcs = sorted(e["from"] for e in dag["edges"] if e["to"] == nid)
            adv1[nid] = {
                "soundness": f"Open bridge obligation (0 Lean theorems, no Python check). The node states what is owed and claims no result. Vulnerability: {adm_phrase} until the discharge condition is met.",
                "prose_vs_code": f"Prose names the source, the carried neighbours, the admission and the discharge. Code tracks the node as OWED with motivates_bridge edges from {', '.join(srcs)}.",
                "boundaries_assumptions": f"Admission{'s' if many else ''}: {adm}. Discharge: as stated in the node.",
                "missing_unit": "Unit: (1) a Lean statement of the owed item at its smallest instance; (2) a Python check of that instance where the item is finite.",
                "missing_integration": f"Integration: Seam test from {srcs[0]} to {nid} confirming that the carried statements named in the node exist in their receipts.",
                "missing_e2e": "End-to-End: DAG validation plus tripartite audit run confirming the node stays NON_PERFECTED while open.",
                "missing_mutation": f"Mutation: Reclassify {nid} as DERIVED without Lean theorems; verify DAG validation fails closed.",
            }
            cov = {"lean_theorems_count": 0, "python_checks": [], "standalone_python_mechanization": False,
                   "meta_validation_only": False, "incoming_edge_count": inc(nid), "outgoing_edge_count": out(nid)}
            tests = (
                ["Unit tests of the owed statement at its smallest instance.", "Boundary unit tests on the carried neighbours the statement cites.", "Counterexample unit tests searching small instances for a countermodel."],
                [f"Integration tests that {nid} is registered in admissions_catalog under {adm}.", f"Upstream integration tests from {', '.join(srcs)}.", "Tripartite audit integration tests that the node is classified NON_PERFECTED."],
                ["End-to-end ledger audit tracing the item from its source file to the node.", "DAG validation end-to-end tests with the node present.", "Ledger consistency end-to-end tests between the node and FTC_OWED.md."],
                [f"Admission catalog mutation tests deleting {adm}.", "Edge kind mutation tests changing an incoming motivates_bridge edge to derives.", f"Status mutation tests marking {nid} DERIVED without Lean formalization."],
            )
        adv2[nid] = {"id": nid, "code": n["code"], "layer": n["layer"], "bucket": n["bucket"],
                     "status_detail": n["status_detail"], "title": n["title"], "current_coverage": cov,
                     "missing_unit_tests": tests[0], "missing_integration_tests": tests[1],
                     "missing_end_to_end_tests": tests[2], "missing_mutation_tests": tests[3]}
    body = (f"\n\n{MARK_BEGIN}\n_FTC_ADV1 = " + json.dumps(adv1, indent=4, ensure_ascii=False)
            + "\n_FTC_ADV2 = " + json.dumps(adv2, indent=4, ensure_ascii=False).replace(": true", ": True").replace(": false", ": False")
            + "\nADV1_WDP_CRITIQUES.update(_FTC_ADV1)\nADV2_WDP_NODES.update(_FTC_ADV2)\n" + MARK_END + "\n")
    return body


def update_in_place(dag, crit):
    """Rewrite the registered rows with the current texts, keeping ids, order and positions.

    For a DAG where other branches have since appended their own nodes after these: a strip and
    re-append would renumber (the next free OWE id has moved) and reorder. The ids come from
    ids.json; the node, edge and inventory rows are replaced where they stand, and the critique
    block is rewritten between its markers.
    """
    ids = json.loads((HERE / "ids.json").read_text(encoding="utf-8"))
    mine = set(ids.values())
    scratch = json.loads(json.dumps(dag))
    strip_previous(scratch, "")
    before = len(scratch["edges"])
    build(scratch, [], ids)
    new_nodes = {n["id"]: n for n in scratch["nodes"] if n["id"] in mine}
    new_edges = scratch["edges"][before:]
    new_inv = {r["module"]: r for r in scratch["lean_inventory"] if r["module"] in {m for m, _ in MODULES.values()}}
    dag["nodes"] = [new_nodes[n["id"]] if n["id"] in mine else n for n in dag["nodes"]]
    old_edge_pos = [i for i, e in enumerate(dag["edges"]) if e["from"] in mine or e["to"] in mine]
    if [(dag["edges"][i]["from"], dag["edges"][i]["to"], dag["edges"][i]["kind"]) for i in old_edge_pos] != \
            [(e["from"], e["to"], e["kind"]) for e in new_edges]:
        raise SystemExit("edge set changed: in-place update covers texts only; strip and re-run instead")
    for i, e in zip(old_edge_pos, new_edges):
        dag["edges"][i] = e
    dag["lean_inventory"] = [new_inv.get(r["module"], r) for r in dag["lean_inventory"]]
    adms = {a for v in NODES.values() if "admission" in v for a in admissions_of(v)}
    mine_catalog = {k: v for k, v in scratch["admissions_catalog"].items() if k in adms}
    catalog = {}
    for k, v in dag["admissions_catalog"].items():
        if k in adms:
            catalog.update(mine_catalog)  # all of these rows, at the position of the first old one
            continue
        catalog[k] = v
    catalog.update(mine_catalog)
    dag["admissions_catalog"] = catalog
    counts = {k: 0 for k in dag["buckets"]}
    for n in dag["nodes"]:
        counts[n["bucket"]] += 1
    for k, v in counts.items():
        dag["buckets"][k]["count"] = v
    a = crit.index(MARK_BEGIN)
    b = crit.index(MARK_END) + len(MARK_END)
    block = critiques(dag, ids).strip("\n")
    return ids, crit[:a] + block + crit[b:]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--reserve", nargs="*", default=[], help="ids held by open pull requests")
    ap.add_argument("--in-place", action="store_true",
                    help="keep the ids of ids.json and the rows' positions; rewrite texts only")
    args = ap.parse_args()
    raw = DAG.read_bytes()
    eol = "\r\n" if b"\r\n" in raw[:200] else "\n"
    dag = json.loads(raw.decode("utf-8"))
    crit = CRIT.read_text(encoding="utf-8")
    if args.in_place:
        ids, crit = update_in_place(dag, crit)
    else:
        crit = strip_previous(dag, crit)
        ids = build(dag, args.reserve)
        crit = crit.rstrip("\n") + critiques(dag, ids)
    DAG.write_bytes((json.dumps(dag, indent=2, ensure_ascii=False) + "\n").replace("\n", eol).encode("utf-8"))
    CRIT.write_text(crit, encoding="utf-8")
    (HERE / "ids.json").write_text(json.dumps(ids, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(ids))


if __name__ == "__main__":
    main()
