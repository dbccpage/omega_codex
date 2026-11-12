"""Statement mutations of Po000ProjectionCountermodels that must fail to compile.

Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
that the statement becomes false. A mutation that still compiles means the theorem did
not carry the content it claims. Gated like the other real-Lean mutation tests.
The module imports ObserverVisibility; each copy is compiled with `lake env lean`, so
the module itself need not be a build root. To keep the test fast, each mutant is
compiled on a copy cut after the top-level section (`/-! ## ...`) that holds the
mutated declaration.

Every mutation names the declaration where the first compile error must land, and how
its falsity is shown:
* "decide": the error is a `decide` failure in that declaration, so the kernel evaluated the
  mutated finite statement to false. These finite fixtures are independent, so all decide
  mutations are applied to one copy, compiled once; every error of that copy must be a
  `decide` failure, and each mutated declaration must carry one.
* "refute": REFUTATIONS holds `example (H : <mutated statement, quantified>) : False`
  with a counterexample; all refutations are appended to the unmutated module and must
  compile with no `sorry`. This shows the mutated statement is false, independently of
  why the mutated proof script stops.
"""
from concurrent.futures import ThreadPoolExecutor
import os
import re
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/Po000ProjectionCountermodels.lean"
END = "end WitnessedDifference.Po000ProjectionCountermodels"
SECTION = re.compile(r"^/-! ## ", re.M)

MUTATIONS = {
    # label: (old, new, declaration of the first error, kind)
    "M1_mono_drops_nonnegative_time": (
        "theorem polyC_mono {V V' G G' T s : Int} (hG : 0 ≤ G) (hGG : G ≤ G') (hV : V' ≤ V)\n"
        "    (hT : 0 ≤ T) : polyC V' G' T s ≤ polyC V G T s := by",
        "theorem polyC_mono {V V' G G' T s : Int} (hG : 0 ≤ G) (hGG : G ≤ G') (hV : V' ≤ V) :\n"
        "    polyC V' G' T s ≤ polyC V G T s := by",
        "polyC_mono", "refute"),
    "M2_half_slope_window_doubled": (
        "theorem half_slope {V G T s : Int} (hT : 0 ≤ T) (hw : 48 * (G * G) * T ≤ V * (s * s)) :",
        "theorem half_slope {V G T s : Int} (hT : 0 ≤ T) (hw : 24 * (G * G) * T ≤ V * (s * s)) :",
        "half_slope", "refute"),
    "M3_edge_floor_drops_nonnegative_polynomial": (
        "    (hT : 0 ≤ T) (hP : 0 ≤ polyC Vs Gs T s) (hed : 0 ≤ ed) (es : List (Int × Int))\n"
        "    (hD : ∀ e ∈ es, polyC e.2 G T s ≤ e.1) (hV : ∀ e ∈ es, Vs ≤ e.2)\n"
        "    (hdens : en * E ≤ ed * es.length) :\n"
        "    en * E * polyC Vs Gs T s ≤ ed * sumD es := by",
        "    (hT : 0 ≤ T) (hed : 0 ≤ ed) (es : List (Int × Int))\n"
        "    (hD : ∀ e ∈ es, polyC e.2 G T s ≤ e.1) (hV : ∀ e ∈ es, Vs ≤ e.2)\n"
        "    (hdens : en * E ≤ ed * es.length) :\n"
        "    en * E * polyC Vs Gs T s ≤ ed * sumD es := by",
        "family_edge_floor", "refute"),
    "M4_receipt_polynomial_wrong": (
        "    polyC 192 128 1 64 * 128 = 3 * 64 ^ 4 ∧",
        "    polyC 192 128 1 64 * 64 = 3 * 64 ^ 4 ∧",
        "receipt_floors", "decide"),
    "M5_window_edge_positive": (
        "    polyC 96 64 1 32 = 0 ∧ polyC 48 32 1 16 < 0 := by decide",
        "    polyC 96 64 1 32 = 0 ∧ 0 < polyC 48 32 1 16 := by decide",
        "receipt_window_edge_zero", "decide"),
    "M6_hamiltonian_coefficient_23": (
        "theorem counting_hamiltonian : countC 2 2 = (2, 8, 24, 48, 24) := by decide",
        "theorem counting_hamiltonian : countC 2 2 = (2, 8, 24, 48, 23) := by decide",
        "counting_hamiltonian", "decide"),
    "M7_transfer_drops_premise": (
        "theorem transfer_lower_bound (Lnum Lden : Nat) (qs : List Quad)\n"
        "    (hL : Lden * projDist qs ≤ Lnum * srcDist qs) :",
        "theorem transfer_lower_bound (Lnum Lden : Nat) (qs : List Quad) :",
        "transfer_lower_bound", "refute"),
    "M8_transfer_drops_one_in_budget": (
        "    Lden * defSigma qs ≤ Lden * defRho qs + (Lden + Lnum) * srcDist qs := by",
        "    Lden * defSigma qs ≤ Lden * defRho qs + Lnum * srcDist qs := by",
        "transfer_lower_bound", "refute"),
    "M9_semigroup_additive_in_q": (
        "theorem t_semigroup (a q1 q2 : Int) : m2mul (tMat a q1) (tMat a q2) = tMat a (q1 * q2) := by",
        "theorem t_semigroup (a q1 q2 : Int) : m2mul (tMat a q1) (tMat a q2) = tMat a (q1 + q2) := by",
        "t_semigroup", "refute"),
    "M10_orbit_drops_q_ne_one": (
        "theorem orbit_leaves_slice (a q x : Int) (ha : a ≠ 0) (hx : x ≠ 0) (hq : q ≠ 1) :",
        "theorem orbit_leaves_slice (a q x : Int) (ha : a ≠ 0) (hx : x ≠ 0) :",
        "orbit_leaves_slice", "refute"),
    "M11_second_difference_halved": (
        "    chartB (x + h) + chartB (x - h) - 2 * chartB x = 2 * (h * h) := by",
        "    chartB (x + h) + chartB (x - h) - 2 * chartB x = h * h := by",
        "chart_second_difference", "refute"),
    "M12_defect_formula_cubic": (
        "(sQuarter (sQuarter (x, y, x * x))).1 = -x - x * x * (x * x) := by",
        "(sQuarter (sQuarter (x, y, x * x))).1 = -x - x * x * x := by",
        "quarter_turn_defect_formula", "refute"),
    "M13_quarter_turns_compose": (
        "    sHalf (1, 0, 1) = (-1, 0, 1) ∧ sQuarter (sQuarter (1, 0, 1)) = (1, 0, 1) ∧",
        "    sHalf (1, 0, 1) = (-1, 0, 1) ∧ sQuarter (sQuarter (1, 0, 1)) = (-1, 0, 1) ∧",
        "semigroup_defect_instance", "decide"),
    "M14_sound_iff_zero_defect": (
        "    Sound NG W es D ↔\n"
        "      ∀ x, (∀ e ∈ es, inJointKer (W e) (D x e)) → ∀ e ∈ es, D x e = NG.zero := by",
        "    Sound NG W es D ↔\n"
        "      ∀ x, ∀ e ∈ es, D x e = NG.zero := by",
        "sound_iff_meet_trivial", "refute"),
    "M15_coupled_unsound": (
        "theorem coupled_sound : Sound vGauge coupledW coupledEdges coupledD := by",
        "theorem coupled_sound : ¬ Sound vGauge coupledW coupledEdges coupledD := by",
        "coupled_sound", "refute"),
    "M16_quotient_mass_three": (
        "    2 * q ≤ ((q - (d0app a).1).natAbs : Int) + ((-q - (d0app a).2).natAbs : Int) := by",
        "    3 * q ≤ ((q - (d0app a).1).natAbs : Int) + ((-q - (d0app a).2).natAbs : Int) := by",
        "quotient_mass_ge_two", "refute"),
    "M17_separation_drops_shape": (
        "    (hshape : ShapeMatch B R)\n    (hR : pairC l R d = 0)",
        "    (hR : pairC l R d = 0)",
        "path_separation_floor", "refute"),
    "M18_separation_drops_direct_collapse": (
        "    (hR : pairC l R d = 0) (hsep : eta ≤ (pairC l B d).natAbs) :",
        "    (hsep : eta ≤ (pairC l B d).natAbs) :",
        "path_separation_floor", "refute"),
    "M19_separation_entrywise_max": (
        "      eta ≤ maxAbs l * (maxAbs d * entryL1 (colSub B R)) := by",
        "      eta ≤ maxAbs l * (maxAbs d * entryMax (colSub B R)) := by",
        "path_separation_floor", "refute"),
    "M20_projection_not_idempotent": (
        "  | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 1 | 2, 2 => 2 | _, _ => 0",
        "  | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 1 | 2, 2 => 1 | _, _ => 0",
        "zero_curvature_question_loss", "decide"),
    "M21_member_floor_drops_rate_premise": (
        "    ∀ es : List (Int × Int), (∀ e ∈ es, polyC e.2 G T s ≤ e.1) → (∀ e ∈ es, Vs ≤ e.2) →\n"
        "      (es.length : Int) * polyC Vs Gs T s ≤ sumD es",
        "    ∀ es : List (Int × Int), (∀ e ∈ es, polyC e.2 G T s ≤ e.1) →\n"
        "      (es.length : Int) * polyC Vs Gs T s ≤ sumD es",
        "member_floor", "refute"),
    "M22_site_floor_drops_site_density": (
        "    (hdens : en * E ≤ ed * es.length) (hsite : an * Vn ≤ ad * E) :",
        "    (hdens : en * E ≤ ed * es.length) :",
        "family_site_floor", "refute"),
    "M23_lindblad_coefficient_5": (
        "theorem counting_lindblad : countC 1 2 = (1, 2, 6, 12, 6) := by decide",
        "theorem counting_lindblad : countC 1 2 = (1, 2, 6, 12, 5) := by decide",
        "counting_lindblad", "decide"),
    "M24_lindblad_recovers_twelve": (
        "6 * ((2 * g) * (2 * g)) = 24 * (g * g) := by",
        "6 * ((2 * g) * (2 * g)) = 12 * (g * g) := by",
        "lindblad_recovers_hamiltonian", "refute"),
    "M25_transfer_budget_five_hides_failure": (
        "    ¬ (1 * defSigma [(0, 1, 0, 5)] ≤ 1 * defRho [(0, 1, 0, 5)] + (1 + 0) * srcDist [(0, 1, 0, 5)]) := by",
        "    ¬ (1 * defSigma [(0, 1, 0, 5)] ≤ 1 * defRho [(0, 1, 0, 5)] + (1 + 4) * srcDist [(0, 1, 0, 5)]) := by",
        "transfer_needs_premise", "decide"),
    "M26_projected_defect_shifted": (
        "      proj2 (m2app (tMat a (q1 * q2)) (x, 0)) := by\n  rw [projected_identity",
        "      (x + 1, 0) := by\n  rw [projected_identity",
        "projected_semigroup_defect_zero", "refute"),
    "M27_normal_leak_drops_coupling": (
        "    (m2app (gen2 a) (x, 0)).2 - (proj2 (m2app (gen2 a) (x, 0))).2 = a * x := by",
        "    (m2app (gen2 a) (x, 0)).2 - (proj2 (m2app (gen2 a) (x, 0))).2 = x := by",
        "normal_leak", "refute"),
    "M28_retraction_is_identity": (
        "theorem retract_idem (p : P3) : retract (retract p) = retract p :=",
        "theorem retract_idem (p : P3) : retract (retract p) = p :=",
        "retract_idem", "refute"),
    "M29_tangent_projection_doubled": (
        "m3mul (dPi x) (dPi x) i j = dPi x i j := by",
        "m3mul (dPi x) (dPi x) i j = 2 * dPi x i j := by",
        "tangent_proj_idem", "refute"),
    "M30_half_turn_single_square": (
        "    (∀ i < 3, ∀ j < 3, rot2 i j = id3 i j + 2 * m3mul gen3 gen3 i j) := by",
        "    (∀ i < 3, ∀ j < 3, rot2 i j = id3 i j + m3mul gen3 gen3 i j) := by",
        "rodrigues_quarter_turns", "decide"),
    "M31_chart_not_quadratic": (
        "theorem chart_not_affine : ¬ ∃ a b : Int, ∀ x, chartB x = a * x + b := by",
        "theorem chart_not_affine : ¬ ∃ a b : Int, ∀ x, chartB x = a * (x * x) + b := by",
        "chart_not_affine", "refute"),
    "M32_sound_without_trivial_kernels": (
        "    (es : List ι) (D : X → ι → G)\n"
        "    (htriv : ∀ e ∈ es, ∀ y, inJointKer (W e) y → y = NG.zero) : Sound NG W es D :=",
        "    (es : List ι) (D : X → ι → G) : Sound NG W es D :=",
        "sound_of_trivial_kernels", "refute"),
    "M33_unsound_without_green": (
        "(x : X) (hg : EdgeGreen W es (D x)) (e : ι) (he : e ∈ es)",
        "(x : X) (e : ι) (he : e ∈ es)",
        "unsound_of_witness", "refute"),
    "M34_separating_drops_additive_defect": (
        "    (hD : ∀ x x' e, D (subX x x') e = SG.sub (D x e) (D x' e))\n"
        "    (hW : ∀ e ∈ es,",
        "    (hW : ∀ e ∈ es,",
        "sound_iff_separating", "refute"),
    "M35_coupled_kernels_trivial": (
        "    ∀ e ∈ coupledEdges, ∃ y : V, y ≠ vzero ∧ inJointKer (coupledW e) y := by",
        "    ∀ e ∈ coupledEdges, ∀ y : V, inJointKer (coupledW e) y → y = vzero := by",
        "coupled_kernels_nontrivial", "refute"),
    "M36_three_patch_sound": (
        "theorem three_patch_unsound :\n"
        "    ¬ Sound vGauge (fun _ : Nat × Nat => [coord]) patch3_edges (fun s e => cob s e) := by",
        "theorem three_patch_unsound :\n"
        "    Sound vGauge (fun _ : Nat × Nat => [coord]) patch3_edges (fun s e => cob s e) := by",
        "three_patch_unsound", "refute"),
    "M37_quotient_attained_one": (
        "((-1 - (d0app (0, 0, 0)).2).natAbs : Int) = 2 := by",
        "((-1 - (d0app (0, 0, 0)).2).natAbs : Int) = 1 := by",
        "quotient_mass_attained", "decide"),
    "M38_separation_sharp_41": (
        "    (pairC [3] [[7]] [2]).natAbs = 42 ∧",
        "    (pairC [3] [[7]] [2]).natAbs = 41 ∧",
        "separation_sharp", "decide"),
    "M39_entry_max_floor_two": (
        "    maxAbs [1] * (maxAbs [1, 1] * entryMax [[1], [1]]) = 1 := by",
        "    maxAbs [1] * (maxAbs [1, 1] * entryMax [[1], [1]]) = 2 := by",
        "entry_max_floor_fails", "decide"),
}

# Each entry: `example (H : <mutated statement>) : False`, checked on the unmutated module.
REFUTATIONS = {
    "M1_mono_drops_nonnegative_time": """
example (H : ∀ {V V' G G' T s : Int}, 0 ≤ G → G ≤ G' → V' ≤ V →
    polyC V' G' T s ≤ polyC V G T s) : False := by
  have := @H 1 0 0 0 (-1) 1 (by decide) (by decide) (by decide)
  exact absurd this (by decide)
""",
    "M2_half_slope_window_doubled": """
example (H : ∀ {V G T s : Int}, 0 ≤ T → 24 * (G * G) * T ≤ V * (s * s) →
    V * T * (s * s) ≤ 2 * polyC V G T s) : False := by
  have := @H 24 1 1 1 (by decide) (by decide)
  exact absurd this (by decide)
""",
    "M3_edge_floor_drops_nonnegative_polynomial": """
example (H : ∀ {G Gs Vs T s en ed E : Int}, 0 ≤ G → G ≤ Gs → 0 ≤ T → 0 ≤ ed →
    ∀ es : List (Int × Int), (∀ e ∈ es, polyC e.2 G T s ≤ e.1) → (∀ e ∈ es, Vs ≤ e.2) →
    en * E ≤ ed * es.length → en * E * polyC Vs Gs T s ≤ ed * sumD es) : False := by
  have := @H 0 0 (-1) 1 1 0 1 0 (by decide) (by decide) (by decide) (by decide) [(-1, -1)]
    (by decide) (by decide) (by decide)
  exact absurd this (by decide)
""",
    "M7_transfer_drops_premise": """
example (H : ∀ (Lnum Lden : Nat) (qs : List Quad),
    Lden * defSigma qs ≤ Lden * defRho qs + (Lden + Lnum) * srcDist qs) : False :=
  transfer_needs_premise.2 (H 0 1 [(0, 1, 0, 5)])
""",
    "M8_transfer_drops_one_in_budget": """
example (H : ∀ (Lnum Lden : Nat) (qs : List Quad), Lden * projDist qs ≤ Lnum * srcDist qs →
    Lden * defSigma qs ≤ Lden * defRho qs + Lnum * srcDist qs) : False := by
  have := H 0 1 [(0, 1, 0, 0)] (by decide)
  exact absurd this (by decide)
""",
    "M9_semigroup_additive_in_q": """
example (H : ∀ a q1 q2 : Int, m2mul (tMat a q1) (tMat a q2) = tMat a (q1 + q2)) : False := by
  have := H 1 1 1
  exact absurd this (by decide)
""",
    "M10_orbit_drops_q_ne_one": """
example (H : ∀ a q x : Int, a ≠ 0 → x ≠ 0 →
    m2app (tMat a q) (x, 0) = (x, a * x * (1 - q)) ∧ a * x * (1 - q) ≠ 0) : False :=
  (H 1 1 1 (by decide) (by decide)).2 (by decide)
""",
    "M11_second_difference_halved": """
example (H : ∀ x h : Int, chartB (x + h) + chartB (x - h) - 2 * chartB x = h * h) : False := by
  have := H 0 1
  exact absurd this (by decide)
""",
    "M12_defect_formula_cubic": """
example (H : ∀ x y : Int,
    (sHalf (x, y, x * x)).1 - (sQuarter (sQuarter (x, y, x * x))).1 = -x - x * x * x) :
    False := by
  have := H 2 0
  exact absurd this (by decide)
""",
    "M14_sound_iff_zero_defect": """
example (H : ∀ {X G H ι : Type} (NG : Gauge G) {NH : Gauge H} (W : ι → List (LinCon NG NH))
    (es : List ι) (D : X → ι → G),
    Sound NG W es D ↔ ∀ x, ∀ e ∈ es, D x e = NG.zero) : False := by
  have := (H vGauge coupledW coupledEdges coupledD).1 coupled_sound
    (((1 : Int), (2 : Int)), vzero, vzero) 0 (by decide)
  exact absurd this (by decide)
""",
    "M15_coupled_unsound": """
example (H : ¬ Sound vGauge coupledW coupledEdges coupledD) : False := H coupled_sound
""",
    "M16_quotient_mass_three": """
example (H : ∀ (q : Int) (a : Int × Int × Int),
    3 * q ≤ ((q - (d0app a).1).natAbs : Int) + ((-q - (d0app a).2).natAbs : Int)) : False := by
  have := H 1 (0, 0, 0)
  exact absurd this (by decide)
""",
    "M17_separation_drops_shape": """
example (H : ∀ (l d : List Int) (B R : List (List Int)) (eta : Nat),
    pairC l R d = 0 → eta ≤ (pairC l B d).natAbs →
    eta ≤ maxAbs l * (l1 d * colMax (colSub B R)) ∧
      eta ≤ maxAbs l * (maxAbs d * entryL1 (colSub B R))) : False := by
  have := (H [1] [1] [[5]] [] 5 (by decide) (by decide)).1
  exact absurd this (by decide)
""",
    "M18_separation_drops_direct_collapse": """
example (H : ∀ (l d : List Int) (B R : List (List Int)) (eta : Nat), ShapeMatch B R →
    eta ≤ (pairC l B d).natAbs →
    eta ≤ maxAbs l * (l1 d * colMax (colSub B R)) ∧
      eta ≤ maxAbs l * (maxAbs d * entryL1 (colSub B R))) : False := by
  have := (H [1] [1] [[5]] [[5]] 5 ⟨rfl, trivial⟩ (by decide)).1
  exact absurd this (by decide)
""",
    "M19_separation_entrywise_max": """
example (H : ∀ (l d : List Int) (B R : List (List Int)) (eta : Nat), ShapeMatch B R →
    pairC l R d = 0 → eta ≤ (pairC l B d).natAbs →
    eta ≤ maxAbs l * (l1 d * colMax (colSub B R)) ∧
      eta ≤ maxAbs l * (maxAbs d * entryMax (colSub B R))) : False := by
  have := (H [1] [1, 1] [[1], [1]] [[0], [0]] 2 ⟨rfl, rfl, trivial⟩ (by decide) (by decide)).2
  exact absurd this (by decide)
""",
    "M21_member_floor_drops_rate_premise": """
example (H : ∀ {G Gs Vs T s : Int}, 0 ≤ G → G ≤ Gs → 0 ≤ T →
    ∀ es : List (Int × Int), (∀ e ∈ es, polyC e.2 G T s ≤ e.1) →
      (es.length : Int) * polyC Vs Gs T s ≤ sumD es) : False := by
  have := @H 0 0 5 1 1 (by decide) (by decide) (by decide) [(0, 0)] (by decide)
  exact absurd this (by decide)
""",
    "M22_site_floor_drops_site_density": """
example (H : ∀ {G Gs Vs T s en ed an ad E Vn : Int}, 0 ≤ G → G ≤ Gs → 0 ≤ T →
    0 ≤ polyC Vs Gs T s → 0 ≤ ed → 0 ≤ en → 0 ≤ ad → ∀ es : List (Int × Int),
    (∀ e ∈ es, polyC e.2 G T s ≤ e.1) → (∀ e ∈ es, Vs ≤ e.2) → en * E ≤ ed * es.length →
    an * en * Vn * polyC Vs Gs T s ≤ ad * ed * sumD es) : False := by
  have := @H 0 0 1 1 1 1 0 1 0 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) [] (by decide) (by decide) (by decide)
  exact absurd this (by decide)
""",
    "M24_lindblad_recovers_twelve": """
example (H : ∀ g : Int, 6 * ((2 * g) * (2 * g)) = 12 * (g * g)) : False := by
  have := H 1
  exact absurd this (by decide)
""",
    "M26_projected_defect_shifted": """
example (H : ∀ a q1 q2 x : Int,
    proj2 (m2app (tMat a q1) (proj2 (m2app (tMat a q2) (x, 0)))) = (x + 1, 0)) : False := by
  have := H 0 1 1 0
  exact absurd this (by decide)
""",
    "M27_normal_leak_drops_coupling": """
example (H : ∀ a x : Int,
    (m2app (gen2 a) (x, 0)).1 - (proj2 (m2app (gen2 a) (x, 0))).1 = 0 ∧
    (m2app (gen2 a) (x, 0)).2 - (proj2 (m2app (gen2 a) (x, 0))).2 = x) : False := by
  have := (H 2 1).2
  exact absurd this (by decide)
""",
    "M28_retraction_is_identity": """
example (H : ∀ p : P3, retract (retract p) = p) : False := by
  have := H (0, 0, 1)
  exact absurd this (by decide)
""",
    "M29_tangent_projection_doubled": """
example (H : ∀ x : Int, ∀ i < 3, ∀ j < 3, m3mul (dPi x) (dPi x) i j = 2 * dPi x i j) :
    False := by
  have := H 0 0 (by decide) 0 (by decide)
  exact absurd this (by decide)
""",
    "M31_chart_not_quadratic": """
example (H : ¬ ∃ a b : Int, ∀ x, chartB x = a * (x * x) + b) : False := by
  apply H
  refine ⟨1, 0, fun x => ?_⟩
  simp only [chartB, m3app, dPi, gen3]
  int_ring
""",
    "M32_sound_without_trivial_kernels": """
example (H : ∀ {X G H ι : Type} (NG : Gauge G) {NH : Gauge H} (W : ι → List (LinCon NG NH))
    (es : List ι) (D : X → ι → G), Sound NG W es D) : False :=
  three_patch_unsound (H vGauge _ patch3_edges _)
""",
    "M33_unsound_without_green": """
example (H : ∀ {X G H ι : Type} (NG : Gauge G) {NH : Gauge H} (W : ι → List (LinCon NG NH))
    (es : List ι) (D : X → ι → G) (x : X) (e : ι), e ∈ es → D x e ≠ NG.zero →
    ¬ Sound NG W es D) : False :=
  H vGauge coupledW coupledEdges coupledD (((1 : Int), (2 : Int)), vzero, vzero) 0 (by decide)
    (by decide) coupled_sound
""",
    "M34_separating_drops_additive_defect": """
example (H : ∀ {X G H ι : Type} (NG : Gauge G) {NH : Gauge H} (W : ι → List (LinCon NG NH))
    (es : List ι) (D : X → ι → G) (_subX : X → X → X) (SG : DiffOps G NG.zero)
    (SH : DiffOps H NH.zero),
    (∀ e ∈ es, ∀ w ∈ W e, ∀ a b, w.toFun (SG.sub a b) = SH.sub (w.toFun a) (w.toFun b)) →
    (Sound NG W es D ↔
      ∀ x x', (∀ e ∈ es, ∀ w ∈ W e, w.toFun (D x e) = w.toFun (D x' e)) →
        ∀ e ∈ es, D x e = D x' e)) : False := by
  let SG : DiffOps V vGauge.zero :=
    ⟨fun a b => (a.1 - b.1, a.2 - b.2), fun a => by
      show ((a.1 - a.1, a.2 - a.2) : V) = (0, 0)
      simp only [Int.sub_self],
     fun a b h => by
      have h' : ((a.1 - b.1, a.2 - b.2) : V) = (0, 0) := h
      simp only [Prod.mk.injEq] at h'
      exact Prod.ext (by omega) (by omega)⟩
  let SH : DiffOps Int zGauge.zero :=
    ⟨fun a b => a - b, fun a => Int.sub_self a, fun a b h => by
      have h' : a - b = 0 := h
      omega⟩
  have hiff := H vGauge (fun _ : Nat => [coord]) [0] (fun (x : V) (_ : Nat) => ((x.1, 1) : V))
    (fun a _ => a) SG SH (by
      intro e _ w hw a b
      have : w = coord := by simpa using hw
      subst this
      rfl)
  have hsep : ∀ x x' : V, (∀ e ∈ [0], ∀ w ∈ [coord], w.toFun ((x.1, 1) : V) =
      w.toFun ((x'.1, 1) : V)) → ∀ e ∈ [0], ((x.1, 1) : V) = (x'.1, 1) := by
    intro x x' h e he
    have h1 : x.1 = x'.1 := h e he coord (List.Mem.head _)
    rw [h1]
  have hs := hiff.2 hsep
  have hm := hs ((0, 0) : V) (by
    intro e he w hw
    have : w = coord := by simpa using hw
    subst this
    rfl)
  exact absurd hm (by decide)
""",
    "M35_coupled_kernels_trivial": """
example (H : ∀ e ∈ coupledEdges, ∀ y : V, inJointKer (coupledW e) y → y = vzero) : False := by
  have := H 0 (by decide) (1, 0) (by
    intro w hw
    have : w = coord2 := by simpa [coupledW] using hw
    subst this; rfl)
  exact absurd this (by decide)
""",
    "M36_three_patch_sound": """
example (H : Sound vGauge (fun _ : Nat × Nat => [coord]) patch3_edges (fun s e => cob s e)) :
    False := three_patch_unsound H
""",
}

DECL_START = re.compile(r"^(?:private )?(?:theorem|def|abbrev|example|instance|structure)\s+(\S*)")
ERROR_LINE = re.compile(r":(\d+):\d+: error")


def declaration_at(text, line_no):
    """Name of the declaration that contains 1-based line `line_no`."""
    lines = text.splitlines()
    for i in range(min(line_no, len(lines)) - 1, -1, -1):
        m = DECL_START.match(lines[i])
        if m:
            return m.group(1)
    return None


def first_error(output):
    for line in output.splitlines():
        m = ERROR_LINE.search(line)
        if m:
            return int(m.group(1)), line
    return None, None


def cut_after_section(text, pos):
    """The module cut at the first top-level section heading after `pos`, closed again."""
    m = SECTION.search(text, pos)
    if m is None:
        return text
    return text[:m.start()] + END + "\n"


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class Po000ProjectionCountermodelsMutationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.original = SOURCE.read_text(encoding="utf-8")

    def test_original_compiles(self):
        result = self._compile(self.original)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_every_refute_mutation_has_a_refutation(self):
        self.assertGreaterEqual(len(MUTATIONS), 6)
        for label, (_old, _new, _decl, kind) in MUTATIONS.items():
            self.assertIn(kind, ("decide", "refute"), label)
            self.assertEqual(kind == "refute", label in REFUTATIONS, label)

    def test_refutations_compile(self):
        self.assertEqual(self.original.count(END), 1)
        block = "\n".join(REFUTATIONS.values())
        result = self._compile(self.original.replace(END, block + "\n" + END, 1))
        output = result.stdout + result.stderr
        self.assertEqual(result.returncode, 0, output)
        self.assertNotIn("sorry", output)
        self.assertEqual(output.count("error"), 0, output)

    def test_mutations_fail_at_the_mutated_statement(self):
        for label, (old, _new, _decl, _kind) in MUTATIONS.items():
            self.assertEqual(self.original.count(old), 1, label)
        texts = {}
        for label, (old, new, _decl, kind) in MUTATIONS.items():
            if kind != "refute":
                continue
            pos = self.original.index(old)
            mutated = self.original.replace(old, new, 1)
            texts[label] = cut_after_section(mutated, pos + len(new))
        batch = self.original
        decide_decls = {}
        for label, (old, new, decl, kind) in MUTATIONS.items():
            if kind == "decide":
                batch = batch.replace(old, new, 1)
                decide_decls[decl] = label
        self.assertEqual(len(decide_decls), sum(m[3] == "decide" for m in MUTATIONS.values()))
        with ThreadPoolExecutor(max_workers=4) as pool:
            futures = {label: pool.submit(self._compile, text) for label, text in texts.items()}
            batch_result = self._compile(batch)
            results = {label: f.result() for label, f in futures.items()}
        for label, result in results.items():
            _old, _new, decl, _kind = MUTATIONS[label]
            with self.subTest(label=label):
                self.assertNotEqual(result.returncode, 0, label + " still compiles")
                line_no, line = first_error(result.stdout + result.stderr)
                self.assertIsNotNone(line_no, label)
                self.assertEqual(declaration_at(texts[label], line_no), decl, line)
        # The decide mutations sit in independent finite fixtures, so they are compiled as one
        # batch: every error must be a `decide` refutation, and each mutated fixture has one.
        self.assertNotEqual(batch_result.returncode, 0)
        seen = set()
        for line in (batch_result.stdout + batch_result.stderr).splitlines():
            m = ERROR_LINE.search(line)
            if not m:
                continue
            self.assertIn("`decide` proved that the proposition", line)
            seen.add(declaration_at(batch, int(m.group(1))))
        self.assertEqual(seen, set(decide_decls), sorted(set(decide_decls) - seen))

    def _compile(self, text):
        tmp = Path(tempfile.mkdtemp())
        try:
            path = tmp / "Po000ProjectionCountermodelsMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT,
                                  timeout=900,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
