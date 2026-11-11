"""Statement mutations of GammaReconciliation that must fail to compile.

Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so that the
statement becomes false. A mutation that still compiles means the theorem did not carry the content
it claims. Gated like the other real-Lean mutation tests. The module imports
ProjectionObstruction.DualWitness.GeneralCertificate and WitnessedDifference.ComponentRepair; each
copy is compiled with `lake env lean`, so the module itself need not be a build root.

Every mutation names the declaration where the first compile error must land, and how its falsity
is shown:
* "decide": the first error is a `decide` failure in that declaration, so the kernel evaluated the
  mutated finite statement to false.
* "refute": REFUTATIONS holds `example (H : <mutated statement, quantified>) : False` with a
  counterexample; all refutations are appended to the unmutated module and must compile with no
  `sorry`. This shows the mutated statement is false, independently of why the mutated proof script
  stops. Hypothesis drops are refute mutations: the refutation shows the hypothesis is needed.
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
SOURCE = ROOT / "lean4/WitnessedDifference/GammaReconciliation.lean"

MUTATIONS = {
    # label: (old, new, declaration of the first error, kind)
    "M1_sufficiency_strict": (
        "rawGamma D w x ≤ repairedGamma D A w x u := by\n  obtain",
        "rawGamma D w x < repairedGamma D A w x u := by\n  obtain",
        "vertex_table_sufficiency", "refute"),
    "M2_extension_drops_box": (
        "  (∀ i, Int.natAbs (z i) ≤ w i) ∧ (∀ j, mulVecT A z j = 0) ∧\n",
        "  (∀ j, mulVecT A z j = 0) ∧\n",
        "vertex_table_sufficiency", "refute"),
    "M3_dup_quot_two": (
        "theorem dup_quot : IsMinValue (repairedGamma colD dupA unitW (vec1 1)) 1 := by",
        "theorem dup_quot : IsMinValue (repairedGamma colD dupA unitW (vec1 1)) 2 := by",
        "dup_quot", "decide"),
    "M4_dup_weighted_quot_two": (
        "IsMinValue (repairedGamma colD dupA w23 (vec1 1)) 3 := by",
        "IsMinValue (repairedGamma colD dupA w23 (vec1 1)) 2 := by",
        "dup_weighted", "decide"),
    "M5_farkas_bound_nonstrict": (
        "      dotProduct mu (mulVecT D (sgnW w s)) < 0) :\n    repairedGamma",
        "      dotProduct mu (mulVecT D (sgnW w s)) ≤ 0) :\n    repairedGamma",
        "farkas_value_gap", "refute"),
    "M6_farkas_exclusion_strict": (
        "    0 ≤ finSum m (fun i => Int.ofNat (w i) * (upper i + lower i)) +\n      dotProduct mu (mulVecT D (sgnW w s)) := by",
        "    0 < finSum m (fun i => Int.ofNat (w i) * (upper i + lower i)) +\n      dotProduct mu (mulVecT D (sgnW w s)) := by",
        "farkas_excludes_extension", "refute"),
    "M7_zero_test_drops_weight": (
        "(hw : 0 < w i₀) :\n    repairedGamma",
        ":\n    repairedGamma",
        "zero_test_gap", "refute"),
    "M8_sgnW_flipped": (
        "fun i => if s i then Int.ofNat (w i) else -Int.ofNat (w i)",
        "fun i => if s i then -Int.ofNat (w i) else Int.ofNat (w i)",
        "dotProduct_sgnW_signOf", "refute"),
    "M9_sandwich_drops_kill": (
        "    (hkill : ∀ i l, matMul L d0 i l = 0)\n    (hcol",
        "\n    (hcol",
        "residual_sandwich", "refute"),
    "M10_line2_colsum_wrong": (
        "colSumW (line2L p c) unitW j = qabs p + qabs (p - c) := by",
        "colSumW (line2L p c) unitW j = qabs p + qabs (p + c) := by",
        "line2_colSum", "refute"),
    "M11_contractive_open_interval": (
        "(qabs p + qabs (p - c) = c ↔ 0 ≤ p ∧ p ≤ c)",
        "(qabs p + qabs (p - c) = c ↔ 0 < p ∧ p ≤ c)",
        "line2_contractive_iff", "refute"),
    "M12_relaxation_five_thirds": (
        "(hcol : ∀ j, t 0 j + t 1 j + t 2 j ≤ T) (himg : s ≤ a 0 + a 1 + a 2) : 4 * s ≤ 3 * T := by",
        "(hcol : ∀ j, t 0 j + t 1 j + t 2 j ≤ T) (himg : s ≤ a 0 + a 1 + a 2) : 5 * s ≤ 3 * T := by",
        "four_thirds_relaxation", "refute"),
    "M13_floor_drops_sum": (
        "(hsum : a 0 + a 1 + a 2 = s)\n",
        "\n",
        "four_thirds_floor", "refute"),
    "M14_farkas13_rhs": (
        "combine (List.replicate 13 1) farkasRows = (List.replicate 12 0, -1) := by",
        "combine (List.replicate 13 1) farkasRows = (List.replicate 12 0, -2) := by",
        "farkas13_replays", "decide"),
    "M15_span_lower_five": (
        "theorem premium_span_lower (c : Int) (γ : Fin 5 → Int) : 4 * c ≤",
        "theorem premium_span_lower (c : Int) (γ : Fin 5 → Int) : 5 * c ≤",
        "premium_span_lower", "refute"),
    "M16_closed_lower_drops_closedness": (
        "(γ : Fin 5 → Int) (h : pCurl (pRes c γ) = 0) :\n    16 * c",
        "(γ : Fin 5 → Int) :\n    16 * c",
        "premium_closed_lower", "refute"),
    "M17_premium_closed_fifteen": (
        "weightedL1 pW (pRes 3 γ.1)) 16 ∧",
        "weightedL1 pW (pRes 3 γ.1)) 15 ∧",
        "closure_premium", "decide"),
    "M18_run_reaches_zero": (
        "      v * ((2 ^ n : Nat) : Int) = 2 * ((2 ^ N : Nat) : Int) ∧ 0 < v) ∧",
        "      v * ((2 ^ n : Nat) : Int) = 2 * ((2 ^ N : Nat) : Int) ∧ v = 0) ∧",
        "strict_decrease_does_not_terminate", "refute"),
    "M19_strict_decrease_on_int": (
        "theorem nat_strict_decrease_impossible (f : Nat → Nat) :",
        "theorem nat_strict_decrease_impossible (f : Nat → Int) :",
        "nat_strict_decrease_impossible", "refute"),
    "M20_uniform_decrement_exists": (
        "    ¬ ∃ p q : Nat, 0 < p ∧ ∀ n, p * 2 ^ (n + 1) ≤ q := by",
        "    ∃ p q : Nat, 0 < p ∧ ∀ n, p * 2 ^ (n + 1) ≤ q := by",
        "one_cell_no_uniform_decrement", "refute"),
    "M21_tri_phi_raw": (
        "IsMinValue (fun f => triL1 (fun i => x i - triD0 f i)) (qabs (triCurl x)) := by",
        "IsMinValue (fun f => triL1 (fun i => x i - triD0 f i)) (triL1 x) := by",
        "tri_phi", "refute"),
    "M22_coboundary_edit_raw": (
        "triL1 (vec3 1 1 0) = 2 ∧ triL1 (vec3 1 6 5) = 12 ∧",
        "triL1 (vec3 1 1 0) = 2 ∧ triL1 (vec3 1 6 5) = 2 ∧",
        "tri_coboundary_edit_refused", "decide"),
    "M23_no_table_for_opposite": (
        "¬ ∃ table : (Fin 2 → Bool) → Fin 2 → Int, ∀ s, VertexExtension colD dupA unitW s (table s) := by",
        "¬ ∃ table : (Fin 2 → Bool) → Fin 2 → Int, ∀ s, VertexExtension colD oppA unitW s (table s) := by",
        "dup_no_vertex_table", "refute"),
    "M24_distortion_three_is_two": (
        "    weightedL1 unitW (mulVec (line2L 2 1) (vec2 1 0)) = 3 ∧",
        "    weightedL1 unitW (mulVec (line2L 2 1) (vec2 1 0)) = 2 ∧",
        "line2_two_distortion_three", "decide"),
    "M25_opp_table_wrong_entry": (
        "    (if s ⟨0, by decide⟩ then vec2 1 1 else vec2 (-1) (-1))",
        "    (if s ⟨0, by decide⟩ then vec2 1 0 else vec2 (-1) (-1))",
        "opp_table_complete", "decide"),
    "M26_run_value_drops_scale_bound": (
        "    (∀ N n, n ≤ N → ∃ v : Int,",
        "    (∀ N n, ∃ v : Int,",
        "strict_decrease_does_not_terminate", "refute"),
    "M27_dual_bound_drops_box": (
        "(w : Fin m → Nat) (z : Fin m → Int) (hbox : ∀ i, Int.natAbs (z i) ≤ w i)\n    (hann",
        "(w : Fin m → Nat) (z : Fin m → Int)\n    (hann",
        "quotient_dual_bound", "refute"),
    "M28_dual_bound_drops_annihilation": (
        "    (hann : ∀ j, mulVecT A z j = 0) (x : Fin n → Int) (u : Fin k → Int) :\n    dotProduct z",
        "    (x : Fin n → Int) (u : Fin k → Int) :\n    dotProduct z",
        "quotient_dual_bound", "refute"),
    "M29_raw_descent_drops_kernel": (
        "    (h : ∀ i l, matMul D d0 i l = 0) (x : Fin n → Int) (y : Fin c → Int) :\n    rawGamma",
        "    (x : Fin n → Int) (y : Fin c → Int) :\n    rawGamma",
        "raw_descent", "refute"),
    "M30_quotient_descent_drops_lift": (
        "    (h : ∀ i l, matMul D d0 i l = matMul A G i l) (x : Fin n → Int)",
        "    (x : Fin n → Int)",
        "quotient_descent", "refute"),
    "M31_exclusion_drops_extension": (
        "(s : Fin m → Bool) (z : Fin m → Int) (hz : VertexExtension D A w s z)\n    (upper lower",
        "(s : Fin m → Bool) (z : Fin m → Int)\n    (upper lower",
        "farkas_excludes_extension", "refute"),
    "M32_exclusion_drops_upper_sign": (
        "\n    (hu : ∀ i, 0 ≤ upper i) (hl : ∀ i, 0 ≤ lower i)\n",
        "\n    (hl : ∀ i, 0 ≤ lower i)\n",
        "farkas_excludes_extension", "refute"),
    "M33_exclusion_drops_lower_sign": (
        "\n    (hu : ∀ i, 0 ≤ upper i) (hl : ∀ i, 0 ≤ lower i)\n",
        "\n    (hu : ∀ i, 0 ≤ upper i)\n",
        "farkas_excludes_extension", "refute"),
    "M34_exclusion_drops_combination": (
        "\n    (hcomb : ∀ i, upper i - lower i + mulVec A lam i + mulVec D mu i = 0) :\n    0 ≤ finSum",
        " :\n    0 ≤ finSum",
        "farkas_excludes_extension", "refute"),
    "M35_relaxation_drops_image_row": (
        "(hcol : ∀ j, t 0 j + t 1 j + t 2 j ≤ T) (himg : s ≤ a 0 + a 1 + a 2) : 4 * s ≤ 3 * T := by",
        "(hcol : ∀ j, t 0 j + t 1 j + t 2 j ≤ T) : 4 * s ≤ 3 * T := by",
        "four_thirds_relaxation", "refute"),
    "M36_relaxation_drops_diagonal_rows": (
        "    (hdiag : ∀ j, s - a j ≤ t j j) (hoff : ∀ i j, i ≠ j → a j ≤ t i j)\n    (hcol : ∀ j, t 0 j",
        "    (hoff : ∀ i j, i ≠ j → a j ≤ t i j)\n    (hcol : ∀ j, t 0 j",
        "four_thirds_relaxation", "refute"),
    "M37_relaxation_drops_offdiagonal_rows": (
        "    (hdiag : ∀ j, s - a j ≤ t j j) (hoff : ∀ i j, i ≠ j → a j ≤ t i j)\n    (hcol : ∀ j, t 0 j",
        "    (hdiag : ∀ j, s - a j ≤ t j j)\n    (hcol : ∀ j, t 0 j",
        "four_thirds_relaxation", "refute"),
    "M38_relaxation_drops_column_rows": (
        "(hcol : ∀ j, t 0 j + t 1 j + t 2 j ≤ T) (himg : s ≤ a 0 + a 1 + a 2) : 4 * s ≤ 3 * T := by",
        "(himg : s ≤ a 0 + a 1 + a 2) : 4 * s ≤ 3 * T := by",
        "four_thirds_relaxation", "refute"),
    "M39_sandwich_drops_split": (
        "    (hsplit : ∀ x i, c * x i - mulVec L x i = mulVec d0 (mulVec P x) i)\n    (hkill",
        "    (hkill",
        "residual_sandwich", "refute"),
    "M40_sandwich_drops_column_mass": (
        "    (hcol : ∀ j, colSumW L w j ≤ N * Int.ofNat (w j)) (x : Fin m → Int) :\n    (∀ φ",
        "    (x : Fin m → Int) :\n    (∀ φ",
        "residual_sandwich", "refute"),
    "M41_floor_drops_column_mass": (
        "    (hcol : ∀ j, qabs (s - a j) + 2 * qabs (a j) ≤ T) : 4 * s ≤ 3 * T := by",
        "    : 4 * s ≤ 3 * T := by",
        "four_thirds_floor", "refute"),
}

# Each entry: `example (H : <mutated statement>) : False`, checked on the unmutated module.
REFUTATIONS = {
    "M1_sufficiency_strict": r"""
example (H : ∀ {m n k : Nat} (D : Fin m → Fin n → Int) (A : Fin m → Fin k → Int) (w : Fin m → Nat)
    (table : (Fin m → Bool) → Fin m → Int), (∀ s, VertexExtension D A w s (table s)) →
    ∀ x u, rawGamma D w x < repairedGamma D A w x u) : False := by
  have := H colD oppA unitW oppTable opp_table_complete (vec1 0) (vec1 0)
  revert this; decide
""",
    "M2_extension_drops_box": r"""
example (H : ∀ {m n k : Nat} (D : Fin m → Fin n → Int) (A : Fin m → Fin k → Int) (w : Fin m → Nat)
    (table : (Fin m → Bool) → Fin m → Int),
    (∀ s, (∀ j, mulVecT A (table s) j = 0) ∧ (∀ j, mulVecT D (table s) j = mulVecT D (sgnW w s) j)) →
    ∀ x u, rawGamma D w x ≤ repairedGamma D A w x u) : False := by
  have hb := sufficiency_needs_box
  exact hb.2.2 (H colD dupA unitW (fun s i => if i.val = 0 then 0 else
    sgnW unitW s ⟨0, by decide⟩ + sgnW unitW s ⟨1, by decide⟩) hb.1 (vec1 1) (vec1 (-1)))
""",
    "M5_farkas_bound_nonstrict": r"""
example (H : ∀ {m n k : Nat} (D : Fin m → Fin n → Int) (A : Fin m → Fin k → Int)
    (w : Fin m → Nat) (s : Fin m → Bool) (upper lower : Fin m → Int) (lam : Fin k → Int)
    (mu : Fin n → Int), (∀ i, 0 ≤ upper i) → (∀ i, 0 ≤ lower i) →
    (∀ i, upper i - lower i + mulVec A lam i + mulVec D mu i = 0) →
    finSum m (fun i => Int.ofNat (w i) * (upper i + lower i)) +
      dotProduct mu (mulVecT D (sgnW w s)) ≤ 0 →
    repairedGamma D A w (fun j => -mu j) (fun j => -lam j) < rawGamma D w (fun j => -mu j)) :
    False := by
  have := H idD idD oneW (fun _ => true) (vec1 0) (vec1 0) (vec1 0) (vec1 0)
    (by decide) (by decide) (by decide) (by decide)
  revert this; decide
""",
    "M6_farkas_exclusion_strict": r"""
example (H : ∀ {m n k : Nat} (D : Fin m → Fin n → Int) (A : Fin m → Fin k → Int)
    (w : Fin m → Nat) (s : Fin m → Bool) (z : Fin m → Int) (hz : VertexExtension D A w s z)
    (upper lower : Fin m → Int) (lam : Fin k → Int) (mu : Fin n → Int)
    (hu : ∀ i, 0 ≤ upper i) (hl : ∀ i, 0 ≤ lower i)
    (hcomb : ∀ i, upper i - lower i + mulVec A lam i + mulVec D mu i = 0),
    0 < finSum m (fun i => Int.ofNat (w i) * (upper i + lower i)) +
      dotProduct mu (mulVecT D (sgnW w s))) : False := by
  have := H idD zeroM oneW (fun _ => true) (vec1 1) (by unfold VertexExtension; decide)
    (vec1 0) (vec1 0) (vec1 0) (vec1 0) (by decide) (by decide) (by decide)
  revert this; decide
""",
    "M7_zero_test_drops_weight": r"""
example (H : ∀ {m n k : Nat} (D : Fin m → Fin n → Int) (A : Fin m → Fin k → Int)
    (w : Fin m → Nat) (x : Fin n → Int) (u : Fin k → Int)
    (hzero : ∀ i, mulVec D x i + mulVec A u i = 0) (i₀ : Fin m) (hne : mulVec D x i₀ ≠ 0),
    repairedGamma D A w x u = 0 ∧ 0 < rawGamma D w x) : False := by
  have := (H idD idD (fun _ => 0) (vec1 1) (vec1 (-1)) (by decide) ⟨0, by decide⟩ (by decide)).2
  revert this; decide
""",
    "M8_sgnW_flipped": r"""
example (H : ∀ {m : Nat} (w : Fin m → Nat) (y : Fin m → Int),
    dotProduct (fun i => if signOf y i then -Int.ofNat (w i) else Int.ofNat (w i)) y =
      weightedL1 w y) : False := by
  have := H oneW (vec1 1)
  revert this; decide
""",
    "M9_sandwich_drops_kill": r"""
example (H : ∀ {m k : Nat} (d0 : Fin m → Fin k → Int) (L : Fin m → Fin m → Int)
    (P : Fin k → Fin m → Int) (w : Fin m → Nat) (c N : Int)
    (hsplit : ∀ x i, c * x i - mulVec L x i = mulVec d0 (mulVec P x) i)
    (hcol : ∀ j, colSumW L w j ≤ N * Int.ofNat (w j)) (x : Fin m → Int),
    (∀ φ, (∀ a, φ ≤ weightedL1 w (fun i => c * x i - mulVec d0 a i)) → φ ≤ weightedL1 w (mulVec L x)) ∧
    (∀ a, weightedL1 w (mulVec L x) ≤ N * weightedL1 w (fun i => x i - mulVec d0 a i))) : False := by
  have := (H (m := 1) (k := 1) (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 0) oneW 1 1
    (fun x i => by match i with | ⟨0, _⟩ => simp [mulVec, finSum]) (by decide) (vec1 1)).2 (vec1 1)
  revert this; decide
""",
    "M10_line2_colsum_wrong": r"""
example (H : ∀ (p c : Int) (j : Fin 2), colSumW (line2L p c) unitW j = qabs p + qabs (p + c)) :
    False := by
  have := H 1 1 ⟨0, by decide⟩
  revert this; decide
""",
    "M11_contractive_open_interval": r"""
example (H : ∀ p c : Int,
    c ≤ qabs p + qabs (p - c) ∧ (qabs p + qabs (p - c) = c ↔ 0 < p ∧ p ≤ c)) : False := by
  have := ((H 0 1).2.1 (by decide)).1
  revert this; decide
""",
    "M12_relaxation_five_thirds": r"""
example (H : ∀ (s T : Int) (a : Fin 3 → Int) (t : Fin 3 → Fin 3 → Int),
    (∀ j, s - a j ≤ t j j) → (∀ i j, i ≠ j → a j ≤ t i j) → (∀ j, t 0 j + t 1 j + t 2 j ≤ T) →
    s ≤ a 0 + a 1 + a 2 → 5 * s ≤ 3 * T) : False := by
  have := H 3 4 (fun _ => 1) (fun i j => if i = j then 2 else 1)
    (by decide) (by decide) (by decide) (by decide)
  omega
""",
    "M13_floor_drops_sum": r"""
example (H : ∀ (s T : Int) (a : Fin 3 → Int),
    (∀ j, qabs (s - a j) + 2 * qabs (a j) ≤ T) → 4 * s ≤ 3 * T) : False := by
  have := H 1 1 (fun _ => 0) (by decide)
  omega
""",
    "M15_span_lower_five": r"""
example (H : ∀ (c : Int) (γ : Fin 5 → Int), 5 * c ≤ weightedL1 pW (pRes c γ)) : False := by
  have := H 3 (vec5 0 6 3 3 3)
  revert this; decide
""",
    "M16_closed_lower_drops_closedness": r"""
example (H : ∀ (c : Int) (γ : Fin 5 → Int), 16 * c ≤ 3 * weightedL1 pW (pRes c γ)) : False := by
  have := H 3 (vec5 0 6 3 3 3)
  revert this; decide
""",
    "M18_run_reaches_zero": r"""
example (H : StrictRun (fun _ => 2) (fun n => 2 ^ n) ∧
    (∀ N n, n ≤ N → ∃ v : Int,
      IsMinValue (fun f => triL1 (fun i => triIter N n i - triD0 f i)) v ∧
      v * ((2 ^ n : Nat) : Int) = 2 * ((2 ^ N : Nat) : Int) ∧ v = 0) ∧
    (∀ p q : Nat, 0 < p → ∃ n, 2 * q < p * 2 ^ n)) : False := by
  obtain ⟨v, -, h1, h2⟩ := H.2.1 0 0 (Nat.le_refl 0)
  subst h2
  revert h1; decide
""",
    "M19_strict_decrease_on_int": r"""
example (H : ∀ f : Nat → Int, ¬ ∀ n, f (n + 1) < f n) : False :=
  H (fun n => -(n : Int)) (fun n => by omega)
""",
    "M20_uniform_decrement_exists": r"""
example (H : ∃ p q : Nat, 0 < p ∧ ∀ n, p * 2 ^ (n + 1) ≤ q) : False :=
  one_cell_no_uniform_decrement H
""",
    "M21_tri_phi_raw": r"""
example (H : ∀ x : Fin 3 → Int, IsMinValue (fun f => triL1 (fun i => x i - triD0 f i)) (triL1 x)) :
    False := by
  have := (H (vec3 1 1 2)).2 (vec3 0 1 2)
  revert this; decide
""",
    "M23_no_table_for_opposite": r"""
example (H : ¬ ∃ table : (Fin 2 → Bool) → Fin 2 → Int, ∀ s, VertexExtension colD oppA unitW s (table s)) :
    False :=
  H ⟨oppTable, opp_table_complete⟩
""",
    "M26_run_value_drops_scale_bound": r"""
example (H : StrictRun (fun _ => 2) (fun n => 2 ^ n) ∧
    (∀ N n, ∃ v : Int,
      IsMinValue (fun f => triL1 (fun i => triIter N n i - triD0 f i)) v ∧
      v * ((2 ^ n : Nat) : Int) = 2 * ((2 ^ N : Nat) : Int) ∧ 0 < v) ∧
    (∀ p q : Nat, 0 < p → ∃ n, 2 * q < p * 2 ^ n)) : False := by
  obtain ⟨⟨f1, hf1⟩, hl1⟩ := tri_phi (triIter 0 1)
  obtain ⟨v, ⟨⟨f2, hf2⟩, hl2⟩, h1, -⟩ := H.2.1 0 1
  have a := hl1 f2
  have b := hl2 f1
  rw [hf2] at a
  rw [hf1] at b
  have e : qabs (triCurl (triIter 0 1)) = 2 := by decide
  rw [show ((2 ^ 1 : Nat) : Int) = 2 from rfl, show ((2 ^ 0 : Nat) : Int) = 1 from rfl] at h1
  omega
""",
    "M27_dual_bound_drops_box": r"""
example (H : ∀ {m n k : Nat} (D : Fin m → Fin n → Int) (A : Fin m → Fin k → Int)
    (w : Fin m → Nat) (z : Fin m → Int) (hann : ∀ j, mulVecT A z j = 0) (x : Fin n → Int)
    (u : Fin k → Int), dotProduct z (mulVec D x) ≤ repairedGamma D A w x u) : False := by
  have := H idD zeroM oneW (vec1 2) (by decide) (vec1 1) (vec1 0)
  revert this; decide
""",
    "M28_dual_bound_drops_annihilation": r"""
example (H : ∀ {m n k : Nat} (D : Fin m → Fin n → Int) (A : Fin m → Fin k → Int)
    (w : Fin m → Nat) (z : Fin m → Int) (hbox : ∀ i, Int.natAbs (z i) ≤ w i) (x : Fin n → Int)
    (u : Fin k → Int), dotProduct z (mulVec D x) ≤ repairedGamma D A w x u) : False := by
  have := H idD idD oneW (vec1 1) (by decide) (vec1 1) (vec1 (-1))
  revert this; decide
""",
    "M29_raw_descent_drops_kernel": r"""
example (H : ∀ {m n c : Nat} (D : Fin m → Fin n → Int) (d0 : Fin n → Fin c → Int)
    (w : Fin m → Nat) (x : Fin n → Int) (y : Fin c → Int),
    rawGamma D w (fun j => x j + mulVec d0 y j) = rawGamma D w x) : False := by
  have := H idD idD oneW (vec1 0) (vec1 1)
  revert this; decide
""",
    "M30_quotient_descent_drops_lift": r"""
example (H : ∀ {m n k c : Nat} (D : Fin m → Fin n → Int) (A : Fin m → Fin k → Int)
    (d0 : Fin n → Fin c → Int) (G : Fin k → Fin c → Int) (w : Fin m → Nat) (x : Fin n → Int)
    (y : Fin c → Int) (u : Fin k → Int),
    repairedGamma D A w (fun j => x j + mulVec d0 y j) u =
      repairedGamma D A w x (fun j => u j + mulVec G y j)) : False := by
  have := H idD idD idD zeroM oneW (vec1 0) (vec1 1) (vec1 0)
  revert this; decide
""",
    "M31_exclusion_drops_extension": r"""
example (H : ∀ {m n k : Nat} (D : Fin m → Fin n → Int) (A : Fin m → Fin k → Int)
    (w : Fin m → Nat) (s : Fin m → Bool) (z : Fin m → Int)
    (upper lower : Fin m → Int) (lam : Fin k → Int) (mu : Fin n → Int)
    (hu : ∀ i, 0 ≤ upper i) (hl : ∀ i, 0 ≤ lower i)
    (hcomb : ∀ i, upper i - lower i + mulVec A lam i + mulVec D mu i = 0),
    0 ≤ finSum m (fun i => Int.ofNat (w i) * (upper i + lower i)) +
      dotProduct mu (mulVecT D (sgnW w s))) : False := by
  have := H colD dupA unitW (sgn2 true true) (vec2 0 0) (vec2 0 1) (vec2 0 0) (vec1 1) (vec1 (-1))
    (by decide) (by decide) (by decide)
  revert this; decide
""",
    "M32_exclusion_drops_upper_sign": r"""
example (H : ∀ {m n k : Nat} (D : Fin m → Fin n → Int) (A : Fin m → Fin k → Int)
    (w : Fin m → Nat) (s : Fin m → Bool) (z : Fin m → Int) (hz : VertexExtension D A w s z)
    (upper lower : Fin m → Int) (lam : Fin k → Int) (mu : Fin n → Int)
    (hl : ∀ i, 0 ≤ lower i)
    (hcomb : ∀ i, upper i - lower i + mulVec A lam i + mulVec D mu i = 0),
    0 ≤ finSum m (fun i => Int.ofNat (w i) * (upper i + lower i)) +
      dotProduct mu (mulVecT D (sgnW w s))) : False := by
  have := H idD zeroM oneW (fun _ => false) (vec1 (-1)) (by unfold VertexExtension; decide)
    (vec1 (-1)) (vec1 0) (vec1 0) (vec1 1) (by decide) (by decide)
  revert this; decide
""",
    "M33_exclusion_drops_lower_sign": r"""
example (H : ∀ {m n k : Nat} (D : Fin m → Fin n → Int) (A : Fin m → Fin k → Int)
    (w : Fin m → Nat) (s : Fin m → Bool) (z : Fin m → Int) (hz : VertexExtension D A w s z)
    (upper lower : Fin m → Int) (lam : Fin k → Int) (mu : Fin n → Int)
    (hu : ∀ i, 0 ≤ upper i)
    (hcomb : ∀ i, upper i - lower i + mulVec A lam i + mulVec D mu i = 0),
    0 ≤ finSum m (fun i => Int.ofNat (w i) * (upper i + lower i)) +
      dotProduct mu (mulVecT D (sgnW w s))) : False := by
  have := H idD zeroM oneW (fun _ => true) (vec1 1) (by unfold VertexExtension; decide)
    (vec1 0) (vec1 (-1)) (vec1 0) (vec1 (-1)) (by decide) (by decide)
  revert this; decide
""",
    "M34_exclusion_drops_combination": r"""
example (H : ∀ {m n k : Nat} (D : Fin m → Fin n → Int) (A : Fin m → Fin k → Int)
    (w : Fin m → Nat) (s : Fin m → Bool) (z : Fin m → Int) (hz : VertexExtension D A w s z)
    (upper lower : Fin m → Int) (lam : Fin k → Int) (mu : Fin n → Int)
    (hu : ∀ i, 0 ≤ upper i) (hl : ∀ i, 0 ≤ lower i),
    0 ≤ finSum m (fun i => Int.ofNat (w i) * (upper i + lower i)) +
      dotProduct mu (mulVecT D (sgnW w s))) : False := by
  have := H idD zeroM oneW (fun _ => true) (vec1 1) (by unfold VertexExtension; decide)
    (vec1 0) (vec1 0) (vec1 0) (vec1 (-1)) (by decide) (by decide)
  revert this; decide
""",
    "M35_relaxation_drops_image_row": r"""
example (H : ∀ (s T : Int) (a : Fin 3 → Int) (t : Fin 3 → Fin 3 → Int),
    (∀ j, s - a j ≤ t j j) → (∀ i j, i ≠ j → a j ≤ t i j) → (∀ j, t 0 j + t 1 j + t 2 j ≤ T) →
    4 * s ≤ 3 * T) : False := by
  have := H 1 1 (fun _ => 0) (fun i j => if i = j then 1 else 0) (by decide) (by decide) (by decide)
  omega
""",
    "M36_relaxation_drops_diagonal_rows": r"""
example (H : ∀ (s T : Int) (a : Fin 3 → Int) (t : Fin 3 → Fin 3 → Int),
    (∀ i j, i ≠ j → a j ≤ t i j) → (∀ j, t 0 j + t 1 j + t 2 j ≤ T) → s ≤ a 0 + a 1 + a 2 →
    4 * s ≤ 3 * T) : False := by
  have := H 1 0 (fun j => if j.val = 0 then 1 else 0)
    (fun i j => if j.val = 0 then (if i.val = 0 then -2 else 1) else 0) (by decide) (by decide) (by decide)
  omega
""",
    "M37_relaxation_drops_offdiagonal_rows": r"""
example (H : ∀ (s T : Int) (a : Fin 3 → Int) (t : Fin 3 → Fin 3 → Int),
    (∀ j, s - a j ≤ t j j) → (∀ j, t 0 j + t 1 j + t 2 j ≤ T) → s ≤ a 0 + a 1 + a 2 →
    4 * s ≤ 3 * T) : False := by
  have := H 1 1 (fun j => if j.val = 0 then 1 else 0)
    (fun i j => if i = j then (if j.val = 0 then 0 else 1) else 0) (by decide) (by decide) (by decide)
  omega
""",
    "M38_relaxation_drops_column_rows": r"""
example (H : ∀ (s T : Int) (a : Fin 3 → Int) (t : Fin 3 → Fin 3 → Int),
    (∀ j, s - a j ≤ t j j) → (∀ i j, i ≠ j → a j ≤ t i j) → s ≤ a 0 + a 1 + a 2 →
    4 * s ≤ 3 * T) : False := by
  have := H 1 0 (fun j => if j.val = 0 then 1 else 0) (fun _ _ => 1) (by decide) (by decide) (by decide)
  omega
""",
    "M39_sandwich_drops_split": r"""
example (H : ∀ {m k : Nat} (d0 : Fin m → Fin k → Int) (L : Fin m → Fin m → Int)
    (P : Fin k → Fin m → Int) (w : Fin m → Nat) (c N : Int)
    (hkill : ∀ i l, matMul L d0 i l = 0)
    (hcol : ∀ j, colSumW L w j ≤ N * Int.ofNat (w j)) (x : Fin m → Int),
    (∀ φ, (∀ a, φ ≤ weightedL1 w (fun i => c * x i - mulVec d0 a i)) → φ ≤ weightedL1 w (mulVec L x)) ∧
    (∀ a, weightedL1 w (mulVec L x) ≤ N * weightedL1 w (fun i => x i - mulVec d0 a i))) : False := by
  have h := (H (m := 1) (k := 1) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) oneW 1 0
    (by decide) (by decide) (vec1 1)).1 1 (fun a => by simp [weightedL1, mulVec, finSum, oneW, vec1])
  revert h; decide
""",
    "M40_sandwich_drops_column_mass": r"""
example (H : ∀ {m k : Nat} (d0 : Fin m → Fin k → Int) (L : Fin m → Fin m → Int)
    (P : Fin k → Fin m → Int) (w : Fin m → Nat) (c N : Int)
    (hsplit : ∀ x i, c * x i - mulVec L x i = mulVec d0 (mulVec P x) i)
    (hkill : ∀ i l, matMul L d0 i l = 0) (x : Fin m → Int),
    (∀ φ, (∀ a, φ ≤ weightedL1 w (fun i => c * x i - mulVec d0 a i)) → φ ≤ weightedL1 w (mulVec L x)) ∧
    (∀ a, weightedL1 w (mulVec L x) ≤ N * weightedL1 w (fun i => x i - mulVec d0 a i))) : False := by
  have := (H (m := 1) (k := 1) (fun _ _ => 0) (fun _ _ => 1) (fun _ _ => 0) oneW 1 0
    (fun x i => by match i with | ⟨0, _⟩ => simp [mulVec, finSum]) (by decide) (vec1 1)).2 (vec1 0)
  revert this; decide
""",
    "M41_floor_drops_column_mass": r"""
example (H : ∀ (s T : Int) (a : Fin 3 → Int), a 0 + a 1 + a 2 = s → 4 * s ≤ 3 * T) : False := by
  have := H 3 0 (fun _ => 1) (by decide)
  omega
""",
}

DECL_START = re.compile(r"^(?:theorem|def|abbrev|example|instance|structure|@\[reducible\] def)\s+(\S*)")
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


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class GammaReconciliationMutationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.original = SOURCE.read_text(encoding="utf-8")

    def test_original_compiles(self):
        result = self._compile(self.original)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_every_refute_mutation_has_a_refutation(self):
        for label, (_old, _new, _decl, kind) in MUTATIONS.items():
            self.assertIn(kind, ("decide", "refute"), label)
            self.assertEqual(kind == "refute", label in REFUTATIONS, label)
        self.assertEqual(set(REFUTATIONS) - set(MUTATIONS), set())

    def test_refutations_compile(self):
        marker = "end WitnessedDifference.GammaReconciliation"
        self.assertEqual(self.original.count(marker), 1)
        block = "\n".join(REFUTATIONS.values())
        self.assertNotRegex(block, r"\b(sorry|admit|native_decide)\b")
        result = self._compile(self.original.replace(marker, block + "\n" + marker, 1))
        output = result.stdout + result.stderr
        self.assertEqual(result.returncode, 0, output)
        self.assertNotIn("sorry", output)
        self.assertEqual(output.count("error"), 0, output)

    def test_mutations_fail_at_the_mutated_statement(self):
        for label, (old, _new, _decl, _kind) in MUTATIONS.items():
            self.assertEqual(self.original.count(old), 1, label)
        texts = {label: self.original.replace(old, new, 1)
                 for label, (old, new, _decl, _kind) in MUTATIONS.items()}
        with ThreadPoolExecutor(max_workers=4) as pool:
            results = dict(zip(texts, pool.map(self._compile, texts.values())))
        for label, result in results.items():
            _old, _new, decl, kind = MUTATIONS[label]
            with self.subTest(label=label):
                self.assertNotEqual(result.returncode, 0, label + " still compiles")
                line_no, line = first_error(result.stdout + result.stderr)
                self.assertIsNotNone(line_no, label)
                self.assertEqual(declaration_at(texts[label], line_no), decl, line)
                if kind == "decide":
                    self.assertIn("`decide` proved that the proposition", line, label)

    def _compile(self, text):
        tmp = Path(tempfile.mkdtemp())
        try:
            path = tmp / "GammaReconciliationMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT,
                                  timeout=900,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
