"""Statement mutations of LocalTomographyTensor that must fail to compile.

Each mutation changes a theorem statement, a hypothesis or a fixture value so that the
statement becomes false. A mutation that still compiles means the theorem did not carry
the content it claims. Gated like the other real-Lean mutation tests. The module imports
WdpBatch10; each copy is compiled with `lake env lean`, so the module itself need not be a
build root.

Every mutation names the declaration where the first compile error must land, and how
its falsity is shown:
* "decide": the first error is a `decide` failure in that declaration, so the kernel
  evaluated the mutated finite statement to false.
* "refute": REFUTATIONS holds `example (H : <mutated statement, quantified>) : False` with a
  counterexample; for a mutated conjunction it refutes the mutated conjunct, which suffices.
  All refutations are appended to the unmutated module and must compile with no `sorry`.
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
SOURCE = ROOT / "lean4/WitnessedDifference/LocalTomographyTensor.lean"

MUTATIONS = {
    # label: (old, new, declaration of the first error, kind)
    "M1_real_qutrit_composite_count": (
        "K 1 3 * K 1 3 = 36 ∧ K 1 9 = 45 ∧", "K 1 3 * K 1 3 = 36 ∧ K 1 9 = 44 ∧",
        "count_table", "decide"),
    "M2_quaternion_count_equals_product": (
        "K 4 2 * K 4 2 = 36 ∧ K 4 4 = 28 ∧", "K 4 2 * K 4 2 = 36 ∧ K 4 4 = 36 ∧",
        "count_table", "decide"),
    "M3_mul_iff_drops_n_ge_two": (
        "theorem K_mul_iff (d n m : Nat) (hn : 2 ≤ n) (hm : 2 ≤ m) :",
        "theorem K_mul_iff (d n m : Nat) (hm : 2 ≤ m) :",
        "K_mul_iff", "refute"),
    "M4_identity_wrong_factor": (
        "      (d : Int) * (2 - d) * n * m * (n - 1) * (m - 1) := by\n  have h := poly_identity",
        "      (d : Int) * (1 - d) * n * m * (n - 1) * (m - 1) := by\n  have h := poly_identity",
        "dimension_identity", "refute"),
    "M5_real_deficit_wrong_side": (
        "theorem real_deficit (n m : Nat) : K 1 (n * m) = K 1 n * K 1 m + tri n * tri m := by",
        "theorem real_deficit (n m : Nat) : K 1 (n * m) + tri n * tri m = K 1 n * K 1 m := by",
        "real_deficit", "refute"),
    "M6_quaternion_excess_factor_four": (
        "K 4 n * K 4 m = K 4 (n * m) + 8 * tri n * tri m := by",
        "K 4 n * K 4 m = K 4 (n * m) + 4 * tri n * tri m := by",
        "quaternion_excess", "refute"),
    "M7_selection_drops_positivity": (
        "theorem positive_parameter_selects_two (d : Nat) (hd : 0 < d) :",
        "theorem positive_parameter_selects_two (d : Nat) :",
        "positive_parameter_selects_two", "refute"),
    "M8_real_carrier_of_dim_ten": (
        "theorem no_real_carrier_of_dim_nine (n : Nat) : K 1 n ≠ 9 := by",
        "theorem no_real_carrier_of_dim_nine (n : Nat) : K 1 n ≠ 10 := by",
        "no_real_carrier_of_dim_nine", "refute"),
    "M9_qutrit_count_matches_composite": (
        "    K 1 (3 * 3) ≠ K 1 3 * K 1 3 ∧ K 1 9 =", "    K 1 (3 * 3) = K 1 3 * K 1 3 ∧ K 1 9 =",
        "real_qutrit_deficit", "decide"),
    "M10_delta_seen_by_products": (
        "    tr4 delta (kron A B) = 0 := by", "    tr4 delta (kron A B) = 1 := by",
        "real_product_orthogonality", "refute"),
    "M11_trace_Y_drops_symmetry": (
        "theorem trace_Y_symmetric (A : Mat2) (hA : Sym2 A) : tr2 Ymat A = 0 := by",
        "theorem trace_Y_symmetric (A : Mat2) : tr2 Ymat A = 0 := by",
        "trace_Y_symmetric", "refute"),
    "M12_statistics_drop_symmetry": (
        "theorem rho_same_product_statistics (A B : Mat2) (hA : Sym2 A) :",
        "theorem rho_same_product_statistics (A B : Mat2) :",
        "rho_same_product_statistics", "refute"),
    "M13_minus_state_same_on_delta": (
        "tr4 rhoP delta = 4 ∧ tr4 rhoM delta = -4 ∧", "tr4 rhoP delta = 4 ∧ tr4 rhoM delta = 4 ∧",
        "rho_separated", "decide"),
    "M14_hidden_direction_drops_symmetry": (
        "theorem hidden_direction_unique (S : Mat4) (hS : Sym4 S)",
        "theorem hidden_direction_unique (S : Mat4)",
        "hidden_direction_unique", "refute"),
    "M15_anticommute_drops_X": (
        "theorem anticommute_XZ_forces_skew (R : Mat2) (hX : Anticommute R Xmat) (hZ : Anticommute R Zmat) :",
        "theorem anticommute_XZ_forces_skew (R : Mat2) (hZ : Anticommute R Zmat) :",
        "anticommute_XZ_forces_skew", "refute"),
    "M16_sigmaY_tensor_sign": (
        "gkron sigmaY sigmaY i j = ofIntM (smul4 (-1) delta) i j", "gkron sigmaY sigmaY i j = ofIntM delta i j",
        "sigmaY_complex_witness", "decide"),
    "M17_witness_lagrange_wrong_minor": (
        "      ofInt (normSq (conj (a 0) *ᵍ b 1 -ᵍ conj (a 1) *ᵍ b 0)) := by",
        "      ofInt (normSq (conj (a 0) *ᵍ b 0 -ᵍ conj (a 1) *ᵍ b 1)) := by",
        "witness_on_product", "refute"),
    "M18_bell_separable_drops_positive_multiple": (
        "theorem bell_not_separable (c : Nat) (hc : 0 < c) (L : List (Nat × GV2 × GV2)) :",
        "theorem bell_not_separable (c : Nat) (L : List (Nat × GV2 × GV2)) :",
        "bell_not_separable", "refute"),
    "M19_legacy_quarter_on_mixture": (
        "gtr4 (ofIntM witness2) (ofIntM mixC2) = zero ∧", "gtr4 (ofIntM witness2) (ofIntM mixC2) = ofInt 1 ∧",
        "bell_mixture_collision", "decide"),
    "M20_uniform_state_drops_nonzero_multiple": (
        "    ∀ (k : Int), k ≠ 0 → ∀ a b : GV2, vkron a b ≠", "    ∀ (k : Int), ∀ a b : GV2, vkron a b ≠",
        "uniform_table_entangled", "refute"),
    "M21_table_defect_sign": (
        "    W * w01 - (w00 + w01) * (w01 + w11) = -det ∧", "    W * w01 - (w00 + w01) * (w01 + w11) = det ∧",
        "table_defect", "refute"),
    "M22_twisted_gate_value": (
        "gtr4 (gkron plusI2 plusI2) (ofIntM (twisted seed2)) = ofInt 4 ∧",
        "gtr4 (gkron plusI2 plusI2) (ofIntM (twisted seed2)) = ofInt 0 ∧",
        "calibration_countermodels", "decide"),
    "M23_singlet_value": (
        "    quadR swapM (row4 0 1 (-1) 0) = -2 ∧", "    quadR swapM (row4 0 1 (-1) 0) = 0 ∧",
        "cone_countermodels", "decide"),
    "M24_no_signalling_drops_unitarity": (
        "theorem no_signalling (V : GM2) (s : Int) (hV : ∀ i j, gmul2 (gadj2 V) V i j = ofInt (s * id2 i j))\n    (ρ : GM4)",
        "theorem no_signalling (V : GM2) (s : Int)\n    (ρ : GM4)",
        "no_signalling", "refute"),
    "M25_product_iff_drops_q_nonzero": (
        "theorem psiU_product_iff (p : GI) (q : Int) (hq : q ≠ 0) :",
        "theorem psiU_product_iff (p : GI) (q : Int) :",
        "psiU_product_iff", "refute"),
    "M26_local_ops_drop_zero_det": (
        "theorem local_ops_keep_product_det (A M B : GM2) (h : det2 M = zero) :",
        "theorem local_ops_keep_product_det (A M B : GM2) :",
        "local_ops_keep_product_det", "refute"),
    "M27_pythagorean_concurrence": (
        "    normSq ⟨3, 4⟩ = 5 * 5 ∧ normSq (det2 (coeffU ⟨3, 4⟩ 5)) = 500 ∧",
        "    normSq ⟨3, 4⟩ = 5 * 5 ∧ normSq (det2 (coeffU ⟨3, 4⟩ 5)) = 400 ∧",
        "pythagorean_phase", "decide"),
    "M28_additive_drops_additivity": (
        "theorem additive_int_linear (f : Int → Int) (h : ∀ a b, f (a + b) = f a + f b) (c : Int) :",
        "theorem additive_int_linear (f : Int → Int) (c : Int) :",
        "additive_int_linear", "refute"),
    "M29_dumpRight_tag_not_collapsed": (
        "(∀ i j p, dumpRight (dlt i) (dlt j) p = dlt2 (i, false) p) ∧",
        "(∀ i j p, dumpRight (dlt i) (dlt j) p = dlt2 (i, j) p) ∧",
        "dumpRight_rival", "decide"),
    "M30_gateLeft_left_additive": (
        "    (∀ u v1 v2 p, gateLeft u (fun q => v1 q + v2 q) p = gateLeft u v1 p + gateLeft u v2 p) ∧",
        "    (∀ u1 u2 v p, gateLeft (fun q => u1 q + u2 q) v p = gateLeft u1 v p + gateLeft u2 v p) ∧",
        "gateLeft_rival", "refute"),
    "M31_sumRival_covariant": (
        "    ¬ ∃ W : (Bool → Int) → (Bool → Int), ∀ u v, sumRival u (zflip v) = W (sumRival u v) := by",
        "    ∃ W : (Bool → Int) → (Bool → Int), ∀ u v, sumRival u (zflip v) = W (sumRival u v) := by",
        "sumRival_not_covariant", "refute"),
    "M32_phase_gate_without_q_nonzero": (
        "    (q ≠ 0 → p ≠ ofInt q → det2 (coeffU p q) ≠ zero) := by",
        "    (p ≠ ofInt q → det2 (coeffU p q) ≠ zero) := by",
        "phase_gate_entangles", "refute"),
    "M33_pauli_y_drops_square": (
        "    ¬ ∃ R : Mat2, (∀ i j, mul2 R R i j = k * k * id2 i j) ∧ Anticommute R Xmat ∧\n      Anticommute R Zmat := by",
        "    ¬ ∃ R : Mat2, Anticommute R Xmat ∧\n      Anticommute R Zmat := by",
        "no_real_pauli_y", "refute"),
    "M34_psd_on_delta": (
        "theorem rho_psd (x : Fin 4 → Int) : 0 ≤ quadR rhoP x ∧ 0 ≤ quadR rhoM x := by",
        "theorem rho_psd (x : Fin 4 → Int) : 0 ≤ quadR rhoP x ∧ 0 ≤ quadR delta x := by",
        "rho_psd", "refute"),
    "M35_witness_strict_on_mixtures": (
        "    0 ≤ (gtr4 (ofIntM witness2) (mixture L)).re := by",
        "    0 < (gtr4 (ofIntM witness2) (mixture L)).re := by",
        "witness_nonneg_on_mixtures", "refute"),
    "M36_swap_block_wrong_overlap": (
        "    quad4 (ofIntM swapM) (vkron a b) = ofInt (normSq (conj (a 0) *ᵍ b 0 +ᵍ conj (a 1) *ᵍ b 1)) := by",
        "    quad4 (ofIntM swapM) (vkron a b) = ofInt (normSq (conj (a 0) *ᵍ b 0 -ᵍ conj (a 1) *ᵍ b 1)) := by",
        "swap_block_positive", "refute"),
    "M37_channel_drops_kraus_sum": (
        "theorem no_signalling_channel (L : List GM2) (s : Int)\n    (hL : ∀ i j, krausSum L i j = ofInt (s * id2 i j)) (ρ : GM4) :",
        "theorem no_signalling_channel (L : List GM2) (s : Int) (ρ : GM4) :",
        "no_signalling_channel", "refute"),
    "M38_hidden_direction_drops_orthogonality": (
        "theorem hidden_direction_unique (S : Mat4) (hS : Sym4 S)\n    (h : ∀ a b : Fin 3, tr4 S (kron (symBasis a) (symBasis b)) = 0) :",
        "theorem hidden_direction_unique (S : Mat4) (hS : Sym4 S) :",
        "hidden_direction_unique", "refute"),
    "M39_anticommute_drops_Z": (
        "theorem anticommute_XZ_forces_skew (R : Mat2) (hX : Anticommute R Xmat) (hZ : Anticommute R Zmat) :",
        "theorem anticommute_XZ_forces_skew (R : Mat2) (hX : Anticommute R Xmat) :",
        "anticommute_XZ_forces_skew", "refute"),
    "M40_der72_drops_positivity": (
        "theorem der72_case (d : Nat) (hd : 0 < d) :", "theorem der72_case (d : Nat) :",
        "der72_case", "refute"),
    "M41_kronecker_unique_swapped": (
        "    E.embed u v p = tensor u v p := by", "    E.embed u v p = tensor v u p := by",
        "additive_kronecker_unique", "refute"),
    "M42_poly_identity_drops_h1": (
        "theorem poly_identity (d n m t s u : Int) (h1 : 2 * t = n * m * (n * m - 1))\n    (h2 :",
        "theorem poly_identity (d n m t s u : Int)\n    (h2 :",
        "poly_identity", "refute"),
    "M43_product_det_drops_product": (
        "theorem product_det_zero (M : GM2) (h : IsProduct M) : det2 M = zero := by",
        "theorem product_det_zero (M : GM2) : det2 M = zero := by",
        "product_det_zero", "refute"),
    "M44_phase_gate_drops_u_ne_one": (
        "    (q ≠ 0 → p ≠ ofInt q → det2 (coeffU p q) ≠ zero) := by",
        "    (q ≠ 0 → det2 (coeffU p q) ≠ zero) := by",
        "phase_gate_entangles", "refute"),
}

# Each entry: `example (H : <mutated statement>) : False`, checked on the unmutated module.
REFUTATIONS = {
    "M3_mul_iff_drops_n_ge_two": """
example (H : ∀ d n m : Nat, 2 ≤ m → (K d (n * m) = K d n * K d m ↔ d = 0 ∨ d = 2)) : False := by
  rcases (H 1 1 2 (by decide)).mp (by decide) with h | h <;> exact absurd h (by decide)
""",
    "M4_identity_wrong_factor": """
example (H : ∀ d n m : Nat, 4 * ((K d (n * m) : Int) - (K d n : Int) * (K d m : Int)) =
    (d : Int) * (1 - d) * n * m * (n - 1) * (m - 1)) : False :=
  absurd (H 2 2 2) (by decide)
""",
    "M5_real_deficit_wrong_side": """
example (H : ∀ n m : Nat, K 1 (n * m) + tri n * tri m = K 1 n * K 1 m) : False :=
  absurd (H 2 2) (by decide)
""",
    "M6_quaternion_excess_factor_four": """
example (H : ∀ n m : Nat, K 4 n * K 4 m = K 4 (n * m) + 4 * tri n * tri m) : False :=
  absurd (H 2 2) (by decide)
""",
    "M7_selection_drops_positivity": """
example (H : ∀ d : Nat, (∀ n m, 2 ≤ n → 2 ≤ m → K d (n * m) = K d n * K d m) ↔ d = 2) : False :=
  absurd ((H 0).mp (fun n m hn hm => (K_mul_iff 0 n m hn hm).mpr (Or.inl rfl))) (by decide)
""",
    "M8_real_carrier_of_dim_ten": """
example (H : ∀ n : Nat, K 1 n ≠ 10) : False := H 4 (by decide)
""",
    "M10_delta_seen_by_products": """
example (H : ∀ A B : Mat2, Sym2 A → tr4 delta (kron A B) = 1) : False :=
  absurd (H id2 id2 (by unfold Sym2; decide)) (by decide)
""",
    "M11_trace_Y_drops_symmetry": """
example (H : ∀ A : Mat2, tr2 Ymat A = 0) : False :=
  absurd (H (mat2 (row2 0 1) (row2 0 0))) (by decide)
""",
    "M12_statistics_drop_symmetry": """
example (H : ∀ A B : Mat2, tr4 rhoP (kron A B) = tr4 rhoM (kron A B)) : False :=
  absurd (H (mat2 (row2 0 1) (row2 0 0)) (mat2 (row2 0 1) (row2 0 0))) (by decide)
""",
    "M14_hidden_direction_drops_symmetry": """
example (H : ∀ S : Mat4, (∀ a b : Fin 3, tr4 S (kron (symBasis a) (symBasis b)) = 0) →
    ∀ i j, S i j = S 0 3 * delta i j) : False :=
  absurd (H (mat4 (row4 0 1 0 0) (row4 (-1) 0 0 0) (row4 0 0 0 0) (row4 0 0 0 0)) (by decide) 0 1)
    (by decide)
""",
    "M15_anticommute_drops_X": """
example (H : ∀ R : Mat2, Anticommute R Zmat → R 0 0 = 0 ∧ R 1 1 = 0 ∧ R 1 0 = -R 0 1) : False :=
  absurd (H Xmat (by unfold Anticommute; decide)).2.2 (by decide)
""",
    "M17_witness_lagrange_wrong_minor": """
example (H : ∀ a b : GV2, quad4 (ofIntM witness2) (vkron a b) =
    ofInt (normSq (conj (a 0) *ᵍ b 0 -ᵍ conj (a 1) *ᵍ b 1))) : False :=
  absurd (H (grow2 ⟨1, 0⟩ zero) (grow2 ⟨1, 0⟩ zero)) (by decide)
""",
    "M18_bell_separable_drops_positive_multiple": """
example (H : ∀ (c : Nat) (L : List (Nat × GV2 × GV2)), gnsmul4 c (ofIntM bell2) ≠ mixture L) :
    False :=
  H 0 [] (by funext i j; revert i j; decide)
""",
    "M20_uniform_state_drops_nonzero_multiple": """
example (H : ∀ (k : Int), ∀ a b : GV2, vkron a b ≠ fun i => ofInt k *ᵍ psiUniform i) : False :=
  H 0 (fun _ => zero) (fun _ => zero) (by funext i; revert i; decide)
""",
    "M21_table_defect_sign": """
example (H : ∀ w00 w01 w10 w11 : Int,
    let W := w00 + w01 + w10 + w11
    let det := w00 * w11 - w01 * w10
    W * w00 - (w00 + w01) * (w00 + w10) = det ∧
    W * w01 - (w00 + w01) * (w01 + w11) = det ∧
    W * w10 - (w10 + w11) * (w00 + w10) = -det ∧
    W * w11 - (w10 + w11) * (w01 + w11) = det) : False :=
  absurd (H 1 0 0 1).2.1 (by decide)
""",
    "M24_no_signalling_drops_unitarity": """
example (H : ∀ (V : GM2) (s : Int) (ρ : GM4) (a a' : Fin 2),
    ptraceB (localB V ρ) a a' = ofInt s *ᵍ ptraceB ρ a a') : False :=
  absurd (H (ofIntM2 id2) 2 (ofIntM id4) 0 0) (by decide)
""",
    "M25_product_iff_drops_q_nonzero": """
example (H : ∀ (p : GI) (q : Int),
    (∃ k : Int, k ≠ 0 ∧ IsProduct (gsmul2 k (coeffU p q))) ↔ p = ofInt q) : False :=
  absurd ((H ⟨1, 0⟩ 0).mp ⟨1, by decide, grow2 zero (ofInt 1), grow2 zero ⟨1, 0⟩, by decide⟩)
    (by decide)
""",
    "M26_local_ops_drop_zero_det": """
example (H : ∀ A M B : GM2, det2 (gmul2 A (gmul2 M (transpose2 B))) = zero) : False :=
  absurd (H (ofIntM2 id2) (ofIntM2 id2) (ofIntM2 id2)) (by decide)
""",
    "M28_additive_drops_additivity": """
example (H : ∀ (f : Int → Int) (c : Int), f c = c * f 1) : False :=
  absurd (H (fun _ => 1) 0) (by decide)
""",
    "M30_gateLeft_left_additive": """
example (H : ∀ u1 u2 v p, gateLeft (fun q => u1 q + u2 q) v p = gateLeft u1 v p + gateLeft u2 v p) :
    False :=
  absurd (H (dlt false) (dlt true) (dlt false) (false, false)) (by decide)
""",
    "M31_sumRival_covariant": """
example (H : ∃ W : (Bool → Int) → (Bool → Int), ∀ u v, sumRival u (zflip v) = W (sumRival u v)) :
    False :=
  sumRival_not_covariant H
""",
    "M32_phase_gate_without_q_nonzero": """
example (H : ∀ (p : GI) (q : Int), p ≠ ofInt q → det2 (coeffU p q) ≠ zero) : False :=
  H ⟨1, 0⟩ 0 (by decide) (by decide)
""",
    "M33_pauli_y_drops_square": """
example (H : ∀ k : Int, k ≠ 0 → ¬ ∃ R : Mat2, Anticommute R Xmat ∧ Anticommute R Zmat) : False :=
  H 1 (by decide) ⟨fun _ _ => 0, by unfold Anticommute; decide, by unfold Anticommute; decide⟩
""",
    "M34_psd_on_delta": """
example (H : ∀ x : Fin 4 → Int, 0 ≤ quadR rhoP x ∧ 0 ≤ quadR delta x) : False :=
  absurd (H (row4 0 1 1 0)).2 (by decide)
""",
    "M35_witness_strict_on_mixtures": """
example (H : ∀ L : List (Nat × GV2 × GV2), 0 < (gtr4 (ofIntM witness2) (mixture L)).re) : False :=
  absurd (H []) (by decide)
""",
    "M36_swap_block_wrong_overlap": """
example (H : ∀ a b : GV2, quad4 (ofIntM swapM) (vkron a b) =
    ofInt (normSq (conj (a 0) *ᵍ b 0 -ᵍ conj (a 1) *ᵍ b 1))) : False :=
  absurd (H (grow2 ⟨1, 0⟩ ⟨1, 0⟩) (grow2 ⟨1, 0⟩ ⟨1, 0⟩)) (by decide)
""",
    "M37_channel_drops_kraus_sum": """
example (H : ∀ (L : List GM2) (s : Int) (ρ : GM4) (a a' : Fin 2),
    ptraceB (kraus L ρ) a a' = ofInt s *ᵍ ptraceB ρ a a') : False :=
  absurd (H [] 1 (ofIntM id4) 0 0) (by decide)
""",
    "M38_hidden_direction_drops_orthogonality": """
example (H : ∀ S : Mat4, Sym4 S → ∀ i j, S i j = S 0 3 * delta i j) : False :=
  absurd (H id4 (by unfold Sym4; decide) 0 0) (by decide)
""",
    "M39_anticommute_drops_Z": """
example (H : ∀ R : Mat2, Anticommute R Xmat → R 0 0 = 0 ∧ R 1 1 = 0 ∧ R 1 0 = -R 0 1) : False :=
  absurd (H Zmat (by unfold Anticommute; decide)).1 (by decide)
""",
    "M40_der72_drops_positivity": """
example (H : ∀ d : Nat, WitnessedDifference.WdpBatch10.carrierDimK d 4 =
        WitnessedDifference.WdpBatch10.carrierDimK d 2 *
          WitnessedDifference.WdpBatch10.carrierDimK d 2 ↔ d = 2) : False :=
  absurd ((H 0).mp (by decide)) (by decide)
""",
    "M41_kronecker_unique_swapped": """
example (H : ∀ (E : AdditiveKronecker) (u v : Bool → Int) (p : Bool × Bool),
    E.embed u v p = tensor v u p) : False :=
  absurd (H tensorEmbed.toAdditiveKronecker (dlt false) (dlt true) (false, true)) (by decide)
""",
    "M42_poly_identity_drops_h1": """
example (H : ∀ (d n m t s u : Int), 2 * s = n * (n - 1) → 2 * u = m * (m - 1) →
    4 * ((n * m + d * t) - (n + d * s) * (m + d * u)) =
      d * (2 - d) * n * m * (n - 1) * (m - 1)) : False :=
  absurd (H 1 2 2 0 1 1 (by decide) (by decide)) (by decide)
""",
    "M43_product_det_drops_product": """
example (H : ∀ M : GM2, det2 M = zero) : False := absurd (H (ofIntM2 id2)) (by decide)
""",
    "M44_phase_gate_drops_u_ne_one": """
example (H : ∀ (p : GI) (q : Int), q ≠ 0 → det2 (coeffU p q) ≠ zero) : False :=
  H ⟨1, 0⟩ 1 (by decide) (by decide)
""",
}

DECL_START = re.compile(r"^(?:theorem|def|abbrev|example|instance|structure|private def)\s+(\S*)")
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
class LocalTomographyTensorMutationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.original = SOURCE.read_text(encoding="utf-8")

    def test_original_compiles(self):
        result = self._compile(self.original)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_at_least_six_mutations(self):
        self.assertGreaterEqual(len(MUTATIONS), 6)

    def test_every_refute_mutation_has_a_refutation(self):
        for label, (_old, _new, _decl, kind) in MUTATIONS.items():
            self.assertIn(kind, ("decide", "refute"), label)
            self.assertEqual(kind == "refute", label in REFUTATIONS, label)

    def test_refutations_compile(self):
        marker = "end WitnessedDifference.LocalTomographyTensor"
        self.assertEqual(self.original.count(marker), 1)
        block = "\n".join(REFUTATIONS.values())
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
            path = tmp / "LocalTomographyTensorMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT,
                                  timeout=900,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
