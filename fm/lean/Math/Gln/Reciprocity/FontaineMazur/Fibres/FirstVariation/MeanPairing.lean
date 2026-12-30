import Gln.Reciprocity.FontaineMazur.Fibres.FirstVariation.Defs
import Gln.Reciprocity.FontaineMazur.Fibres.Barycentre

open Finset Real RealFiltration
open scoped BigOperators NNReal

namespace FontaineMazurTheory.Fibres

variable {Λ : DepthSpace} {K : Type} [Fintype K] [Group K] {P : PrimeDepths Λ} {bad : Finset ℕ}
  {law : ℕ → K → ℝ} (V : PlaceDepths P bad law) {W : Bundle Λ} {p : ℕ} {δ R R' e e' : ℝ}
  (η w : K → RealFiltration W.Sub)

theorem meanPairing_smul_left (hδ : 0 ≤ δ) (a : ℝ≥0) :
    meanPairing V p δ (fun κ => a • η κ) w = a * meanPairing V p δ η w := by
  simp only [meanPairing, pairing_smul_left (smul_nonneg hδ (V.nonneg p _)), ← mul_sum, ← mul_expect, mul_div_assoc]

theorem meanPairing_smul_right (hδ : 0 ≤ δ) {a : ℝ≥0} (ha : 0 < a) :
    meanPairing V p δ η (fun κ => a • w κ) = a * meanPairing V p (a * δ) η w := by
  simp only [meanPairing, pairing_smul_right (smul_nonneg hδ (V.nonneg p _)), smul_smul]
  rw [← mul_div_assoc, mul_assoc, mul_div_mul_left _ _ (by positivity)]

variable (hp : p.Prime) (good : p ∉ bad) (hδ : 0 < δ)
include hp good hδ

theorem meanPairing_translate_left (c : ℝ) :
    meanPairing V p δ (fun κ => (η κ).translate c) w = meanPairing V p δ η w + c * 𝔼 κ, (w κ).mean := by
  have l : 0 < log p := log_pos (mod_cast hp.one_lt)
  have move (g : K) : 𝔼 κ, (w (g * κ)).mean = 𝔼 κ, (w κ).mean :=
    Fintype.expect_equiv (Equiv.mulLeft g) _ _ fun _ => rfl
  simp only [meanPairing, pairing_translate_left (smul_nonneg hδ.le (V.nonneg p _)), expect_sum_comm]
  simp only [expect_add_distrib, ← mul_expect, move]
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul, size_smul, sum_size_places V hp good]
  field_simp

theorem meanPairing_translate_right (c : ℝ) :
    meanPairing V p δ η (fun κ => (w κ).translate c) = meanPairing V p δ η w + c * 𝔼 κ, (η κ).mean := by
  have l : 0 < log p := log_pos (mod_cast hp.one_lt)
  simp only [meanPairing, pairing_translate_right (smul_nonneg hδ.le (V.nonneg p _)), sum_add_distrib, ← mul_sum,
    ← sum_mul, size_smul, sum_size_places V hp good, expect_add_distrib, ← mul_expect]
  field_simp

omit [Group K] in
theorem abs_expect_sum_div_le [Nonempty K] {F : K → K → ℝ} (h : ∀ κ g, |F κ g| ≤ size (δ • V p g) * R) :
    |(𝔼 κ, ∑ g, F κ g) / (δ * log p)| ≤ R := by
  have l : 0 < δ * log p := mul_pos hδ (log_pos (mod_cast hp.one_lt))
  rw [abs_div, abs_of_pos l, div_le_iff₀' l]
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun κ _ =>
    (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun g _ => h κ g).trans_eq ?_))
  simp only [← sum_mul, size_smul, ← mul_sum, sum_size_places V hp good]

variable {η w} {η' w' : K → RealFiltration W.Sub}

theorem abs_meanPairing_le (hw : ∀ κ, ‖w κ‖ ≤ R) (hη : ∀ κ, ‖η κ‖ ≤ R') : |meanPairing V p δ η w| ≤ R * R' :=
  abs_expect_sum_div_le V hp good hδ fun κ g => by
    have n := smul_nonneg hδ.le (V.nonneg p g)
    exact (abs_pairing_le n _ _).trans <| (mul_assoc _ _ _).trans_le <| mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg' (hw _) (hη κ) (EuclideanCone.norm_nonneg _)
        ((EuclideanCone.norm_nonneg _).trans (hw 1))) (size_nonneg n)

theorem abs_meanPairing_sub_le (hw : ∀ κ, ‖w κ‖ ≤ R) (hη : ∀ κ, ‖η' κ‖ ≤ R') (near : ∀ κ, dist (η κ) (η' κ) ≤ e)
    (near' : ∀ κ, dist (w κ) (w' κ) ≤ e') :
    |meanPairing V p δ η w - meanPairing V p δ η' w'| ≤ R * e + R' * e' := by
  simp only [meanPairing, ← sub_div, ← expect_sub_distrib, ← sum_sub_distrib]
  refine abs_expect_sum_div_le V hp good hδ fun κ g => ?_
  have n := smul_nonneg hδ.le (V.nonneg p g)
  refine (abs_pairing_sub_le n _ _ _ _).trans <| le_of_eq_of_le (by ring) <| mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul (hw (g⁻¹ * κ)) (near κ) dist_nonneg ((EuclideanCone.norm_nonneg _).trans (hw 1)))
    (mul_le_mul (hη κ) (near' (g⁻¹ * κ)) dist_nonneg ((EuclideanCone.norm_nonneg _).trans (hη 1)))) (size_nonneg n)

theorem abs_meanPairing_depth_sub_le (hw : ∀ κ, ‖w κ‖ ≤ R) (hη : ∀ κ, ‖η κ‖ ≤ R') {a : ℝ} (ha : 0 < a) :
    |meanPairing V p (a * δ) η w - meanPairing V p δ η w| ≤ 2 * |a - 1| * (R * R') := by
  lift a to ℝ≥0 using ha.le
  have h₁ := abs_meanPairing_sub_le V hp good hδ hw hη (fun _ => (dist_self _).le) (w' := fun κ => a • w κ)
    (e' := |(a : ℝ) - 1| * R) fun κ => by rw [dist_comm, dist_smul_self]; gcongr; exact hw κ
  rw [meanPairing_smul_right V _ _ hδ.le (a := a) ha] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (abs_meanPairing_le V hp good (mul_pos ha hδ) hw hη) (abs_nonneg ((a : ℝ) - 1))
  rw [← abs_mul] at h₂
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith

theorem sq_mul_meanPairing_normalised (dim : W.dim = 1) {d : ℝ≥0} (hd : 0 < d) (a M : ℝ)
    (η w : K → RealFiltration W.Sub) :
    d ^ 2 * meanPairing V p (d * δ) (fun κ => (η κ).translate 1) (fun κ => d⁻¹ • (w κ).translate (-M)) =
      meanPairing V p δ (fun κ => (d • η κ).translate a) w + (d - a) * 𝔼 κ, (w κ).mean -
        M * d * (𝔼 κ, (η κ).mean + 1) := by
  have e : CompleteMetricLattice.mass W.Sub = 1 := dim
  rw [meanPairing_smul_right V _ _ (by positivity) (inv_pos.2 hd), NNReal.coe_inv,
    inv_mul_cancel_left₀ (by positivity), meanPairing_translate_right V _ _ hp good hδ,
    meanPairing_translate_left V _ _ hp good hδ, meanPairing_translate_left V _ _ hp good hδ,
    meanPairing_smul_left V _ _ hδ.le]
  simp only [mean_translate, e, expect_add_distrib, Fintype.expect_const]
  field_simp
  ring

end FontaineMazurTheory.Fibres
