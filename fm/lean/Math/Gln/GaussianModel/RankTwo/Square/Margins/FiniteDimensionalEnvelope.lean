import Gln.GaussianModel.RankTwo.Square.Margins.SmoothProfiles
import Gln.GaussianModel.Foundations.Zeros.HarmonicAnalysis.TestFunctions

noncomputable section
namespace RankTwoForms.Square.Margins
open GaussianFoundations Real
open Complex (I)
open AddCircle (toCircle)
open scoped ContDiff

def envelopeBasisFunction : Fin 3 ⊕ Fin datum.d × Fin 2 ⊕ RayClass → Posn → ℝ
  | .inl k, σ => σ.1 ^ k.1
  | .inr (.inl (i, k)), σ => (I ^ k.1 * toCircle (σ.2.1 i)).re
  | .inr (.inr c), σ => if σ.2.2 = c then 1 else 0

@[fun_prop] theorem continuous_envelopeBasisFunction (j) : Continuous (envelopeBasisFunction j) := by
  have := @AddCircle.continuous_toCircle 1
  obtain k | ⟨i, k⟩ | c := j <;> unfold envelopeBasisFunction
  exacts [by fun_prop, by fun_prop, (continuous_of_discreteTopology (f := fun x => if x = c then (1 : ℝ) else 0)).snd'.snd']

theorem mul_wave_mem_tests {ρ : ℝ → ℝ} (d : ContDiff ℝ ∞ ρ) (c : HasCompactSupport ρ) : ∀ j, (fun z => ρ (posFlow.out z).1 * envelopeBasisFunction j (posFlow.out z)) ∈ Zeros.flowTestFunctions posFlow
  | .inl k => Zeros.flowTestFunctions.comp_pos (φ := fun x => ρ x * x ^ k.1) (d.mul (by fun_prop)) c.mul_right
  | .inr (.inr c) => by
    let χ (c : RayClass) : Matrix RayClass RayClass ℂ := .of fun i j => if c + j = i then 1 else 0
    let σ : Zeros.URep posFlow := ⟨RayClass, ⟨⟨fun z => χ (posFlow.out z).2.2, by ext; simp [χ, Matrix.one_apply, eq_comm]⟩, fun _ _ => by ext; simp [χ, Matrix.mul_apply, add_assoc]⟩,
      (continuous_of_discreteTopology (f := χ)).comp posFlow.continuous_out.snd.snd, fun _ => by ext; simp [χ, eq_neg_add_iff_add_eq, eq_comm (a := _ + _)], fun _ => by
        ext; simp [χ, Matrix.one_apply, eq_comm]⟩
    simpa [σ, χ, envelopeBasisFunction, apply_ite Complex.re] using Zeros.flowTestFunctions.mem d ‹_› (σ.entry_mem c 0)
  | .inr (.inl (i, k)) => by
    have := @AddCircle.continuous_toCircle 1
    let χ (z : posFlow) : Matrix Unit Unit ℂ := (toCircle ((posFlow.out z).2.1 i) : ℂ) • 1
    let σ : Zeros.URep posFlow := ⟨Unit, ⟨⟨χ, by simp [χ]⟩, by simp [χ, AddCircle.toCircle_add, smul_smul, mul_comm]⟩, (by fun_prop : Continuous χ),
      by simp [χ, AddCircle.toCircle_neg, ← Circle.coe_inv_eq_conj], by simp [χ]⟩
    simpa [σ, χ, envelopeBasisFunction] using Zeros.flowTestFunctions.mem d c (SMulMemClass.smul_mem (I ^ k.1) (σ.entry_mem () ()))

theorem exists_quadratic_le_re_mul_toCircle {s S : ℝ} (l : |s| ≤ S) (y : UnitAddCircle) : ∃ z : ℂ, ‖z‖ ≤ 2 * S ∧ (z * toCircle y).re = -S ∧
    ∀ x : ℝ, |x| ≤ 2⁻¹ → s * x + S * x ^ 2 ≤ S + (z * toCircle (y + (x : UnitAddCircle))).re := by
  have n := (abs_nonneg s).trans l
  have e (x : ℝ) : ((-S - I * (s / (2 * π) : ℝ)) / toCircle y * toCircle (y + (x : UnitAddCircle)) : ℂ).re = s / (2 * π) * sin (2 * π * x) - S * cos (2 * π * x) := by
    rw [AddCircle.toCircle_add, Circle.coe_mul, ← mul_assoc, div_mul_cancel₀ _ (Circle.coe_ne_zero _), AddCircle.toCircle_apply_mk, Circle.coe_exp, div_one,
      Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    generalize s / (2 * π) = u; simp; ring
  refine ⟨(-S - I * (s / (2 * π) : ℝ)) / toCircle y, ?_, by simpa using e 0, fun x b => ?_⟩
  · grw [norm_div, Circle.norm_coe, div_one, norm_sub_le, norm_neg, norm_mul, Complex.norm_I, Complex.norm_of_nonneg n, Complex.norm_real, norm_div,
      norm_of_nonneg two_pi_pos.le, norm_eq_abs, l, ← two_le_pi]
    linarith
  have t : |2 * π * x| ≤ π := by grw [abs_mul, b, abs_of_pos two_pi_pos]; linarith
  have c := cos_le_one_sub_mul_cos_sq t
  have k : s / (2 * π) * (2 * π * x - sin (2 * π * x)) ≤ S * (π ^ 2 / 3 * x ^ 2) := by
    grw [le_abs_self (_ * (_ - _)), abs_mul, abs_sub_sin_le, pow_succ, sq_abs, t, abs_div, l, abs_of_pos two_pi_pos]
    exact le_of_eq (by field_simp; ring)
  replace k := k.trans (show _ ≤ S * (4 ^ 2 / 3 * x ^ 2) by grw [pi_le_four])
  rw [show 2 / π ^ 2 * (2 * π * x) ^ 2 = 8 * x ^ 2 by field_simp; ring] at c
  rw [mul_sub, ← mul_assoc, div_mul_cancel₀ _ two_pi_pos.ne'] at k
  rw [e]; nlinarith [mul_nonneg n (sq_nonneg x)]

theorem apply_eq_sum (s : MainLog →ₗ[ℝ] ℝ) (x : MainLog) : s x = s (1, 0) * x.1 + ∑ i, s (0, Pi.single i 1) * x.2 i := by
  have : x = x.1 • (1, 0) + ∑ i, x.2 i • ((0, Pi.single i 1) : MainLog) := by ext <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
  conv_lhs => rw [this]
  simp only [map_add, map_sum, map_smul, smul_eq_mul, mul_comm]

theorem exists_touch (R : ℝ) {r : ℝ} (n : 0 ≤ r) : ∃ B > 0, ∀ {M φ}, Gentle R M φ → ∀ y : Posn, |y.1| ≤ r → ∃ c : _ → ℝ,
    (∀ j, |c j| ≤ B * M) ∧ (∀ x, φ x ≤ ∑ j, c j * envelopeBasisFunction j x) ∧ ∑ j, c j * envelopeBasisFunction j y = φ y := by
  refine ⟨(2 + datum.d + 2 * r + r ^ 2) * ((2 * |R| + 2) ^ 2 + 1), by positivity, fun {M φ} h y l => ?_⟩
  have le : φ y + M ≤ ((2 * |R| + 2) ^ 2 + 1) * M := by linarith [h.le y]
  have most x : φ x ≤ ((2 * |R| + 2) ^ 2 + 1) * M := by linarith [h.le x, h.zero_le]
  rw [mul_assoc]; generalize ((2 * |R| + 2) ^ 2 + 1) * M = S at *
  have m := h.zero_le; have f := h.1 y
  have p : 0 ≤ S := by linarith
  obtain ⟨s, b, k⟩ := h.3.exists_slope h.1 y
  have b₀ : |s (1, 0)| ≤ S := (b _).trans (by simpa)
  choose z small eq ge using fun i => exists_quadratic_le_re_mul_toCircle (S := S) ((b (0, Pi.single i 1)).trans (by simpa [Pi.norm_single])) (y.2.1 i)
  let c : Fin 3 ⊕ Fin datum.d × Fin 2 ⊕ RayClass → ℝ := Sum.elim ![φ y + datum.d * S - s (1, 0) * y.1 + S * y.1 ^ 2, s (1, 0) - 2 * S * y.1, S] <|
    Sum.elim (fun j => ![(z j.1).re, (z j.1).im] j.2) fun c => if c = y.2.2 then 0 else S
  have e (x) : ∑ j, c j * envelopeBasisFunction j x = φ y + s (1, 0) * (x.1 - y.1) + S * (x.1 - y.1) ^ 2 + ∑ i, (S + (z i * toCircle (x.2.1 i)).re) + if x.2.2 = y.2.2 then 0 else S := by
    simp [c, envelopeBasisFunction, Fin.sum_univ_three, Fintype.sum_prod_type, Finset.sum_add_distrib]; ring
  refine ⟨c, ?_, fun x => ?_, by simp only [e, eq]; simp⟩
  · have : 0 ≤ datum.d * S := by positivity
    have : 0 ≤ r * S := by positivity
    have : 0 ≤ r ^ 2 * S := by positivity
    simp only [c, Sum.forall, Prod.forall, Sum.elim_inl, Sum.elim_inr, Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, IsEmpty.forall_iff, and_true]
    refine ⟨⟨?_, ?_, by rw [abs_of_nonneg p]; linarith⟩, fun i => by grw [Complex.abs_re_le_norm, Complex.abs_im_le_norm]; constructor <;> linarith [small i],
      fun c => by split_ifs; rw [abs_zero]; positivity; rw [abs_of_nonneg p]; linarith⟩
    · grw [abs_add_le, abs_sub, abs_mul, abs_mul, abs_pow, abs_of_nonneg (by positivity), abs_of_nonneg p, l, b₀]; linarith
    · grw [abs_sub, abs_mul, l, b₀, abs_of_nonneg (by positivity)]; linarith
  suffices k : ∀ x : Posn, x.2.2 = y.2.2 → φ x ≤ ∑ j, c j * envelopeBasisFunction j x by
    by_cases n : x.2.2 = y.2.2; exact k x n
    have := (h.1 _).trans (k (x.1, x.2.1, y.2.2) rfl)
    simp only [e, n, ↓reduceIte] at this ⊢; linarith [most x]
  refine (add_left_surjective y).forall.2 fun x same => ?_
  have zero : x.2.2 = 0 := add_eq_left.1 same
  have k := k (mainLift x)
  have sum := Finset.univ.sum_le_sum fun i _ => ge i ((mainLift x).2 i) ((abs_lift x i).trans_le ((norm_le_pi_norm x.2.1 i).trans (Posn.norm_torus_le _)))
  grw [principalPosition_mainLift zero, show M ≤ S by linarith, norm_lift zero, le_sqNorm, apply_eq_sum] at k
  simp only [sqNorm, ← abs_lift, sq_abs, show (mainLift x).1 = x.1 from rfl, zero, norm_zero] at k
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at sum
  rw [e, ite_eq_left same]
  simp only [coe_mainLift, Prod.fst_add, Prod.snd_add, Pi.add_apply] at sum ⊢
  linarith

end RankTwoForms.Square.Margins
