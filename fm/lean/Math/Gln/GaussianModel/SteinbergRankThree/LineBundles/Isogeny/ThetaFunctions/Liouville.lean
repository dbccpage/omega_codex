import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.ThetaFunctions.EntireFunctions
import Mathlib.Analysis.Complex.Liouville
noncomputable section
namespace SteinbergRankThree.Isogeny
open Complex Set Filter
open scoped UpperHalfPlane Real ComplexConjugate Topology
variable {τ : ℍ} {d : ℤ} {c a : ℂ} {f : ℂ → ℂ}

theorem exists_period_near (τ : ℍ) (y : ℂ) : ∃ p, ‖y + period τ p‖ ≤ 1 + τ.im := by
  obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico τ.im_pos y.im 0
  obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico one_pos (y.re + n * τ.re) 0
  simp at hn hm
  refine ⟨(m, n), (norm_le_abs_re_add_abs_im _).trans (add_le_add ?_ ?_)⟩ <;> simp [period_apply, abs_le] <;> constructor <;> linarith

def secNorm (τ : ℍ) (d : ℤ) (c : ℂ) (f : ℂ → ℂ) (y : ℂ) : ℝ := ‖f y‖ * Real.exp (-(π / τ.im) * (d * normSq y / 2 + (conj c * y).re))

theorem Automorphic.secNorm_add (h : Automorphic τ d c f) (p y) : secNorm τ d c f (y + period τ p) = secNorm τ d c f y := by
  simp only [secNorm, h p y, multiplier, smul_eq_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, norm_exp]
  rw [mul_comm _ ‖f y‖, mul_assoc ‖f y‖, ← Real.exp_add, ← ofReal_div]; congr 2
  generalize π / τ.im = k
  simp [normSq_apply]; ring

theorem Sec.bounded (h : f ∈ Sec τ d c) : ∃ C, ∀ y, secNorm τ d c f y ≤ C := by
  have := h.1.continuous
  obtain ⟨C, b⟩ := (isCompact_closedBall (0 : ℂ) (1 + τ.im)).bddAbove_image (f := secNorm τ d c f) (by unfold secNorm; fun_prop)
  refine ⟨C, fun y => ?_⟩
  obtain ⟨p, k⟩ := exists_period_near τ y
  exact b ⟨_, mem_closedBall_zero_iff.2 k, h.2.secNorm_add p y⟩

theorem Sec.eq_expUnit_of_nonpos (h : f ∈ Sec τ d c) (hd : d ≤ 0) (y : ℂ) : f y = f 0 * expUnit τ c y := by
  obtain ⟨C, b⟩ := Sec.bounded h
  have e := (h.1.mul (differentiable_expUnit (τ := τ) (-c))).apply_eq_apply_of_bounded
    (isBounded_iff_forall_norm_le.2 ⟨C, forall_mem_range.2 fun y => le_trans ?_ (b y)⟩) y 0
  · simpa [expUnit_neg, mul_inv_eq_iff_eq_mul₀] using e
  simp only [Pi.mul_apply, norm_mul, secNorm, expUnit, norm_exp, ← ofReal_div, mul_assoc, re_ofReal_mul, map_neg, neg_mul, neg_re]
  gcongr
  have : d * normSq y ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (mod_cast hd) (normSq_nonneg y)
  nlinarith [div_pos Real.pi_pos τ.im_pos]

theorem Sec.eq_expUnit (h : f ∈ Sec τ 0 c) (y : ℂ) : f y = f 0 * expUnit τ c y := Sec.eq_expUnit_of_nonpos h le_rfl y

theorem Sec.multiplier_eq (h : f ∈ Sec τ d c) (hd : d ≤ 0) (n : f ≠ 0) (p y) : multiplier τ d c p y = expUnit τ c (period τ p) := by
  have e := Sec.eq_expUnit_of_nonpos h hd
  have z : f 0 ≠ 0 := fun z => n (funext fun y => by simp [e y, z])
  have k := h.2 p y
  rw [e, e y, expUnit_at_add, smul_eq_mul] at k
  exact mul_left_cancel₀ (mul_ne_zero z (expUnit_ne_zero (τ := τ) c y)) (by linear_combination -k)

theorem Sec.eq_zero_of_neg (h : f ∈ Sec τ d c) (hd : d < 0) : f = 0 := by
  by_contra n
  have e := congrArg norm ((Sec.multiplier_eq h hd.le n (1, 0) 1).trans (Sec.multiplier_eq h hd.le n (1, 0) 0).symm)
  simp [multiplier, period_apply, norm_exp, τ.im_ne_zero, hd.ne] at e

theorem Sec.eq_zero_of_notMem (h : f ∈ Sec τ 0 c) (hc : c ∉ periods τ) : f = 0 := by
  by_contra n
  have i := τ.im_ne_zero
  have k (p) : ∃ m : ℤ, (conj (period τ p) * c).im = m * τ.im := by
    have e := Sec.multiplier_eq h le_rfl n p 0
    rw [multiplier_eq_exp] at e
    refine (exp_eq_exp_iff_exists_int.1 e).imp fun m e => ?_
    have e := congrArg im e
    simp at e ⊢; field_simp at e; linarith
  obtain ⟨a, ha⟩ := k (1, 0)
  obtain ⟨b, hb⟩ := k (0, 1)
  simp [period_apply] at ha hb
  refine hc (mem_periods.2 ⟨-b, a, Complex.ext (mul_left_cancel₀ i ?_) (by simp [ha])⟩)
  simp only [add_re, mul_re, intCast_re, intCast_im, τ.coe_re]; push_cast
  linear_combination hb - τ.re * ha

theorem Sec.exists_zero (h : f ∈ Sec τ d c) (hd : d ≠ 0) : ∃ a, f a = 0 := by
  by_contra! n
  rcases hd.lt_or_gt with l | l
  · exact n 0 (congrFun (Sec.eq_zero_of_neg h l) 0)
  · exact inv_ne_zero (n 0) (congrFun (Sec.eq_zero_of_neg ⟨h.1.inv n, h.2.inv⟩ (by omega)) 0)

theorem Sec.of_mul {d' : ℤ} {c' : ℂ} {s g : ℂ → ℂ} (h : f ∈ Sec τ d c) (k : s ∈ Sec τ d' c') (n : s ≠ 0) (hg : Differentiable ℂ g)
    (e : ∀ y, f y = s y * g y) : g ∈ Sec τ (d - d') (c - c') := by
  refine ⟨hg, fun p => congrFun (entire_cancel k.1 n (Differentiable.continuous (𝕜 := ℂ) (by fun_prop))
    (Differentiable.continuous (𝕜 := ℂ) (by fun_prop)) fun y m => ?_)⟩
  have m' : s (y + period τ p) ≠ 0 := by simpa [k.2 p y]
  simpa [e, m, m'] using h.2.div k.2 p y
