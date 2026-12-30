import Gln.GaussianModel.SteinbergRankThree.Automorphic.Blocks.LogarithmIncrements
import Gln.GaussianModel.SteinbergRankThree.Automorphic.SecondMoment.Defs

noncomputable section

namespace SteinbergRankThree.Analysis.Blocks

open NumberField Finset MeasureTheory Filter Topology Automorphic
open Complex (I exp)
open scoped FourierTransform Real ContDiff

variable {w x x' K C η : ℝ} {f : ℝ → ℝ} {g D D' : ℝ → ℂ}

def smear (f : ℝ → ℝ) (x : ℝ) (g : ℝ → ℂ) : ℂ := ∫ ξ, f ξ * (expMulI₂ (ξ * x) * g ξ)

def bound (f : ℝ → ℝ) (K : ℝ) : ℝ := ∫ ξ, |f ξ| * Real.exp (K * growth ξ)

theorem bound_nonneg (f K) : 0 ≤ bound f K := by unfold bound; positivity

theorem growth_le (ξ) : growth ξ ≤ Real.exp (growth ξ) := by linarith [Real.add_one_le_exp (growth ξ)]

theorem le_exp_growth (ξ) : 1 + |ξ| ≤ Real.exp (2 * growth ξ) := by
  have := growth_pos ξ
  grw [two_mul, Real.exp_add, ← growth_le, ← growth_le, growth, ← Real.rpow_add (by positivity)]
  exact Real.self_le_rpow_of_one_le (by simp) (by norm_num)

namespace Window

variable (W : Window w f)
include W

theorem moment (n : ℕ) : Integrable fun ξ => |f ξ| * (1 + |ξ|) ^ n :=
  have := W.continuous
  (W.decay (n * 2)).mono' (by fun_prop) <| .of_forall fun ξ => by grw [Real.norm_of_nonneg (by positivity), le_exp_growth, ← Real.exp_nat_mul, mul_assoc]

theorem norm_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℝ → E} (h : ∀ ξ, ‖g ξ‖ ≤ C * Real.exp (K * growth ξ)) :
    ‖∫ ξ, (f ξ : ℂ) • g ξ‖ ≤ C * bound f K := by
  rw [bound, ← integral_const_mul]
  exact norm_integral_le_of_norm_le ((W.decay K).const_mul C) <| .of_forall fun ξ => by grw [norm_smul, h, mul_left_comm]; simp

theorem integrable_exp (c : Continuous D) (h : ∀ ξ, ‖D ξ‖ ≤ K * growth ξ) (x) : Integrable fun ξ => f ξ * (expMulI₂ (ξ * x) * exp (D ξ)) :=
  have := W.continuous
  (W.decay K).mono' (by fun_prop) <| .of_forall fun ξ => by grw [norm_mul, norm_mul, Complex.norm_exp_le_exp_norm, h]; simp

theorem norm_smear (h : ∀ ξ, ‖D ξ‖ ≤ K * growth ξ) (x) : ‖smear f x fun ξ => exp (D ξ)‖ ≤ bound f K :=
  (W.norm_le (C := 1) (g := fun ξ => expMulI₂ (ξ * x) * exp (D ξ)) fun ξ => by grw [norm_mul, norm_expMulI₂, Complex.norm_exp_le_exp_norm, h]).trans_eq (one_mul _)

theorem smear_sub (c : Continuous D) (c' : Continuous D') (h : ∀ ξ, ‖D ξ‖ ≤ K * growth ξ) (k : ∀ ξ, ‖D' ξ - D ξ‖ ≤ η * growth ξ)
    (l : |x' - x| ≤ η) (o : η ≤ 1) : ‖(smear f x' fun ξ => exp (D' ξ)) - smear f x fun ξ => exp (D ξ)‖ ≤ 2 * η * bound f (K + 2) := by
  rw [smear, smear, ← integral_sub (W.integrable_exp (K := K + η) c' (fun ξ => by grw [norm_le_insert' _ (D ξ), h, k, add_mul]) _) (W.integrable_exp c h _)]
  simp only [← mul_sub]
  refine W.norm_le (E := ℂ) fun ξ => ?_
  have := growth_pos ξ; have := (abs_nonneg _).trans l
  have a : ‖exp (D' ξ - D ξ) - 1‖ ≤ η * Real.exp (2 * growth ξ) := by
    refine le_trans (by simp) ((Complex.norm_exp_sub_sum_le_norm_mul_exp (D' ξ - D ξ) 1).trans ?_)
    grw [pow_one, k, two_mul, Real.exp_add, ← mul_assoc]; gcongr
    exacts [growth_le ξ, by nlinarith [k ξ]]
  have b : ‖expMulI₂ (ξ * x') - expMulI₂ (ξ * x)‖ ≤ η * Real.exp (2 * growth ξ) := by grw [norm_wave_sub_wave_le₂, ← mul_sub, abs_mul, l, ← le_exp_growth]; linarith
  rw [show expMulI₂ (ξ * x') * exp (D' ξ) - expMulI₂ (ξ * x) * exp (D ξ) = (expMulI₂ (ξ * x') * (exp (D' ξ - D ξ) - 1) + (expMulI₂ (ξ * x') - expMulI₂ (ξ * x))) * exp (D ξ) by
    rw [Complex.exp_sub]; field_simp; ring]
  grw [norm_mul, norm_add_le, norm_mul, norm_expMulI₂, a, b, Complex.norm_exp_le_exp_norm, h, add_mul K, Real.exp_add]; linarith

omit W in
theorem hat_eq : hat f = fun x => 𝓕 (fun ξ => (f ξ : ℂ)) (x / -(2 * π)) := by
  ext x; rw [Real.fourier_real_eq_integral_exp_smul, hat]
  congr 1; ext ξ; rw [smul_eq_mul, mul_comm, expMulI₂]; congr 4; field_simp

theorem smooth : ContDiff ℝ ∞ (hat f) := by
  have := W.continuous
  rw [hat_eq]
  refine (Real.contDiff_fourier fun n _ => (W.moment n).mono' (by fun_prop) (.of_forall fun ξ => ?_)).comp (by fun_prop)
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_abs]; rw [mul_comm]; gcongr; simp

theorem compact : HasCompactSupport (hat f) := .intro (isCompact_closedBall 0 (4 * w)) fun x n => W.zero x (le_of_lt (by simpa using n))

theorem inversion (ξ : ℝ) : ∫ y, hat f y * expMulI₂ (-(ξ * y)) = 2 * π * f ξ := by
  have n : -(2 * π) ≠ 0 := by simp
  have i := W.smooth.continuous.integrable_of_hasCompactSupport (μ := volume) W.compact
  rw [hat_eq, integrable_comp_div_iff _ n] at i
  have e := Integrable.fourierInv_fourier_eq (f := fun ξ => (f ξ : ℂ)) W.integrable.ofReal i (v := ξ) (by have := W.continuous; fun_prop)
  have s := Measure.integral_comp_div (fun v => exp ((-2 * π * v * -ξ : ℝ) * I) • 𝓕 (fun ξ => (f ξ : ℂ)) v) (-(2 * π))
  rw [← Real.fourier_real_eq_integral_exp_smul, ← Real.fourierInv_eq_fourier_neg, e] at s
  convert s using 1
  · rw [hat_eq]; congr 1; ext y; rw [smul_eq_mul, mul_comm, expMulI₂]; congr 4; field_simp
  · simp [abs_of_pos Real.pi_pos]

end Window

variable {F : Type} [Field F] [NumberField F] {S : Finset (Place F)} {Q : ℝ} {𝔫 : Ideal (𝓞 F)}

def cutoff (f : ℝ → ℝ) (x Q : ℝ) (q : Place F → ℕ → ℂ) (𝔫 : Ideal (𝓞 F)) : ℂ := coeffs q 𝔫 * hat f (x - Real.log 𝔫.absNorm / Real.log Q)

namespace Window

variable (W : Window w f) (o : 1 < Q)
include W o

theorem hat_zero {y : ℝ} (l : x + 4 * w ≤ y) (n : Q ^ y ≤ 𝔫.absNorm) : hat f (x - Real.log 𝔫.absNorm / Real.log Q) = 0 := by
  have : y ≤ Real.log 𝔫.absNorm / Real.log Q := by rw [le_div_iff₀ (Real.log_pos o), ← Real.log_rpow (by positivity)]; gcongr
  exact W.zero _ (le_abs.2 (.inr (by linarith)))

theorem hat_term (l : x + 4 * w ≤ 2) (n : 𝔫 ∉ ideals F (Q ^ 2)) (ψ t) : hat f (x - Real.log 𝔫.absNorm / Real.log Q) * term ψ t 𝔫 = 0 := by
  rcases eq_or_ne 𝔫 0 with rfl | z
  · rw [map_zero (term ψ t), mul_zero]
  · rw [W.hat_zero o l (le_of_not_ge fun h => n (mem_ideals.2 ⟨z, by simpa using h⟩)), zero_mul]

theorem poly_exp (l : x + 4 * w ≤ 2) (q) (ψ : Hecke F) (t) :
    poly (Q ^ 2) (cutoff f x Q q) ψ t = exp (logSum (Q ^ 2) q ψ t) * smear f x fun ξ => exp (process Q q ψ t ξ) := by
  obtain ⟨c, e, s⟩ := exists_series (Q ^ 2) q
  have : Countable (Ideal (𝓞 F)) := Set.countable_univ_iff.1 <|
    (Set.countable_iUnion fun n : ℕ => (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 F) n).countable).mono fun 𝔫 _ => Set.mem_iUnion.2 ⟨𝔫.absNorm, by simp⟩
  have h := hasSum_integral_of_summable_integral_norm
    (fun 𝔫 => (integrable_mul_additiveCharacter (f := (f ·)) W.integrable.ofReal (x - Real.log 𝔫.absNorm / Real.log Q)).const_mul (c 𝔫 * term ψ t 𝔫))
    (by simpa [integral_const_mul] using (s ψ t).summable.norm.mul_right (∫ ξ, |f ξ|))
  simp only [integral_const_mul, ← hat.eq_1] at h
  convert (hasSum_sum_of_ne_finset_zero (s := ideals F (Q ^ 2)) fun 𝔫 n => ?_).unique h using 1
  · rw [poly_eq]; exact sum_congr rfl fun 𝔫 m => by rw [e 𝔫 m, cutoff]; ring
  · rw [smear, ← integral_const_mul]; congr 1; ext ξ
    convert ((s ψ (t + ξ / Real.log Q)).mul_left (f ξ * expMulI₂ (ξ * x))).tsum_eq.symm using 1
    · rw [process, Complex.exp_sub]; field_simp
    · congr 1; ext 𝔫; rw [term_add, sub_eq_add_neg, mul_add, expMulI_add₂]; ring_nf
  · rw [mul_right_comm, mul_assoc, W.hat_term o l n, mul_zero]

theorem poly_L [HasFormula F] (l : x + 4 * w ≤ 2) (A : Series S) {ψ : Hecke F} (p : ψ.Primitive) (t) :
    poly (Q ^ 2) (cutoff f x Q (sums A)) ψ t = smear f x fun ξ => A.L ψ (1 / 2 + (t + ξ / Real.log Q : ℝ) * I) := by
  have L := Real.log_pos o
  convert (HasFormula.out A (W := fun y => hat f (x - y / Real.log Q)) t p (W.smooth.comp (by fun_prop))
    (W.compact.comp_homeomorph ((Homeomorph.mulRight₀ _ (inv_ne_zero L.ne')).trans (.subLeft x)))).2 using 1
  · rw [Series.block, tsum_eq_sum (s := ideals F (Q ^ 2)), coeff_eq_coeffs]; rfl
    intro 𝔫 n; rw [mul_div_assoc, mul_assoc]; exact mul_eq_zero_of_right _ (W.hat_term o l n ψ t)
  generalize Real.log Q = a at L
  have e (ξ) : transform (fun y => hat f (x - y / a)) ξ = a * (f (ξ * a) * expMulI₂ (ξ * a * x)) := by
    have s := Measure.integral_comp_div (fun y => hat f (x - y) * expMulI₂ (-(ξ * a * (x - y))) * expMulI₂ (ξ * a * x)) a
    conv_rhs at s => rw [integral_mul_const, integral_sub_left_eq_self fun y => hat f y * expMulI₂ (-(ξ * a * y)), W.inversion, abs_of_pos L, Complex.real_smul]
    rw [transform, inv_mul_eq_iff_eq_mul₀ (by simp)]
    convert s using 1
    · congr 1; ext y; rw [mul_assoc (hat ..), ← expMulI_add₂, expMulI₂, ← Complex.ofReal_mul]; congr 4; field_simp; ring
    · ring
  have s := Measure.integral_comp_div (fun ξ => f (ξ * a) * (expMulI₂ (ξ * a * x) * A.L ψ (1 / 2 + (t + ξ : ℝ) * I))) a
  simp only [div_mul_cancel₀ _ L.ne', abs_of_pos L] at s
  rw [smear, s]; simp only [e, mul_assoc, integral_const_mul, Complex.real_smul]

end SteinbergRankThree.Analysis.Blocks.Window
