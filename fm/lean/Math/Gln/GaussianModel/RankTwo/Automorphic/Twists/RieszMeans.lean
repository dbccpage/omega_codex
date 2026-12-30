import Gln.GaussianModel.RankTwo.Automorphic.Twists.MellinIntegrals
import Gln.GaussianModel.RankTwo.Automorphic.Twists.StripGrowth
import Gln.GaussianModel.RankTwo.Automorphic.Ideals.Basic

noncomputable section
namespace Automorphic.Twists
open Complex Set MeasureTheory GaussianFoundations.HeckeCharacters₂ NumberField
open scoped Real ContDiff
variable {f g L : ℂ → ℂ} {a b σ B : ℝ}

theorem bump_eq_zero {x : ℝ} (h : 1 ≤ |x|) : bump x = 0 := expNegInvGlue.zero_of_nonpos (by simpa)

theorem bump_le (x : ℝ) : |bump x| ≤ 1 := by
  rw [bump, abs_of_nonneg (expNegInvGlue.nonneg _), expNegInvGlue]
  split_ifs with h
  exacts [zero_le_one, Real.exp_le_one_iff.2 (neg_nonpos.2 (inv_nonneg.2 (not_le.1 h).le))]

theorem bump_smooth : ContDiff ℝ ∞ fun x => (bump x : ℂ) := ofRealCLM.contDiff.comp (expNegInvGlue.contDiff.comp (by fun_prop))

theorem bump_compact : HasCompactSupport fun x => (bump x : ℂ) := .intro (isCompact_closedBall 0 1) fun x h => by
  rw [bump_eq_zero (le_of_lt (by simpa using h)), ofReal_zero]

def smear (f : ℂ → ℂ) : ℝ → ℝ → ℂ := vert fun s => f s * lap (bump ·) s

theorem Slow.thin (h : Slow f a b) (l : -1 ≤ a) (u : b ≤ 1) : Thin (fun s => f s * lap (bump ·) s) a b := by
  obtain ⟨d, M, _, k, h⟩ := h
  obtain ⟨C, _, e⟩ := lap_le bump_smooth bump_compact (k + 2)
  refine ⟨d.mul (differentiable_lap (fast bump_smooth.continuous bump_compact)).differentiableOn, M * C, 0, fun s m _ => ?_⟩
  grw [norm_mul, h s m, e s (abs_le.2 (Icc_subset_Icc l u m)), Real.rpow_le_rpow_of_exponent_le (z := 2) (by simp) (by norm_num), Real.rpow_two, pow_add]
  field_simp; rfl

theorem Slow.shift (h : Slow f a b) (l : -1 ≤ a) (le : a ≤ b) (u : b ≤ 1) (y) : smear f a y = smear f b y := (h.thin l u).shift le y

theorem Slow.smear_sub (h : Slow f σ σ) (k : Slow g σ σ) (l : -1 ≤ σ) (u : σ ≤ 1) (y) : smear (fun s => f s - g s) σ y = smear f σ y - smear g σ y := by
  simp only [smear, vert, sub_mul, mul_sub, ← sub_div]
  rw [integral_sub (integrable_vert (f := fun s => f s * lap _ s) ((h.thin l u).integrable (by simp)) y)
    (integrable_vert (f := fun s => g s * lap _ s) ((k.thin l u).integrable (by simp)) y)]

theorem hasSum_smear {ι} [Countable ι] {c : ι → ℂ} {x : ι → ℝ} (l : -1 ≤ σ) (u : σ ≤ 1) (h : ∀ w : ℂ, w.re = σ → HasSum (fun n => c n * exp (-w * x n)) (f w)) (y) :
    HasSum (fun n => c n * bump (y - x n)) (smear f σ y) := by
  have i := (Slow.thin (f := fun _ => 1) ⟨by fun_prop, 1, by simp, 0, by simp⟩ l u).integrable (σ := σ) (by simp)
  simp only [one_mul] at i
  refine (hasSum_line h i y).congr_fun fun n => ?_
  rw [vert_lap bump_smooth.continuous ((fast bump_smooth.continuous bump_compact).exp_mul' σ).integrable i, bump, bump, neg_sq]

theorem smear_sum {ι} (S : Finset ι) (c : ι → ℂ) (x : ι → ℝ) (y) : smear (fun w => ∑ n ∈ S, c n * exp (-w * x n)) 0 y = ∑ n ∈ S, c n * bump (y - x n) :=
  (hasSum_smear (ι := S) (by simp) (by simp) (fun w _ => S.hasSum fun n => c n * exp (-w * x n)) y).unique (S.hasSum fun n => c n * bump (y - x n))

theorem smear_sq_le (A : ℕ) : ∃ C ≥ 0, ∀ (f : ℂ → ℂ) (σ y : ℝ) (p : ℝ → ℝ), |σ| ≤ 1 → Integrable (fun t => p t ^ 2 * (1 + t ^ 2)⁻¹) →
    (∀ t : ℝ, rexp (σ * y) * ‖f (σ + t * I)‖ ≤ p t * (1 + |t|) ^ A) → ‖smear f σ y‖ ^ 2 ≤ C * ∫ t, p t ^ 2 * (1 + t ^ 2)⁻¹ := by
  obtain ⟨C, _, e⟩ := lap_le bump_smooth bump_compact (A + 2)
  refine ⟨4 * C ^ 2, by positivity, fun f σ y p m i h => ?_⟩
  set X := ‖∫ t : ℝ, exp ((σ + t * I) * y) * (f (σ + t * I) * lap (bump ·) (σ + t * I))‖
  have x : ‖smear f σ y‖ ≤ X := (norm_div ..).trans_le (div_le_self (norm_nonneg _) (by simp [abs_of_pos Real.pi_pos]; linarith [Real.two_le_pi]))
  have j := integrable_inv_one_add_sq.const_mul (X ^ 2 / 8)
  have := norm_integral_le_of_norm_le (f := fun t : ℝ => X • (exp ((σ + t * I) * y) * (f (σ + t * I) * lap (bump ·) (σ + t * I))))
    (j.add (i.const_mul (2 * C ^ 2))) (.of_forall fun t => ?_)
  · rw [integral_add' j (i.const_mul _), integral_smul, norm_smul, norm_norm, integral_const_mul, integral_const_mul, integral_univ_inv_one_add_sq] at this
    grw [x]; nlinarith [Real.pi_le_four, sq_nonneg X]
  have : 0 ≤ p t := nonneg_of_mul_nonneg_left ((h t).trans' (by positivity)) (by positivity)
  calc _ = X * (rexp (σ * y) * ‖f (σ + t * I)‖ * ‖lap (bump ·) (σ + t * I)‖) := by simp [norm_exp, X, mul_assoc]
    _ ≤ X * C * p t * ((1 + |t|) ^ 2)⁻¹ := by grw [h, e _ (by simpa)]; simp [pow_add]; field_simp; rfl
    _ ≤ (X ^ 2 / 8 + 2 * C ^ 2 * p t ^ 2) * (1 + t ^ 2)⁻¹ := by gcongr <;> nlinarith [sq_nonneg (X - 4 * C * p t), sq_abs t, abs_nonneg t]
    _ = _ := by simp; ring

variable {F : Type} [Field F] [NumberField F] {𝔫 : Ideal (𝓞 F)}

instance instCountableIdealRingOfIntegers : Countable (Ideal (𝓞 F)) := have : Countable (𝓞 F) := Finsupp.Countable.of_moduleFinite (R := ℤ)
  Function.Surjective.countable (f := fun s : Finset (𝓞 F) => Ideal.span s) IsNoetherian.noetherian

theorem div_cpow (h : 𝔫 ≠ ⊥) (z s : ℂ) : z / (𝔫.absNorm : ℂ) ^ s = z * exp (-s * Real.log 𝔫.absNorm) := by
  rw [cpow_def_of_ne_zero (by simpa [Ideal.absNorm_eq_zero_iff]), natCast_log, neg_mul, exp_neg, mul_comm s, div_eq_mul_inv]

def Sums (b : Ideal (𝓞 F) → ℂ) (L : ℂ → ℂ) : Prop := ∀ s : ℂ, 1 < s.re → HasSum (fun 𝔫 => b 𝔫 / (𝔫.absNorm : ℂ) ^ s) (L s)

theorem Sums.add {b : Ideal (𝓞 F) → ℂ} (h : Sums b L) {s w : ℂ} (p : 0 < s.re) (l : 1 < (s + w).re) :
    HasSum (fun 𝔫 => b 𝔫 / (𝔫.absNorm : ℂ) ^ s * exp (-w * Real.log 𝔫.absNorm)) (L (s + w)) := (h _ l).congr_fun fun 𝔫 => by
  by_cases z : 𝔫 = ⊥
  · simp [z, ne_zero_of_re_pos p, ne_zero_of_one_lt_re l]
  rw [div_cpow z, div_cpow z, mul_assoc, ← exp_add]; ring_nf

def short (b : Ideal (𝓞 F) → ℂ) (y : ℝ) (s : ℂ) : ℂ := ∑ 𝔫 ∈ ideals F (rexp y), (1 - 𝔫.absNorm / rexp y : ℝ) * b 𝔫 / (𝔫.absNorm : ℂ) ^ s

variable (F) in
theorem short_near : ∃ C ≥ 0, ∀ (b : Ideal (𝓞 F) → ℂ) L (s : ℂ) (M y : ℝ), Sums b L → 0 < s.re → 0 ≤ y → DifferentiableOn ℂ (fun w => L (s + w)) (re ⁻¹' Icc (-(1 / 16)) 1) →
    (∀ w : ℂ, w.re ∈ Icc (-(1 / 16)) 1 → ‖L (s + w)‖ ≤ M * √(1 + |w.im|)) → ‖L s - short b y s‖ ≤ C * (M * rexp (-(1 / 16) * y)) := by
  obtain ⟨C, _, res⟩ := riesz_residue
  refine ⟨1 + C, by positivity, fun b L s M y h p y₀ d le => ?_⟩
  have e := hasSum_line (fun w (r : w.re = 1) => h.add p (by simpa [r])) integrable_riesz y
  replace res := res _ M y d le
  rw [e.unique (hasSum_sum_of_ne_finset_zero (s := ideals F (rexp y)) fun 𝔫 m => ?_), show ∑ 𝔫 ∈ ideals F (rexp y), _ = short b y s from
    Finset.sum_congr rfl fun 𝔫 m => ?_, vert_riesz, max_eq_left y₀, add_zero] at res
  · have : ‖L s * rexp (-y)‖ ≤ M * rexp (-(1 / 16) * y) := norm_mul_le_of_le (by simpa using le 0) (by rw [norm_real]; simp; linarith)
    convert norm_sub_le_of_le this res using 2 <;> push_cast <;> ring
  · obtain ⟨z, m⟩ := mem_ideals.1 m
    rw [vert_riesz, max_eq_left (sub_nonneg.2 ((Real.log_le_iff_le_exp (absNorm_pos z)).2 m)), neg_sub, Real.exp_sub, Real.exp_log (absNorm_pos z)]; ring
  by_cases z : 𝔫 = ⊥
  · simp [z, ne_zero_of_re_pos p]
  rw [mem_ideals, and_iff_right z, ← Real.log_le_iff_le_exp (absNorm_pos z)] at m
  simp [vert_riesz, (not_le.1 m).le]

theorem term_eq (a : Ideal (𝓞 F) → ℂ) (B T x : ℝ) (𝔫) : term a B T x 𝔫 = a 𝔫 / (𝔫.absNorm : ℂ) ^ (1 / 2 + T * I) * bump (B * (x - Real.log 𝔫.absNorm)) := by
  by_cases z : 𝔫 = ⊥
  · simp [z, term, ne_zero_of_re_pos (s := 2⁻¹ + T * I) (by simp)]
  rw [term, div_cpow z, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (absNorm_pos z), ofReal_exp, div_eq_mul_inv, ← exp_neg, mul_assoc (a 𝔫), ← exp_add]
  push_cast; ring_nf

theorem term_eq_zero {x : ℝ} (one : 1 ≤ B) (m : 𝔫 ∉ ideals F (rexp (x + 1))) (a T) : term a B T x 𝔫 = 0 := by
  by_cases z : 𝔫 = ⊥
  · simp [z, term]
  rw [mem_ideals, and_iff_right z, ← Real.log_le_iff_le_exp (absNorm_pos z)] at m
  rw [term, bump_eq_zero (le_abs.2 (.inr (by nlinarith))), ofReal_zero, mul_zero]

theorem hasSum_term_mul_hecke (one : 1 ≤ B) (a T) (ψ : Hecke F) (x) : HasSum (fun 𝔫 => term a B T x 𝔫 * ψ.χ 𝔫) (twistedIdealSum a B T ψ x) :=
  hasSum_sum_of_ne_finset_zero fun 𝔫 m => by rw [term_eq_zero one m, zero_mul]

theorem Sums.twistedIdealSum_eq {a} {ψ : Hecke F} (h : Sums (fun 𝔫 => a 𝔫 * ψ.χ 𝔫) L) (one : 1 ≤ B) (T x : ℝ) :
    twistedIdealSum a B T ψ x = smear (fun w => L (1 / 2 + T * I + B * w)) B⁻¹ (B * x) := by
  have p := one_pos.trans_le one
  refine (hasSum_term_mul_hecke one ..).unique ((hasSum_smear (c := fun 𝔫 => a 𝔫 * ψ.χ 𝔫 / (𝔫.absNorm : ℂ) ^ (1 / 2 + T * I)) (x := fun 𝔫 => B * Real.log 𝔫.absNorm)
    (by linarith [inv_pos.2 p]) (inv_le_one_of_one_le₀ one) (fun w r => ?_) _).congr_fun fun 𝔫 => by rw [term_eq, mul_sub]; ring)
  exact (h.add (by simp) (by simp [r, p.ne'])).congr_fun fun 𝔫 => by push_cast; ring_nf

end Automorphic.Twists
