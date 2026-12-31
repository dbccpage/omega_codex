import Gln.GaussianModel.RankTwo.Automorphic.RankinSelberg.Pole.Convergence

noncomputable section
namespace Automorphic
open NumberField Filter Topology Known
open Complex (I exp)
variable {F : Type} [Field F] [NumberField F] {f : Eigenform F} {S : Finset (Place F)} {s : ℂ}

namespace Pole

theorem exists_power {α β : ℂ} (h : ‖α * β‖ = 1) : ∃ k : ℕ+, (k : ℕ) ≤ 2 ∧ 1 ≤ ‖α ^ (k : ℕ) + β ^ (k : ℕ)‖ := by
  by_contra! n
  have ⟨a, b⟩ : ‖α ^ 1 + β ^ 1‖ < 1 ∧ ‖α ^ 2 + β ^ 2‖ < 1 := ⟨n 1 (by simp), n 2 le_rfl⟩
  have : ‖2 * (α * β)‖ ≤ ‖(α ^ 1 + β ^ 1) ^ 2 - (α ^ 2 + β ^ 2)‖ := (congrArg _ (by ring)).le
  grw [norm_mul, h, norm_sub_le, norm_pow, a.le, Complex.norm_two] at this
  linarith

theorem differentiable_dslope {R : ℂ → ℂ} (d : Differentiable ℂ R) (z) : Differentiable ℂ (dslope R z) :=
  differentiableOn_univ.1 ((Complex.differentiableOn_dslope univ_mem).2 d.differentiableOn)

theorem mertens {c : ℝ} {n : ℕ} (p : 0 ≤ c) (z : n ≠ 0) (σ t : ℝ) :
    0 ≤ ((3 : ℕ) * (c / (n : ℂ) ^ (σ : ℂ)) + (4 : ℕ) * (c / (n : ℂ) ^ (σ + t * I)) + c / (n : ℂ) ^ (σ + t * I + t * I)).re := by
  have u : Complex.normSq ((n : ℂ) ^ (t * I))⁻¹ = 1 := by simp [Complex.normSq_eq_norm_sq, Complex.norm_natCast_cpow_of_pos z.bot_lt]
  have e : c / (n : ℂ) ^ (σ : ℂ) = (c / n ^ σ : ℝ) := by simp [Complex.ofReal_cpow]
  have q : 0 ≤ c / n ^ σ := by positivity
  simp only [Complex.cpow_add _ _ (Nat.cast_ne_zero.2 z), ← div_div, e, div_eq_mul_inv _ ((n : ℂ) ^ (t * I))]
  generalize ((n : ℂ) ^ (t * I))⁻¹ = w, c / n ^ σ = r at u q
  simp [Complex.normSq_apply] at u ⊢
  linear_combination 2 * mul_nonneg q (sq_nonneg (w.re + 1)) + r * u

end Pole

namespace Quartic
open Pole
variable (Q : Quartic f S) (h : ∀ v ∉ S, ¬v.asIdeal ∣ f.level)
include h

theorem exp_eq (l : 1 < s.re) : exp (∑' x, logTerm f 1 S s x) = Q.R 1 s / (s * (s - 1)) := by simpa using (Q.eq_exp h 1 l).symm

theorem pole : Q.R 1 1 ≠ 0 := fun z => by
  have := summable_logTerm (f := f) (S := S) (a := 0) (s := (1 / 4 : ℝ)) le_rfl
    ((differentiable_dslope (Q.entire 1) 1).differentiableOn.fun_div differentiableOn_id fun _ => Complex.ne_zero_of_re_pos) (fun s l => ?_) (by simp)
  swap
  · rw [zero_add] at l
    refine ⟨_, (Q.summable h l).hasSum, ?_⟩
    rw [Q.exp_eq h l, dslope_of_ne _ (ne_of_apply_ne Complex.re l.ne'), slope_def_field, z, sub_zero, div_div, mul_comm]; rfl
  rw [logTerm_ofReal, Complex.summable_ofReal] at this
  choose k l o using fun v : {v // v ∉ S} => exists_power (norm_det f (h v v.2))
  replace := this.comp_injective (i := fun v => (v, k v)) fun _ _ => congrArg Prod.fst
  refine Opposite.not_summable_weight (S.summable_compl_iff.1 ((this.mul_left 4).of_nonneg_of_le (fun _ => (weight_pos _).le) fun v => ?_))
  have p := pnorm_pos v.1
  have := (k v).pos
  simp only [Function.comp, logCoeff, sym_one]
  grw [← o, pow_le_pow_right₀ (Real.one_le_rpow (x := pnorm v.1) (z := 1 / 4) (mod_cast (one_lt_pnorm _).le) (by simp)) (l v),
    l v, Real.log_le_rpow_div p.le one_half_pos, div_right_comm, ← Real.rpow_sub_one p.ne', ← Real.rpow_mul_natCast p.le]
  norm_num [Real.rpow_neg p.le]; exact le_of_eq (by ring)

theorem ne_zero (e : s.re = 1) : Q.R 1 s ≠ 0 := fun z => by
  obtain ⟨t, rfl⟩ : ∃ t : ℝ, s = 1 + t * I := ⟨s.im, by simp [Complex.ext_iff, e]⟩
  have n : t ≠ 0 := fun e => Q.pole h (by simpa [e] using z)
  have a := (Q.entire 1).continuous
  have b := (differentiable_dslope (Q.entire 1) (1 + t * I)).continuous
  have c : ContinuousAt (fun σ : ℝ => ‖(σ - 1) * (Q.R 1 σ / σ) ^ 3 * (dslope (Q.R 1) (1 + t * I) (σ + t * I) / ((σ + t * I) * (σ + t * I - 1))) ^ 4 *
      (Q.R 1 (σ + t * I + t * I) / ((σ + t * I + t * I) * (σ + t * I + t * I - 1)))‖) 1 := by
    fun_prop (disch := first | apply mul_ne_zero <;> simp [Complex.ext_iff, n] | simp)
  refine (ge_of_tendsto (b := 1) (c.continuousWithinAt (s := .Ioi 1)) (eventually_nhdsWithin_of_forall fun σ (l : 1 < σ) => ?_)).not_gt (by simp)
  have k (s : ℂ) (e : s.re = σ := by simp) := (Q.summable h (e ▸ l)).hasSum
  have := Real.one_le_exp ((Complex.hasSum_re ((((k σ).mul_left ((3 : ℕ) : ℂ)).add ((k (σ + t * I)).mul_left ((4 : ℕ) : ℂ))).add (k (σ + t * I + t * I)))).nonneg
    fun x => by simp only [logTerm_eq]; exact mertens (logCoeff_nonneg ..) (pow_ne_zero _ (one_lt_pnorm _).ne_bot) ..)
  rw [← Complex.norm_exp, Complex.exp_add, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_nat_mul, Q.exp_eq h l, Q.exp_eq h (by simpa),
    Q.exp_eq h (by simpa), ← sub_smul_dslope_of_zero z (σ + t * I), add_sub_add_right_eq_sub, smul_eq_mul, mul_div_assoc] at this
  refine this.trans_eq ?_
  have : (σ - 1 : ℂ) ≠ 0 := sub_ne_zero.2 (mod_cast l.ne')
  congr 2; field_simp

end Quartic

end Automorphic
