import Gln.GaussianModel.RankTwo.Automorphic.RankinSelberg.Pole.Nonvanishing
import Gln.GaussianModel.RankTwo.Automorphic.RankinSelberg.Pole.PowerSavingShort

noncomputable section
namespace Automorphic
open NumberField Filter Topology Known
variable {F : Type} [Field F] [NumberField F] {f : Eigenform F} {S : Finset (Place F)}

namespace Quartic
variable (Q : Quartic f S)

theorem slow : Twists.Slow (fun w => Q.R 1 (1 + w)) (-(1 / 16)) 1 := by
  obtain ⟨A, ⟨C, b⟩, two⟩ := ((Q.growth 1 one_pos).and (eventually_ge_atTop 2)).natCast_atTop.exists
  have := Q.entire 1
  refine ⟨by fun_prop, |C| * 2 ^ (Module.finrank ℚ F * (5 * A)), by positivity, Module.finrank ℚ F * (5 * A), fun s m => ?_⟩
  have e : (1 : Hecke F).𝔪.absNorm * archSize (1 : Hecke F) (1 + s).im = (2 + |s.im|) ^ Module.finrank ℚ F := by
    simp [archSize, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  grw [b 1 (1 + s) (by simp; grind), e, show (4 + 1) * (A : ℝ) = (5 * A : ℕ) by norm_num, Real.rpow_natCast, ← pow_mul, mul_assoc, ← mul_pow]
  gcongr
  exacts [le_abs_self C, by linarith [abs_nonneg s.im]]

include Q in
theorem saving (h : ∀ v ∉ S, ¬v.asIdeal ∣ f.level) : ∃ θ < (1 / 2 : ℝ), ∀ v ∉ S, rootSize f v ≤ (pnorm v : ℝ) ^ θ := by
  obtain ⟨δ, m, C, b⟩ := Pole.exists_saving_exp (ι := {v // v ∉ S} × ℕ+) (a := fun x => logCoeff f 1 x.1 x.2 / (pnorm x.1.1 ^ (x.2 : ℕ) : ℕ))
    (x := fun x => Real.log (pnorm x.1.1 ^ (x.2 : ℕ) : ℕ)) (fun _ => div_nonneg (logCoeff_nonneg ..) (by positivity)) Q.slow fun w r => by
      have l : 1 < (1 + w).re := by simp [r]
      refine ⟨_, (Q.summable h l).hasSum.congr_fun fun x => ?_, by rw [Q.exp_eq h l, Twists.riesz]; ring⟩
      have n : ((pnorm x.1.1 ^ (x.2 : ℕ) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ (one_lt_pnorm _).ne_bot)
      rw [logTerm_eq, Complex.cpow_add _ _ n, Complex.cpow_one, Complex.cpow_def_of_ne_zero n, Complex.natCast_log, neg_mul, Complex.exp_neg, mul_comm w]
      push_cast; ring
  refine ⟨(1 - δ) / 2, by linarith [m.1], fun v o => le_of_sq_le_sq ?_ (by positivity)⟩
  have p := pnorm_pos v
  rw [← Real.rpow_mul_natCast p.le, Nat.cast_two, div_mul_cancel₀ _ two_ne_zero]
  refine Pole.rootSize_le_rpow (h v o) (sub_nonneg.2 m.2) fun k => (b (⟨v, o⟩, k) (Real.log_natCast_nonneg _)).trans_eq' ?_
  rw [Real.rpow_pow_comm p.le, Real.rpow_sub (by positivity), Real.rpow_one, Real.rpow_def_of_pos (by positivity), Nat.cast_pow]
  field_simp

end Quartic

variable [HasQuartic]

instance : HasSaving where
  second f _ h := (HasQuartic.out f h).some.moment h
  generic f :=
    have h (v) := mt (mem_primeFactors (v := v) f.level_ne_bot).2
    have ⟨θ, l, k⟩ := (HasQuartic.out f h).some.saving h
    ⟨θ, l, fun v n => max_le_iff.1 (le_of_max_le_right (k v (mt (mem_primeFactors f.level_ne_bot).1 n)))⟩

instance : RankinSelberg where
  out f := (eventually_outside (eventually_not_dvd f.level_ne_bot)).mono fun S h => by
    obtain ⟨Q⟩ := HasQuartic.out f h
    have a (s : ℂ) (l : 0 < s.re) : AnalyticAt ℂ (fun s => Q.R 1 s / s) s := ((Q.entire 1).analyticAt s).div analyticAt_id (Complex.ne_zero_of_re_pos l)
    refine ⟨_, fun s l => (a s l).differentiableWithinAt, fun s e => ⟨a s (e ▸ one_pos), div_ne_zero (Q.ne_zero h e) (Complex.ne_zero_of_re_pos (e ▸ one_pos))⟩,
      fun s l => ⟨Q.summable h l, ?_⟩⟩
    rw [Q.exp_eq h l, ← div_div, mul_div_cancel₀ _ (Complex.ne_zero_of_re_pos (by simpa))]

end Automorphic
