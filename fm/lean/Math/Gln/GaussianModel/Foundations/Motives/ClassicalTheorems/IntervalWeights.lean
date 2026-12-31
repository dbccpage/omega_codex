import Gln.GaussianModel.Foundations.Motives.ClassicalTheorems.Defs
import Gln.GaussianModel.Foundations.Integers.PrimeIntervals

namespace GaussianFoundations.Motives.PrimeWeights
open Filter Topology Set Integers MeasureTheory
variable {L : Lin} [World L] [Sheaves L] [Places L] (D : PrimeDivisors L Nat.Primes)

theorem window_univ (ℓ P : ℝ) : window D ℓ P univ = .ofReal (∑ p ∈ primesIn ℓ P, Real.log p / p) := by
  simp [window_apply, ENNReal.ofReal_sum_of_nonneg fun p _ => (weight_pos p).le]

variable [PrimeWeights]

theorem sum_primesIn : ∃ C > 0, ∀ ℓ ≥ 0, ∀ P, |∑ p ∈ primesIn ℓ P, Real.log p / p - ℓ| ≤ C * Real.exp (-P / 4) :=
  have ⟨C, c, h⟩ := out
  ⟨C, c, fun ℓ l P => by
    simpa using h P (P + ℓ) (primesIn ℓ P) (by linarith) (fun p m => mem_primesIn.2 (Ioo_subset_Ico_self m))
      fun p m => Ico_subset_Icc_self (mem_primesIn.1 m)⟩

theorem window_real : ∃ C > 0, ∀ ℓ ≥ 0, ∀ P, |(window D ℓ P).real univ - ℓ| ≤ C * Real.exp (-P / 4) := by
  simpa only [Measure.real, window_univ, ENNReal.toReal_ofReal (Finset.sum_nonneg fun p _ => (weight_pos p).le)] using sum_primesIn

theorem tendsto_sum {ℓ : ℝ} (l : 0 ≤ ℓ) : Tendsto (fun P => ∑ p ∈ primesIn ℓ P, Real.log p / p) atTop (𝓝 ℓ) := by
  obtain ⟨C, -, h⟩ := sum_primesIn
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (h ℓ l) ?_)
  simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.atBot_div_const four_pos)).const_mul C

theorem tendsto_window {ℓ : ℝ} (l : 0 ≤ ℓ) : Tendsto (fun P => window D ℓ P univ) atTop (𝓝 (.ofReal ℓ)) := by
  simpa only [window_univ] using ENNReal.tendsto_ofReal (tendsto_sum l)

theorem neBot_most : (most D).NeBot := ⟨fun e => by
  have := most_iff.2 (eventually_false_iff_eq_bot.2 e) 1
  simpa using tendsto_nhds_unique (tendsto_window D zero_le_one) (b := 0) (by simpa using this)⟩

end GaussianFoundations.Motives.PrimeWeights
