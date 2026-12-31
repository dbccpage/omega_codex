import Gln.GaussianModel.RankTwo.Arithmetic.Stepanov.Defs
import Gln.GaussianModel.RankTwo.BaseField.Basic

noncomputable section
namespace RankTwoForms.Arithmetic.Stepanov
open GaussianFoundations GaussianFoundations.Places GaussianFoundations.Integers Square Filter Topology MeasureTheory Real

variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} (Q : Square Θ) [Q.Crossings] (σ : ℝ)

instance (p : RayPrime) : IsFiniteMeasure (volume.withDensity fun v => .ofReal (Q.unit (p, v) / (2 * p))) :=
  isFiniteMeasure_withDensity_ofReal ((Crossings.integrable_unit (Q := Q) p).div_const _).2

instance : IsFiniteMeasure (weights Q σ) := by unfold weights; infer_instance

theorem integral_weights {f : PrimePlace L → ℝ} (i : Integrable f (weights Q σ)) :
    ∫ x, f x ∂weights Q σ = ∑ p ∈ primesIn 2 (σ - 2), ∫ v, Q.unit (p, v) / (2 * p) * f (p, v) := by
  rw [weights, integral_finsetSum_measure (integrable_finsetSum_measure.1 i)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [(measurableEmbedding_prodMk_left p).integral_map,
    integral_withDensity_eq_integral_toReal_smul ((Crossings.measurable_unit p).div_const _).ennreal_ofReal (by simp)]
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (div_nonneg (Crossings.unit_nonneg (Q := Q) _) (mul_pos two_pos (prime_pos p)).le)]

theorem tendsto_weights : Tendsto (fun σ => (weights Q σ).real .univ) atTop (𝓝 1) := by
  have := ((Motives.PrimeWeights.tendsto_sum zero_le_two).comp (tendsto_atTop_add_const_right _ (-2) tendsto_id)).div_const 2
  refine (div_self (two_ne_zero (α := ℝ)) ▸ this).congr' ?_
  filter_upwards [(map_sub_atTop_eq (2 : ℝ)).le (eventually_primesIn (Crossings.integral_unit (Q := Q)) 2)] with σ h
  have := integral_weights Q σ (integrable_const 1)
  simp only [integral_const, smul_eq_mul, mul_one, integral_div] at this
  rw [Finset.sum_congr rfl fun p m => by rw [h p m]] at this
  simp [this, Finset.sum_div, div_div, mul_comm, sub_eq_add_neg]

end RankTwoForms.Arithmetic.Stepanov
