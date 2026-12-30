import Gln.GaussianModel.RankTwo.Congruence.Defs
import Gln.GaussianModel.RankTwo.Congruence.Fibre.GaussFibre.HullPreservation.FarDimensions

noncomputable section
namespace RankTwoForms.Congruence.Fibre.Choice
open GaussianFoundations Component Heights.Complete Filter Topology MeasureTheory RankTwoForms.Congruence.Fibre.Keeps
variable {φ : Lattices.Lat → ℝ} (𝒦 : Kinds φ)

abbrev reference : Kinds fun _ => 0 := { 𝒦 with level _ := 0, near k _ := by simp; positivity }

theorem isType_zero : Descent.IsType fun _ => 0 := ⟨measurable_const, .const 0, by simp⟩

theorem tendsto_inv_sq : Tendsto (fun k => 1 / 𝒦.r k ^ 2) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp 𝒦.tendsto_r)

theorem inv_sq_le (k) : 1 / 𝒦.r k ^ 2 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (𝒦.one_le k)) (sq_nonneg _)

variable (small : ∀ Λ, |φ Λ| ≤ 1 / 4)
include small

theorem abs_level_le (k Λ) : |𝒦.level k Λ| ≤ 5 / 4 := by have := 𝒦.near k Λ; have := small Λ; have := inv_sq_le 𝒦 k; grind

theorem valid_kind (k) : (𝒦.kind k).Valid := by
  have r := 𝒦.one_le k
  have n : 0 < 𝒦.n k := by linarith [(𝒦.n_mem k).1]
  have c := 𝒦.le_C k
  refine ⟨by simp only [Kind.far_a]; positivity, by simp only [Kind.far_b]; positivity, fun Λ => ?_, by simp only [Kind.far_k]; positivity⟩
  show 0 ≤ 𝒦.C k * 𝒦.r k - 𝒦.n k - 𝒦.r k * 𝒦.level k Λ
  nlinarith [(abs_le.1 (abs_level_le 𝒦 small k Λ)).2, (𝒦.n_mem k).2]

variable (type : Descent.IsType φ)
include type

theorem isFar {k} (l : 2 * 𝒦.C k ≤ 𝒦.r k) : IsFar (𝒦.r k) (𝒦.C k) (𝒦.n k) (𝒦.level k) := by
  refine ⟨l, 𝒦.n_mem k, fun Λ => by linarith [abs_level_le 𝒦 small k Λ, 𝒦.le_C k], ?_⟩
  simpa [integral_sub (𝒦.level k).integrable (type.bdd.integrable type.measurable.aestronglyMeasurable), type.mean] using
    norm_integral_le_of_norm_le_const (μ := volume) (f := fun Λ => 𝒦.level k Λ - φ Λ) (.of_forall (𝒦.near k))

theorem integral_sq_le (k) : ∫ Λ, 𝒦.level k Λ ^ 2 ≤ min (∫ Λ, φ Λ ^ 2) (1 / 16) + 2 * (1 / 𝒦.r k ^ 2) := by
  have i : Integrable fun Λ => φ Λ ^ 2 := (type.bdd.pow 2).integrable (type.measurable.pow_const 2).aestronglyMeasurable
  rw [min_eq_left ((integral_mono i (integrable_const (1 / 16)) fun Λ => by nlinarith [abs_le.1 (small Λ)]).trans (by simp))]
  refine (integral_mono ((𝒦.level k).integrable_comp (· ^ 2)) (i.add (integrable_const (2 * (1 / 𝒦.r k ^ 2)))) fun Λ => ?_).trans
    (by simp [integral_add i (integrable_const _)])
  have : |𝒦.level k Λ + φ Λ| ≤ 2 := by linarith [abs_add_le (𝒦.level k Λ) (φ Λ), small Λ, abs_level_le 𝒦 small k Λ]
  have := (le_abs_self _).trans ((abs_mul ..).trans_le (mul_le_mul this (𝒦.near k Λ) (abs_nonneg _) zero_le_two))
  dsimp only [Pi.add_apply]; linarith

end RankTwoForms.Congruence.Fibre.Choice
