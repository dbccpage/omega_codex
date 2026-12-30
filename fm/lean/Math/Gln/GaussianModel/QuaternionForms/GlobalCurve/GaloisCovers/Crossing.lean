import Gln.GaussianModel.Foundations.Motives.Crossings.Equidistribution

namespace QuaternionForms.Global.World
open GaussianFoundations MeasureTheory Filter Topology

theorem crosses_ne_zero {Z : GaussianFoundations.Flow} {𝓔 : GaussianFoundations.Zeros.Energy Z} {κ} (h : 𝓔.Crosses κ) : κ {1}ᶜ ≠ 0 := fun z => by
  obtain rfl : κ = 0 := Measure.measure_univ_eq_zero.1 (Set.union_compl_self {(1 : Z)} ▸ measure_union_null h.one z)
  obtain ⟨A, f, c, p, -⟩ := 𝓔.bump univ_mem
  have o := 𝓔.profile f
  have t := (GaussianFoundations.Crossings.tendsto_integral_shift_corr h ⟨f, c⟩ ⟨f, c⟩).comp (f := Z.real) (x := atTop) (by simpa [Function.comp_def] using! tendsto_id (α := ℝ))
  refine (mul_pos (c.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := volume) o.compact o.nonneg p.ne')
    ((Z.continuous_exp.mul c).integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := volume) (x := 1) o.compact.mul_left
      (fun σ => mul_nonneg (Z.exp_pos σ).le (o.nonneg σ)) (by simpa using p.ne'))).ne' (tendsto_nhds_unique t (by simp [Function.comp_def]))

end QuaternionForms.Global.World
