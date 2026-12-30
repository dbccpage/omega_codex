import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.StrongApproximation
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.HoweMoore.Main

namespace SteinbergRankThree.Howe

open Filter Topology MeasureTheory Γ
open scoped MatrixGroups

variable [Datum]

theorem mixing_split {K : Type} [NontriviallyNormedField K] [ProperSpace K] (s : Split K) : Mixing ((cocompact _).comap fun a => s.slAt a.1) :=
  mixing (s.sl.prod 1) (s.continuous_sl.prodMk continuous_const) (fun g m => Prod.ext (s.conj_sl g.1 m) (by simp)) (by simpa using s.denseRange)

theorem mixing_lam : Mixing ((cocompact _).comap Prod.snd) :=
  mixing (.inr ..) (.prodMk_right 1) (fun g m => Prod.ext (by simp) rfl) <|
    (denseRange_toG.prodMap denseRange_id).mono (Set.range_subset_iff.2 fun p => ⟨(p.1, (toSL p.1)⁻¹ * p.2), by simp [Prod.map]⟩)

variable {l : Filter G} (h : Mixing (l.map (·, 1))) {f : AllPlacesGroup₂ → ℝ} {C : ℝ} (p : Periodic f) (b : Bdd C f)
  (k : ∀ᶠ s in 𝓝 1, ∀ x, f (x * (1, s)) = f x) {ψ : G → ℝ} (i : Integrable ψ)
include h p b k i

theorem pointwise (x) : Tendsto (fun a => ∫ g, f (x * (g * a, 1)) * ψ g) l (𝓝 ((∫ x, f x ∂prob) * ∫ g, ψ g)) := by
  obtain ⟨V, n, sub, c⟩ := local_compact_nhds k
  obtain ⟨χ, j, one, z⟩ : ∃ χ : SL(3, ℚ_[ℓ]) → ℝ, Integrable χ ∧ ∫ s, χ s = 1 ∧ ∀ s ∉ V, χ s = 0 := by
    refine ⟨V.indicator fun _ => (volume.real V)⁻¹, (integrable_indicator_iff c.measurableSet).2 (integrableOn_const c.measure_ne_top), ?_, by simp +contextual⟩
    rw [integral_indicator_const _ c.measurableSet]
    exact mul_inv_cancel₀ (ENNReal.toReal_pos (Measure.measure_pos_of_mem_nhds _ n).ne' c.measure_ne_top).ne'
  have o : Integrable fun y : AllPlacesGroup₂ => ψ y.1 * χ y.2 := i.mul_prod j
  have e (φ : G → ℝ) : ∫ y : AllPlacesGroup₂, φ (x⁻¹ * y).1 * χ (x⁻¹ * y).2 = ∫ g, φ g := by
    rw [integral_mul_left_eq_self fun y : AllPlacesGroup₂ => φ y.1 * χ y.2, Measure.volume_eq_prod, integral_prod_mul, one, mul_one]
  have := h f _ p b.meas ⟨C, b.le⟩ (o.comp_mul_left x⁻¹)
  rw [e, tendsto_map'_iff] at this
  refine this.congr fun a => (integral_congr_ae (ae_of_all _ fun y => ?_)).trans (e _)
  by_cases m : (x⁻¹ * y).2 ∈ V
  · simp only [← sub m (x * _), ← mul_assoc]
    congr 3
    exact Prod.ext (by simp [mul_assoc]) (by simp)
  · simp only [z _ m, mul_zero]

theorem uniform : TendstoUniformly (fun a x => ∫ g, f (x * (g * a, 1)) * ψ g) (fun _ => (∫ x, f x ∂prob) * ∫ g, ψ g) l := by
  have : TendstoLocallyUniformly (fun a x => ∫ g, f (x * (g * a, 1)) * ψ g) (fun _ => (∫ x, f x ∂prob) * ∫ g, ψ g) l := by
    refine Metric.tendstoLocallyUniformly_iff.2 fun ε pos x => ?_
    have n := (eventually_convolution i C x.1 (half_pos pos)).prod_nhds (((continuous_const_mul x.2⁻¹).tendsto' x.2 1 (by simp)).eventually k)
    refine ⟨_, n, (Metric.tendsto_nhds.1 (pointwise h p b k i x) _ (half_pos pos)).mono fun a u y ⟨v, w⟩ => ?_⟩
    have e g : f (g, y.2) = f (g, x.2) := by simpa using w (g, x.2)
    specialize v _ (b.comp (g := fun g => (g * a, x.2)) (by fun_prop))
    simp only [Prod.mul_def, mul_one, e, mul_assoc] at u v ⊢
    exact (dist_triangle ..).trans_lt ((add_lt_add ((dist_comm ..).trans_lt u) ((dist_comm ..).trans_lt v)).trans_eq (add_halves ε))
  replace := Metric.tendstoUniformlyOn_iff.1 (tendstoLocallyUniformly_iff_forall_isCompact.1 this _ domain_spec.2.1)
  refine Metric.tendstoUniformly_iff.2 fun ε pos => (this ε pos).mono fun a u x => ?_
  obtain ⟨γ, m, -⟩ := domain_spec.2.2 x
  simpa only [mul_assoc, p γ] using u _ (subset_closure m)

end SteinbergRankThree.Howe
