import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.HoweMoore.Main

namespace SteinbergForms.Howe

open Filter Topology MeasureTheory IsLattice
open SteinbergRankThree.Howe (Bdd eventually_convolution)

set_option linter.unusedSectionVars false

variable {Λ A H : Type*} [Group Λ] [Countable Λ]
  [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [MeasureSpace A] [BorelSpace A] [T2Space A] [SecondCountableTopology A] [LocallyCompactSpace A]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasureSpace H] [BorelSpace H] [T2Space H] [SecondCountableTopology H] [LocallyCompactSpace H]
  [(volume : Measure A).IsHaarMeasure] [(volume : Measure H).IsHaarMeasure] {d : Λ →* A × H} [IsLattice d]
  {l : Filter A} {f : A × H → ℝ} {C : ℝ} {ψ : A → ℝ}

theorem pointwise (h : Mixing d (l.map (·, 1))) (p : Periodic d f) (b : Bdd C f) (k : ∀ᶠ s in 𝓝 1, ∀ x, f (x * (1, s)) = f x) (i : Integrable ψ) (x) :
    Tendsto (fun a => ∫ g, f (x * (g * a, 1)) * ψ g) l (𝓝 ((∫ x, f x ∂prob d) * ∫ g, ψ g)) := by
  have : (volume : Measure (A × H)).IsHaarMeasure := Measure.prod.instIsHaarMeasure ..
  obtain ⟨V, n, sub, c⟩ := local_compact_nhds k
  obtain ⟨χ, j, one, z⟩ : ∃ χ : H → ℝ, Integrable χ ∧ ∫ s, χ s = 1 ∧ ∀ s ∉ V, χ s = 0 := by
    refine ⟨V.indicator fun _ => (volume.real V)⁻¹, (integrable_indicator_iff c.measurableSet).2 (integrableOn_const c.measure_ne_top), ?_, by simp +contextual⟩
    rw [integral_indicator_const _ c.measurableSet]
    exact mul_inv_cancel₀ (ENNReal.toReal_pos (Measure.measure_pos_of_mem_nhds _ n).ne' c.measure_ne_top).ne'
  have o : Integrable fun y : A × H => ψ y.1 * χ y.2 := i.mul_prod j
  have e (φ : A → ℝ) : ∫ y : A × H, φ (x⁻¹ * y).1 * χ (x⁻¹ * y).2 = ∫ g, φ g := by
    rw [integral_mul_left_eq_self fun y : A × H => φ y.1 * χ y.2, Measure.volume_eq_prod, integral_prod_mul, one, mul_one]
  have := h f _ p b.meas ⟨C, b.le⟩ (o.comp_mul_left x⁻¹)
  rw [e, tendsto_map'_iff] at this
  refine this.congr fun a => (integral_congr_ae (ae_of_all _ fun y => ?_)).trans (e _)
  by_cases m : (x⁻¹ * y).2 ∈ V
  · simp only [← sub m (x * _), ← mul_assoc]
    congr 3
    exact Prod.ext (by simp [mul_assoc]) (by simp)
  · simp only [z _ m, mul_zero]

theorem _root_.SteinbergForms.IsLattice.Mixing.uniform (h : Mixing d (l.map (·, 1))) (p : Periodic d f) (meas : Measurable f) (bdd : ∃ C, ∀ x, |f x| ≤ C)
    (k : ∀ᶠ s in 𝓝 1, ∀ x, f (x * (1, s)) = f x) (i : Integrable ψ) :
    TendstoUniformly (fun a x => ∫ g, f (x * (g * a, 1)) * ψ g) (fun _ => (∫ x, f x ∂prob d) * ∫ g, ψ g) l := by
  obtain ⟨C, le⟩ := bdd
  have b : Bdd C f := ⟨meas, le⟩
  have : TendstoLocallyUniformly (fun a x => ∫ g, f (x * (g * a, 1)) * ψ g) (fun _ => (∫ x, f x ∂prob d) * ∫ g, ψ g) l := by
    refine Metric.tendstoLocallyUniformly_iff.2 fun ε pos x => ?_
    have n := (eventually_convolution i C x.1 (half_pos pos)).prod_nhds (((continuous_const_mul x.2⁻¹).tendsto' x.2 1 (by simp)).eventually k)
    refine ⟨_, n, (Metric.tendsto_nhds.1 (pointwise h p b k i x) _ (half_pos pos)).mono fun a u y ⟨v, w⟩ => ?_⟩
    have e g : f (g, y.2) = f (g, x.2) := by simpa using w (g, x.2)
    specialize v _ (b.comp (g := fun g => (g * a, x.2)) (by fun_prop))
    simp only [Prod.mul_def, mul_one, e, mul_assoc] at u v ⊢
    exact (dist_triangle ..).trans_lt ((add_lt_add ((dist_comm ..).trans_lt u) ((dist_comm ..).trans_lt v)).trans_eq (add_halves ε))
  obtain ⟨K, c, co⟩ := IsLattice.cocompact (d := d)
  replace := Metric.tendstoUniformlyOn_iff.1 (tendstoLocallyUniformly_iff_forall_isCompact.1 this _ c)
  refine Metric.tendstoUniformly_iff.2 fun ε pos => (this ε pos).mono fun a u x => ?_
  obtain ⟨γ, m⟩ := co x
  simpa only [mul_assoc, p γ] using u _ m

end SteinbergForms.Howe
