import Gln.GaussianModel.SteinbergRankThree.Automorphic.GodementJacquet.ThetaSeries.Haar

noncomputable section

namespace SteinbergRankThree.Analysis.Standard.Theta

open NumberField GaussianFoundations.Ideles Set
open MeasureTheory hiding integral
open scoped Pointwise

variable [Datum]

theorem finite_rational {C : Set AdelicAlgebraˣ} (c : IsCompact C) : (rational ⁻¹' C).Finite :=
  ((Finite.pi fun i => finite_of_isCompact <| c.image <| (continuous_apply i).comp <|
    (Alg.coords (R := Adele E)).continuous.comp Units.continuous_val).preimage (basisD.equivFun.injective.comp Units.val_injective).injOn).subset
      fun δ m i _ => ⟨_, m, by simp [Alg.coords_apply]⟩

theorem rational_injective : Function.Injective rational := fun a b h => Units.ext <| basisD.ext_elem fun i =>
  AdeleRing.algebraMap_injective (𝓞 E) E <| by simpa using congrArg (fun g : AdelicAlgebraˣ => (Alg.basis (Adele E)).repr g.1 i) h

instance : Countable rational.range := rational.rangeRestrict_surjective.countable

theorem exists_domain : ∃ s C, IsCompact C ∧ s ⊆ flat ⁻¹' C ∧ MeasurableSet s ∧ ∀ g : AdelicAlgebraˣ, ∃! δ : rational.range, δ • g ∈ s := by
  obtain ⟨C, c, h⟩ := fujisaki
  obtain ⟨e, m, i⟩ : ∃ e : AdelicAlgebraˣ → ℝ, Measurable e ∧ e.Injective :=
    have ⟨e, m, i⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated AdelicAlgebraˣ
    have ⟨f, k⟩ := exists_measurableEmbedding_real (ℕ → Bool)
    ⟨_, k.measurable.comp m, k.injective.comp i⟩
  have k : Measurable (flat · ∈ C) := measurable_mem.2 (c.isClosed.preimage continuous_flat).measurableSet
  refine ⟨{g | flat g ∈ C ∧ ∀ δ : rational.range, flat (δ * g) ∈ C → e g ≤ e (δ * g)}, C, c, fun _ => And.left, measurableSet_setOfPred.2 <|
    k.and <| .forall fun δ => (k.comp (measurable_const_mul _)).imp (m.le' (m.comp (measurable_const_mul _))), fun g => ?_⟩
  obtain ⟨δ, a, b⟩ := exists_min_image {δ | flat (rational δ * g) ∈ C} (fun δ => e (rational δ * g))
    ((finite_rational (c.image (continuous_mul_const (flat g)⁻¹))).subset fun δ m => ⟨_, m, by simp [flat_rational]⟩) (h g)
  have b (ε : rational.range) : flat (ε * g) ∈ C → e (rational δ * g) ≤ e (ε * g) := by obtain ⟨_, ε, rfl⟩ := ε; exact b ε
  let d : rational.range := ⟨_, δ, rfl⟩
  refine ⟨d, ⟨a, fun ε => by simpa [Subgroup.smul_def, mul_assoc, d] using b (ε * d)⟩, fun ε n =>
    Subtype.ext (mul_right_cancel (b := g) (i ((b ε n.1).antisymm' ?_)))⟩
  simpa [Subgroup.smul_def, mul_assoc, d, show flat (rational δ * g) ∈ C from a] using n.2 (d * ε⁻¹)

theorem integral_eq_zero {u : AdelicAlgebraˣ → ℂ} (i : Integrable u) (h : ∀ g, HasSum (fun δ => u (rational δ * g)) 0) : ∫ g, u g = 0 := by
  obtain ⟨s, -, -, -, m, e⟩ := exists_domain
  have d : IsFundamentalDomain rational.range s := .mk' m.nullMeasurableSet e
  rw [d.integral_eq_tsum'' u i, ← integral_tsum (f := fun (δ : rational.range) g => u (δ • g))
    (fun δ => (i.comp_mul_left δ.1).1.restrict) (d.lintegral_eq_tsum'' (‖u ·‖ₑ) ▸ i.2.ne)]
  exact integral_eq_zero_of_ae <| .of_forall fun g => ((MonoidHom.ofInjective rational_injective).toEquiv.tsum_eq _).symm.trans (h g).tsum_eq

structure Periodic {V : Type} [TopologicalSpace V] (f : AdelicAlgebraˣ → V) : Prop where
  continuous : Continuous f
  left (δ g) : f (rational δ * g) = f g
  centre (z g) : f (scalar z * g) = f g

theorem Periodic.bounded {V : Type} [NormedAddCommGroup V] {f : AdelicAlgebraˣ → V} (p : Periodic f) : ∃ B, ∀ g, ‖f g‖ ≤ B :=
  bounded_of_periodic (fun _ c => (c.image p.continuous.norm).bddAbove) (by simp [p.left]) (by simp [p.centre])

theorem Periodic.integrable {V : Type} [NormedAddCommGroup V] {f : AdelicAlgebraˣ → V} (p : Periodic f) (μ : Measure AdelicAlgebraˣ) [IsFiniteMeasure μ] : Integrable f μ :=
  have ⟨B, b⟩ := p.bounded
  .of_bound p.continuous.aestronglyMeasurable B (.of_forall b)

theorem exists_mean : ∃ μ : Measure AdelicAlgebraˣ, IsFiniteMeasure μ ∧ (∀ f : AdelicAlgebraˣ → ℂ, Periodic f → ∀ y, ∫ g, f (g * y) ∂μ = ∫ g, f g ∂μ) ∧
    ∀ f : AdelicAlgebraˣ → ℝ, Periodic f → f =ᵐ[μ] 0 → f = 0 := by
  have := right
  obtain ⟨s, C, c, l, m, e⟩ := exists_domain
  have d : IsFundamentalDomain rational.range s := .mk' m.nullMeasurableSet e
  let U := {g | Real.log (size g) ∈ Ioo (-1) 1}
  have o : IsOpen U := isOpen_Ioo.preimage (continuous_size.log fun g => (size_pos g).ne')
  refine ⟨(volume.restrict s).restrict U, ⟨?_⟩, fun f p y => ?_, fun f p z => funext fun g => by_contra fun n => ?_⟩
  · rw [Measure.restrict_apply_univ, Measure.restrict_apply' m]
    exact (((isCompact_Icc (a := -1) (b := 1)).image continuous_ray).mul c).measure_lt_top.trans_le' <|
      measure_mono fun g k => ⟨_, ⟨_, Ioo_subset_Icc_self k.1, rfl⟩, flat g, l k.2, ray_flat g⟩
  · have k (g) : U.indicator (fun g => f (g * y)) g = U.indicator f (g * flat y) := by
      have : f (g * y) = f (g * flat y) := by conv_lhs => rw [← ray_flat y, ← mul_assoc, ← ray_comm, mul_assoc, ray, p.centre]
      simp [indicator, U, this]
    have r := measurableEmbedding_mulRight (flat y)
    simp only [← integral_indicator o.measurableSet, k]
    rw [← (measurePreserving_mul_right volume (flat y)).setIntegral_image_emb r]
    refine IsFundamentalDomain.setIntegral_eq (.mk' (r.measurableSet_image.2 m).nullMeasurableSet fun g => ?_) d ?_
    · simpa [Subgroup.smul_def, mul_assoc] using e (g * (flat y)⁻¹)
    · rintro ⟨_, δ, rfl⟩ g; simp [indicator, U, p.left, Subgroup.smul_def]
  · have k := (isOpen_ne_fun p.continuous (continuous_const (y := 0))).inter o
    refine k.measure_ne_zero volume ⟨flat g, ?_, by simp [U]⟩ (d.measure_zero_of_invariant _ ?_ ?_)
    · rwa [← ray_flat g, ray, p.centre] at n
    · rintro ⟨_, δ, rfl⟩; ext g
      rw [mem_smul_set_iff_inv_smul_mem]
      simp [U, Subgroup.smul_def, ← map_inv, p.left]
    · rw [← Measure.restrict_apply' m, ← Measure.restrict_apply' o.measurableSet]; exact z

end SteinbergRankThree.Analysis.Standard.Theta
