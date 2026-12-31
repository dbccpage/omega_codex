import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.CocompactLattice

noncomputable section

namespace SteinbergRankThree

open Filter Topology MeasureTheory
open scoped MatrixGroups

variable [Datum]

instance (priority := high) : MeasurableSpace SL(3, ℚ_[ℓ]) := borel _
instance (priority := high) : BorelSpace SL(3, ℚ_[ℓ]) := ⟨rfl⟩

instance : LocallyCompactSpace SL(3, ℚ_[ℓ]) :=
  have : LocallyCompactSpace (M3 ℚ_[ℓ]) := inferInstanceAs (LocallyCompactSpace (Fin 3 → Fin 3 → ℚ_[ℓ]))
  Matrix.SpecialLinearGroup.isClosedEmbedding_val.locallyCompactSpace

instance : SecondCountableTopology SL(3, ℚ_[ℓ]) :=
  have : SecondCountableTopology (M3 ℚ_[ℓ]) := inferInstanceAs (SecondCountableTopology (Fin 3 → Fin 3 → ℚ_[ℓ]))
  Matrix.SpecialLinearGroup.isClosedEmbedding_val.secondCountableTopology

instance : MeasureSpace SL(3, ℚ_[ℓ]) := ⟨Measure.haar⟩
instance : (volume : Measure SL(3, ℚ_[ℓ])).IsHaarMeasure := inferInstanceAs (Measure.haar (G := SL(3, ℚ_[ℓ]))).IsHaarMeasure

abbrev AllPlacesGroup₂ := G × SL(3, ℚ_[ℓ])

def Γ.diag : Γ →* AllPlacesGroup₂ := toG.prod toSL

@[simp] theorem Γ.diag_apply (γ) : diag γ = (toG γ, toSL γ) := rfl

theorem Γ.exists_domain : ∃ s : Set AllPlacesGroup₂, MeasurableSet s ∧ IsCompact (closure s) ∧ ∀ x, ∃! γ, diag γ * x ∈ s := by
  obtain ⟨C, C', c, c', k⟩ := Γ.cocompact
  obtain ⟨s, l, m, u⟩ := Haar.exists_domain diag (fun a b e => Subtype.ext (Units.ext (matL.injective (congrArg (·.2.1) e))))
    (fun C c => (Γ.finite (c.image continuous_fst) (c.image continuous_snd)).subset fun _ m => ⟨⟨_, m, rfl⟩, _, m, rfl⟩)
    (c.prod c') fun x => k x.1 x.2
  exact ⟨s, m, (c.prod c').closure_of_subset l, u⟩

def Γ.domain : Set AllPlacesGroup₂ := exists_domain.choose

def Γ.prob : Measure AllPlacesGroup₂ := (volume domain)⁻¹ • volume.restrict domain

theorem Γ.isFundamentalDomain_of {s : Set AllPlacesGroup₂} (m : MeasurableSet s) (h : ∀ x, ∃! γ, diag γ * x ∈ s) : IsFundamentalDomain diag.range s :=
  .mk' m.nullMeasurableSet fun x => by
    obtain ⟨γ, p, u⟩ := h x
    exact ⟨⟨_, γ, rfl⟩, p, by rintro ⟨_, δ, rfl⟩ q; obtain rfl := u δ q; rfl⟩

theorem Γ.isFundamentalDomain : IsFundamentalDomain diag.range domain :=
  isFundamentalDomain_of exists_domain.choose_spec.1 exists_domain.choose_spec.2.2

instance Γ.countable_range : Countable diag.range := (Set.countable_range diag).to_subtype
instance AllPlacesGroup₂.isHaarMeasure : (volume : Measure AllPlacesGroup₂).IsHaarMeasure := Measure.prod.instIsHaarMeasure ..

instance : IsProbabilityMeasure Γ.prob := ProbabilityTheory.cond_isProbabilityMeasure_of_finite
  (Γ.isFundamentalDomain.measure_ne_zero (NeZero.ne _)) (measure_ne_top_of_subset subset_closure Γ.exists_domain.choose_spec.2.1.measure_ne_top)

def Γ.Periodic {α : Type*} (f : AllPlacesGroup₂ → α) : Prop := ∀ γ x, f (diag γ * x) = f x

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : AllPlacesGroup₂ → V}

instance SL.isMulRightInvariant : (volume : Measure SL(3, ℚ_[ℓ])).IsMulRightInvariant := Haar.isMulRightInvariant_of_perfect _ SL3.commutator_eq_top

theorem Γ.Periodic.integral_mul_right (h : Periodic f) (a) : ∫ x, f (x * a) ∂prob = ∫ x, f x ∂prob := by
  have : (volume : Measure AllPlacesGroup₂).IsMulRightInvariant := Measure.prod.instIsMulRightInvariant
  have d := isFundamentalDomain_of (s := (· * a) ⁻¹' domain) (measurable_mul_const a exists_domain.choose_spec.1) fun x => by
    simp only [Set.mem_preimage, mul_assoc]; exact exists_domain.choose_spec.2.2 (x * a)
  rw [prob, integral_smul_measure, integral_smul_measure, isFundamentalDomain.setIntegral_eq d,
    (measurePreserving_mul_right volume a).setIntegral_preimage_emb (measurableEmbedding_mulRight a)]
  rintro ⟨_, γ, rfl⟩ x
  exact (congrArg f (mul_assoc ..)).trans (h γ _)

theorem Γ.lintegral_tsum {f : AllPlacesGroup₂ → ENNReal} (h : Measurable f) : ∫⁻ x, ∑' γ, f (diag γ * x) ∂prob = (volume domain)⁻¹ * ∫⁻ x, f x := by
  have i : Function.Injective diag := fun a b e => Subtype.ext (Units.ext (matL.injective (congrArg (·.2.1) e)))
  rw [prob, lintegral_smul_measure, isFundamentalDomain.lintegral_eq_tsum'', ← (MonoidHom.ofInjective i).toEquiv.tsum_eq,
    MeasureTheory.lintegral_tsum (f := fun γ x => f (diag γ * x)) fun γ => (h.comp (measurable_const_mul _)).aemeasurable]
  rfl

def Mixing (l : Filter AllPlacesGroup₂) : Prop := ∀ f ψ : AllPlacesGroup₂ → ℝ, Γ.Periodic f → Measurable f → (∃ C, ∀ x, |f x| ≤ C) → Integrable ψ →
  Tendsto (fun a => ∫ x, f (x * a) * ψ x) l (𝓝 ((∫ x, f x ∂Γ.prob) * ∫ x, ψ x))

end SteinbergRankThree
