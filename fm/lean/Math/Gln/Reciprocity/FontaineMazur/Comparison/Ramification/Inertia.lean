import Gln.Reciprocity.FontaineMazur.WeightZeroStatement

open NumberField AlgEquiv
open scoped Pointwise

namespace FontaineMazurTheory.Checks.ArtinExamples

section Hypotheses

variable {K : Type} [Field K] {ℓ : ℕ} [Fact ℓ.Prime] {r : ℕ}
  (ρ : Gal(AlgebraicClosure K/K) →* GL (Fin r) (PadicAlgCl ℓ))

def ramified : Set (Ideal (𝓞 K)) :=
  {𝔭 | ∃ 𝔓 : Ideal (𝓞 (AlgebraicClosure K)), 𝔓.IsMaximal ∧ 𝔓.LiesOver 𝔭 ∧
    ∃ σ ∈ 𝔓.inertia Gal(AlgebraicClosure K/K), ρ σ ≠ 1}

def FiniteInertia : Prop :=
  ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure K)), 𝔓.IsMaximal → (ℓ : 𝓞 (AlgebraicClosure K)) ∈ 𝔓 →
    (ρ '' 𝔓.inertia Gal(AlgebraicClosure K/K)).Finite

theorem statement_iff : WeightZeroImpliesFiniteImage ↔
    ∀ (K : Type) [Field K] [NumberField K] (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ)
      (ρ : Gal(AlgebraicClosure K/K) →* GL (Fin r) (PadicAlgCl ℓ)),
      Continuous ρ → (ramified ρ).Finite → FiniteInertia ρ → (Set.range ρ).Finite := Iff.rfl

theorem continuous_iff_eps : Continuous ρ ↔ ∀ i j, ∀ ε > (0 : ℝ),
    ∃ E : IntermediateField K (AlgebraicClosure K), FiniteDimensional K E ∧
      ∀ σ : Gal(AlgebraicClosure K/K), (∀ x ∈ E, σ x = x) →
        spectralNorm ℚ_[ℓ] (PadicAlgCl ℓ) ((ρ σ).val i j - if i = j then 1 else 0) < ε := by
  have h1 : Continuous ρ ↔ ContinuousAt (fun σ => (ρ σ).val) 1 := by
    refine ⟨fun h => (Units.continuous_val.comp h).continuousAt, fun h => ?_⟩
    have hc : Continuous fun σ => (ρ σ).val :=
      continuous_of_continuousAt_one ((Units.coeHom _).comp ρ) h
    exact Units.continuous_iff.2
      ⟨hc, (hc.comp continuous_inv).congr fun σ => by simp only [Function.comp, map_inv]⟩
  have h2 : ContinuousAt (fun σ => (ρ σ).val) 1 ↔ ∀ i j, ContinuousAt (fun σ => (ρ σ).val i j) 1 :=
    continuousAt_pi.trans (forall_congr' fun i => continuousAt_pi)
  rw [h1, h2]
  refine forall₂_congr fun i j => Metric.continuousAt_iff'.trans (forall₂_congr fun ε _ => ?_)
  rw [Filter.Eventually, krullTopology_mem_nhds_one_iff]
  simp [Set.subset_def, dist_eq_norm, Matrix.one_apply]

end Hypotheses

variable {K E L : Type*} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L] [Algebra E L]
  [IsScalarTower K E L]

theorem coe_smul (σ : Gal(L/K)) (x : 𝓞 L) : ((σ • x : 𝓞 L) : L) = σ x := rfl

theorem coe_algebraMap (x : 𝓞 K) :
    ((algebraMap (𝓞 K) (𝓞 L) x : 𝓞 L) : L) = algebraMap K L x := rfl

theorem algebraMap_restrict_smul [Normal K E] (σ : Gal(L/K)) (x : 𝓞 E) :
    algebraMap (𝓞 E) (𝓞 L) (restrictNormalHom E σ • x) = σ • algebraMap (𝓞 E) (𝓞 L) x :=
  RingOfIntegers.ext (restrictNormal_commutes σ E x)

theorem restrict_mem_inertia_iff [Normal K E] {𝔓 : Ideal (𝓞 L)} {σ : Gal(L/K)} :
    restrictNormalHom E σ ∈ (𝔓.under (𝓞 E)).inertia Gal(E/K) ↔
      ∀ x : 𝓞 E, σ • algebraMap (𝓞 E) (𝓞 L) x - algebraMap (𝓞 E) (𝓞 L) x ∈ 𝔓 := by
  refine forall_congr' fun x => ?_
  rw [← algebraMap_restrict_smul, ← map_sub]
  rfl

variable (K E) in
theorem map_inertia [IsGalois K L] [Normal K E] (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime] :
    (𝔓.inertia Gal(L/K)).map (restrictNormalHom E) = (𝔓.under (𝓞 E)).inertia Gal(E/K) := by
  refine le_antisymm ?_ fun τ hτ => ?_
  · rintro _ ⟨σ, hσ, rfl⟩
    exact restrict_mem_inertia_iff.2 fun x => hσ _
  have : IsGalois E L := IsGalois.tower_top_of_isGalois K E L
  let _ : TopologicalSpace (𝓞 L) := ⊥
  have : DiscreteTopology (𝓞 L) := ⟨rfl⟩
  have : ContinuousSMul Gal(L/E) (𝓞 L) := continuousSMul_iff_stabilizer_isOpen.2 fun x =>
    Subgroup.isOpen_mono (H₁ := MulAction.stabilizer Gal(L/E) (x : L))
      (fun σ hσ => RingOfIntegers.ext hσ) (stabilizer_isOpen_of_isIntegral (K := E) (x : L))
  have : SMulCommClass Gal(L/E) (𝓞 E) (𝓞 L) := ⟨fun σ a x => by
    rw [Algebra.smul_def, Algebra.smul_def, smul_mul']
    congr 1
    exact RingOfIntegers.ext (σ.commutes (a : E))⟩
  have : Algebra.IsInvariant (𝓞 E) (𝓞 L) Gal(L/E) := ⟨fun x hx => by
    obtain ⟨y, hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := E) (x : L)).2
      fun σ => congrArg (fun z : 𝓞 L => (z : L)) (hx σ)
    have hi : IsIntegral ℤ y :=
      (isIntegral_algHom_iff (algebraMap E L).toIntAlgHom (algebraMap E L).injective).1
        (by rw [RingHom.toIntAlgHom_apply, hy]; exact x.isIntegral_coe)
    exact ⟨⟨y, hi⟩, RingOfIntegers.ext hy⟩⟩
  have hres (g : Gal(L/E)) : restrictNormalHom E (g.restrictScalars K) = 1 :=
    AlgEquiv.ext fun x => (algebraMap E L).injective
      ((restrictNormal_commutes (g.restrictScalars K) E x).trans (g.commutes x))
  obtain ⟨σ₀, rfl⟩ := restrictNormalHom_surjective (K₁ := E) L τ
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (A := 𝓞 E)
    (G := Gal(L/E)) (σ₀ • 𝔓) 𝔓 (by
      ext x
      rw [Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
      have h' := (restrict_mem_inertia_iff (E := E) (𝔓 := 𝔓) (σ := σ₀⁻¹)).1
        (by rw [map_inv]; exact inv_mem hτ) x
      exact ⟨fun h => by simpa using sub_mem h h', fun h => by simpa using add_mem h' h⟩)
  obtain ⟨σ₁, h₁, hr₁⟩ : ∃ σ₁ : Gal(L/K), 𝔓 = σ₁ • 𝔓 ∧
      restrictNormalHom E σ₁ = restrictNormalHom E σ₀ :=
    ⟨g.restrictScalars K * σ₀, by rw [mul_smul]; exact hg, by rw [map_mul, hres, one_mul]⟩
  rw [← hr₁] at hτ ⊢
  let φ : (𝓞 L ⧸ 𝔓) ≃ₐ[𝓞 E ⧸ 𝔓.under (𝓞 E)] 𝓞 L ⧸ 𝔓 :=
    AlgEquiv.ofRingEquiv
      (f := Ideal.quotientEquiv 𝔓 𝔓 (MulSemiringAction.toRingEquiv Gal(L/K) (𝓞 L) σ₁) h₁) (by
        intro x
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        exact Ideal.Quotient.eq.2 (restrict_mem_inertia_iff.1 hτ x))
  obtain ⟨k, hk⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := Gal(L/E))
    (𝔓.under (𝓞 E)) 𝔓 φ
  refine ⟨σ₁ * (k.1⁻¹).restrictScalars K, fun x => ?_, by rw [map_mul, hres, mul_one]⟩
  have h2 : Ideal.Quotient.mk 𝔓 (σ₁ • k.1⁻¹ • x) = Ideal.Quotient.mk 𝔓 (k.1 • k.1⁻¹ • x) :=
    (DFunLike.congr_fun hk (Ideal.Quotient.mk 𝔓 (k.1⁻¹ • x))).symm
  rw [smul_inv_smul] at h2
  exact Ideal.Quotient.eq.1 h2

variable (K E) in
theorem card_map_inertia [NumberField K] [IsGalois K L] [IsGalois K E] [FiniteDimensional K E]
    (𝔓 : Ideal (𝓞 L)) [𝔓.IsMaximal] :
    Nat.card ((𝔓.inertia Gal(L/K)).map (restrictNormalHom E)) =
      (𝔓.under (𝓞 K)).ramificationIdxIn (𝓞 E) := by
  have : NumberField E := NumberField.of_module_finite K E
  rw [map_inertia]
  exact Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(E/K)) (𝔓.under (𝓞 K)) (𝔓.under (𝓞 E))

variable (K E L) in
theorem continuous_restrict [Normal K E] :
    Continuous (restrictNormalHom E : Gal(L/K) →* Gal(E/K)) := by
  refine continuous_of_continuousAt_one _ fun s hs => ?_
  rw [map_one, krullTopology_mem_nhds_one_iff] at hs
  obtain ⟨F, hF, hs⟩ := hs
  rw [Filter.mem_map, krullTopology_mem_nhds_one_iff]
  refine ⟨F.map (IsScalarTower.toAlgHom K E L),
    (F.equivMap (IsScalarTower.toAlgHom K E L)).toLinearEquiv.finiteDimensional,
    fun σ hσ => hs fun x => (algebraMap E L).injective ?_⟩
  exact (restrictNormal_commutes σ E x.1).trans (hσ ⟨_, x.1, x.2, rfl⟩)

end FontaineMazurTheory.Checks.ArtinExamples
