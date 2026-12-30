import Gln.Reciprocity.FontaineMazur.Comparison.Ramification.Inertia

open NumberField AlgEquiv IsDedekindDomain

namespace FontaineMazurTheory.Checks.ArtinExamples

def WithIndices : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [Algebra K L] [IsGalois K L]
    (ℓ : ℕ) [Fact ℓ.Prime] (S : Set (HeightOneSpectrum (𝓞 K))), S.Finite →
    (∀ v ∉ S, ∀ (E : IntermediateField K L) [FiniteDimensional K E] [IsGalois K E],
      v.asIdeal.ramificationIdxIn (𝓞 E) = 1) →
    (∀ v : HeightOneSpectrum (𝓞 K), (ℓ : 𝓞 K) ∈ v.asIdeal → ∃ B : ℕ,
      ∀ (E : IntermediateField K L) [FiniteDimensional K E] [IsGalois K E],
        v.asIdeal.ramificationIdxIn (𝓞 E) ≤ B) →
    ∀ (r : ℕ) (ρ : Gal(L/K) →* GL (Fin r) (PadicAlgCl ℓ)), Continuous ρ → (Set.range ρ).Finite

section

variable {K L : Type*} [Field K] [NumberField K] [Field L] [Algebra K L]

variable (K) in
def below (𝔓 : Ideal (𝓞 L)) [𝔓.IsMaximal] : HeightOneSpectrum (𝓞 K) :=
  ⟨𝔓.under (𝓞 K), inferInstance,
    Ring.ne_bot_of_isMaximal_of_not_isField inferInstance (RingOfIntegers.not_isField K)⟩

variable (L) in
theorem exists_above (v : HeightOneSpectrum (𝓞 K)) :
    ∃ 𝔓 : Ideal (𝓞 L), 𝔓.IsMaximal ∧ 𝔓.LiesOver v.asIdeal :=
  Ideal.exists_maximal_ideal_liesOver_of_isIntegral v.asIdeal

theorem card_le_of_indices [IsGalois K L] (𝔓 : Ideal (𝓞 L)) [𝔓.IsMaximal] {B : ℕ}
    (h : ∀ (E : IntermediateField K L) [FiniteDimensional K E] [IsGalois K E],
      (𝔓.under (𝓞 K)).ramificationIdxIn (𝓞 E) ≤ B)
    (t : Finset Gal(L/K)) (ht : ∀ σ ∈ t, σ ∈ 𝔓.inertia Gal(L/K)) : t.card ≤ B := by
  have hx (p : t × t) : ∃ x : L, p.1.1 x = p.2.1 x → p.1 = p.2 := by
    by_contra! hp
    exact (hp 0).2 (Subtype.ext (AlgEquiv.ext fun x => (hp x).1))
  choose x hx using hx
  obtain ⟨E, _, _, hE⟩ : ∃ E : IntermediateField K L, FiniteDimensional K E ∧ IsGalois K E ∧
      Set.range x ⊆ E :=
    ⟨FiniteGaloisIntermediateField.adjoin K (Set.range x), inferInstance, inferInstance,
      FiniteGaloisIntermediateField.subset_adjoin K _⟩
  refine le_trans ?_ (h E)
  rw [← card_map_inertia K E 𝔓, ← Nat.card_eq_finsetCard]
  refine Nat.card_le_card_of_injective (fun σ => ⟨restrictNormalHom E σ.1, σ.1, ht _ σ.2, rfl⟩)
    fun σ τ hστ => hx (σ, τ) ?_
  have h1 : restrictNormalHom E σ.1 = restrictNormalHom E τ.1 := congrArg Subtype.val hστ
  have h2 := congrArg (fun g : Gal(E/K) => (g ⟨x (σ, τ), hE ⟨_, rfl⟩⟩ : L)) h1
  simpa only [restrictNormalHom_apply] using h2

end

theorem withIndices_of_statement (h : WeightZeroImpliesFiniteImage) : WithIndices := by
  classical
  intro K L _ _ _ _ _ ℓ _ S hS hunr hbd r ρ hρ
  let ι : L →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let _ : Algebra L (AlgebraicClosure K) := ι.toRingHom.toAlgebra
  have : IsScalarTower K L (AlgebraicClosure K) := .of_algebraMap_eq fun x => (ι.commutes x).symm
  have key := h K ℓ r (ρ.comp (restrictNormalHom L))
    (hρ.comp (continuous_restrict K L (AlgebraicClosure K))) ?_ ?_
  · rwa [MonoidHom.coe_comp, (restrictNormalHom_surjective (AlgebraicClosure K)).range_comp] at key
  · refine (hS.image (·.asIdeal)).subset ?_
    rintro 𝔭 ⟨𝔓, h𝔓, hover, σ, hσ, hne⟩
    refine ⟨below K (𝔓.under (𝓞 L)), ?_, (Ideal.under_under 𝔓).trans hover.over.symm⟩
    by_contra hv
    have h1 := card_le_of_indices (K := K) (𝔓.under (𝓞 L)) (fun E _ _ => (hunr _ hv E).le)
      {restrictNormalHom L σ, 1} (by
        simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
        exact ⟨restrict_mem_inertia_iff.2 fun x => hσ _, one_mem _⟩)
    have h2 := Finset.card_le_one.1 h1 (restrictNormalHom L σ) (by simp) 1 (by simp)
    exact hne (by rw [MonoidHom.comp_apply, h2, map_one])
  · intro 𝔓 h𝔓 hℓ
    obtain ⟨B, hB⟩ := hbd (below K (𝔓.under (𝓞 L))) (by simpa [below] using hℓ)
    have hfin : ((𝔓.under (𝓞 L)).inertia Gal(L/K) : Set Gal(L/K)).Finite := by
      by_contra hinf
      obtain ⟨t, ht, hc⟩ := Set.Infinite.exists_subset_card_eq hinf (B + 1)
      have := card_le_of_indices (K := K) (𝔓.under (𝓞 L)) hB t fun σ hσ => ht hσ
      omega
    refine (hfin.image ρ).subset ?_
    rintro _ ⟨σ, hσ, rfl⟩
    exact ⟨restrictNormalHom L σ, restrict_mem_inertia_iff.2 fun x => hσ _, rfl⟩

theorem statement_of_withIndices (h : WithIndices) : WeightZeroImpliesFiniteImage := by
  intro K _ _ ℓ _ r ρ hρ hram hin
  obtain ⟨L, hL⟩ : ∃ L : IntermediateField K (AlgebraicClosure K), L.fixingSubgroup = ρ.ker :=
    ⟨_, InfiniteGalois.fixingSubgroup_fixedField ⟨ρ.ker, isClosed_singleton.preimage hρ⟩⟩
  have : IsGalois K L := (InfiniteGalois.normal_iff_isGalois L).1 (hL ▸ inferInstance)
  let π : Gal(AlgebraicClosure K/K) →* Gal(L/K) := restrictNormalHom L
  have hπ : Function.Surjective π := restrictNormalHom_surjective _
  have hπc : Continuous π := InfiniteGalois.restrictNormalHom_continuous L
  have hker : π.ker = ρ.ker := L.restrictNormalHom_ker.trans hL
  obtain ⟨ρ', hρ'⟩ : ∃ ρ' : Gal(L/K) →* GL (Fin r) (PadicAlgCl ℓ), ρ'.comp π = ρ :=
    ⟨π.liftOfSurjective hπ ⟨ρ, hker.le⟩, MonoidHom.liftOfRightInverse_comp ..⟩
  have hdvd (v : HeightOneSpectrum (𝓞 K)) (𝔓 : Ideal (𝓞 (AlgebraicClosure K))) [𝔓.IsMaximal]
      (hv : 𝔓.LiesOver v.asIdeal) (E : IntermediateField K L) [FiniteDimensional K E]
      [IsGalois K E] :
      v.asIdeal.ramificationIdxIn (𝓞 E) ∣ Nat.card ((𝔓.inertia Gal(AlgebraicClosure K/K)).map ρ) := by
    rw [← Subgroup.relIndex_ker, ← hker, Subgroup.relIndex_ker, map_inertia K L 𝔓, hv.over,
      ← Ideal.under_under (B := 𝓞 L), ← card_map_inertia K E (𝔓.under (𝓞 L))]
    exact Subgroup.card_map_dvd _ _
  have key := h K L ℓ {v | v.asIdeal ∈ ramified ρ}
    (hram.preimage fun v _ w _ hvw => HeightOneSpectrum.ext hvw) ?_ ?_ r ρ'
    ((hπc.isClosedMap.isQuotientMap hπc hπ).continuous_iff.2 (by rwa [← MonoidHom.coe_comp, hρ']))
  · rwa [← hρ', MonoidHom.coe_comp, hπ.range_comp]
  · intro v hv E _ _
    obtain ⟨𝔓, h𝔓, hover⟩ := exists_above (AlgebraicClosure K) v
    have hbot : (𝔓.inertia Gal(AlgebraicClosure K/K)).map ρ = ⊥ :=
      (Subgroup.map_eq_bot_iff _).2 fun σ hσ => by_contra fun hne => hv ⟨𝔓, h𝔓, hover, σ, hσ, hne⟩
    have := hdvd v 𝔓 hover E
    rwa [hbot, Subgroup.card_bot, Nat.dvd_one] at this
  · intro v hv
    obtain ⟨𝔓, h𝔓, hover⟩ := exists_above (AlgebraicClosure K) v
    have : Finite ((𝔓.inertia Gal(AlgebraicClosure K/K)).map ρ) :=
      (hin 𝔓 h𝔓 (by simpa [hover.over] using hv)).to_subtype
    exact ⟨_, fun E _ _ => Nat.le_of_dvd Nat.card_pos (hdvd v 𝔓 hover E)⟩

theorem statement_iff_withIndices : WeightZeroImpliesFiniteImage ↔ WithIndices :=
  ⟨withIndices_of_statement, statement_of_withIndices⟩

theorem unramified_fontaine_mazur (h : WeightZeroImpliesFiniteImage)
    (K L : Type) [Field K] [NumberField K] [Field L] [Algebra K L] [IsGalois K L]
    (p : ℕ) [Fact p.Prime] (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : ∀ v ∈ S, (p : 𝓞 K) ∉ v.asIdeal)
    (hL : ∀ v ∉ S, ∀ (E : IntermediateField K L) [FiniteDimensional K E],
      Algebra.IsUnramifiedIn (𝓞 E) v.asIdeal)
    (F : Type*) [Field F] [Algebra ℚ_[p] F] [FiniteDimensional ℚ_[p] F] [TopologicalSpace F]
    [IsModuleTopology ℚ_[p] F] (n : ℕ) (ρ : Gal(L/K) →* GL (Fin n) F) (hρ : Continuous ρ) :
    (Set.range ρ).Finite := by
  let ι : F →ₐ[ℚ_[p]] PadicAlgCl p := IsAlgClosed.lift
  have hι : Continuous ι := IsModuleTopology.continuous_of_linearMap ι.toLinearMap
  let j : GL (Fin n) F →* GL (Fin n) (PadicAlgCl p) := Matrix.GeneralLinearGroup.map ι.toRingHom
  have hj : Continuous j := Continuous.units_map _ (continuous_id.matrix_map hι)
  have hinj : Function.Injective j := Units.map_injective (Matrix.map_injective ι.injective)
  have hone (v) (hv : v ∉ S) (E : IntermediateField K L) [FiniteDimensional K E] [IsGalois K E] :
      v.asIdeal.ramificationIdxIn (𝓞 E) = 1 := by
    have : NumberField E := NumberField.of_module_finite K E
    obtain ⟨P, _, hP⟩ := exists_above E v
    rw [Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal P Gal(E/K)]
    exact (hL v hv E).ramificationIdx_eq_one hP
  have key := withIndices_of_statement h K L p S S.finite_toSet hone
    (fun v hv => ⟨1, fun E _ _ => (hone v (fun hvS => hS v hvS hv) E).le⟩) n (j.comp ρ) (hj.comp hρ)
  rw [MonoidHom.coe_comp, Set.range_comp] at key
  exact key.of_finite_image hinj.injOn

theorem unramified_fontaine_mazur_padic (h : WeightZeroImpliesFiniteImage)
    (K L : Type) [Field K] [NumberField K] [Field L] [Algebra K L] [IsGalois K L]
    (p : ℕ) [Fact p.Prime] (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : ∀ v ∈ S, (p : 𝓞 K) ∉ v.asIdeal)
    (hL : ∀ v ∉ S, ∀ (E : IntermediateField K L) [FiniteDimensional K E],
      Algebra.IsUnramifiedIn (𝓞 E) v.asIdeal)
    (n : ℕ) (ρ : Gal(L/K) →* GL (Fin n) ℚ_[p]) (hρ : Continuous ρ) : (Set.range ρ).Finite :=
  unramified_fontaine_mazur h K L p S hS hL ℚ_[p] n ρ hρ

end FontaineMazurTheory.Checks.ArtinExamples
