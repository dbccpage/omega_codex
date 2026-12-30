import Gln.PCurvature.GrothendieckKatz.Basic.Defs

noncomputable section

open scoped TensorProduct

namespace GrothendieckKatz

section Descent

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

private def GivesAllFractions (T : Subalgebra k A) : Prop :=
  ∀ a : A, ∃ s ∈ T, IsUnit s ∧ s * a ∈ T

private theorem GivesAllFractions.mono {T T' : Subalgebra k A} (hT : GivesAllFractions T)
    (h : T ≤ T') : GivesAllFractions T' := fun a =>
  let ⟨s, hs, hunit, hsa⟩ := hT a
  ⟨s, h hs, hunit, h hsa⟩

private theorem GivesAllFractions.comp_algEquiv {S S' : Type} [CommRing S] [Algebra k S]
    [CommRing S'] [Algebra k S'] {φ : S →ₐ[k] A} (h : GivesAllFractions φ.range) (e : S' ≃ₐ[k] S) :
    GivesAllFractions (φ.comp e.toAlgHom).range := by
  refine h.mono ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨e.symm x, congrArg φ (e.apply_symm_apply x)⟩

section Image

variable {R C : Type} [CommRing R] [Algebra R k] [Algebra R A] [IsScalarTower R k A] [CommRing C]
  [Algebra R C] (φ : k ⊗[R] C →ₐ[k] A)

private def restrictRight : C →ₐ[R] A :=
  (φ.restrictScalars R).comp Algebra.TensorProduct.includeRight

private theorem smul_restrictRight (a : k) (c : C) : a • restrictRight φ c = φ (a ⊗ₜ c) := by
  rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul]
  rfl

private theorem range_le_adjoin_range_restrictRight :
    φ.range ≤ Algebra.adjoin k ((restrictRight φ).range : Set A) := by
  intro y hy
  obtain ⟨x, rfl⟩ := φ.mem_range.1 hy
  obtain ⟨t, rfl⟩ := TensorProduct.exists_finset x
  simp only [map_sum, ← smul_restrictRight]
  exact Subalgebra.sum_mem _ fun i _ =>
    Subalgebra.smul_mem _ (Algebra.subset_adjoin ((restrictRight φ).mem_range_self i.2)) _

private theorem injective_liftBaseChange_range (hφ : Function.Injective φ) :
    Function.Injective ((restrictRight φ).range.val.toLinearMap.liftBaseChange k) := by
  have h : (restrictRight φ).range.val.toLinearMap.liftBaseChange k ∘
      (restrictRight φ).rangeRestrict.toLinearMap.lTensor k = φ := by
    funext x
    obtain ⟨t, rfl⟩ := TensorProduct.exists_finset x
    simp only [Function.comp_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ => smul_restrictRight φ i.1 i.2
  rw [← h] at hφ
  exact hφ.of_comp_right (LinearMap.lTensor_surjective k (restrictRight φ).rangeRestrict_surjective)

end Image

variable {R : Subalgebra ℤ k} {C : Type} [CommRing C] [Algebra R C] [Algebra.Smooth R C]

private theorem exists_model_one_tmul_mem (hR : R.FG) (φ : k ⊗[R] C →ₐ[k] A)
    (hφ : Function.Injective φ) (hA : GivesAllFractions φ.range) :
    ∃ 𝓜 : Model k A, ∀ c : C, φ (1 ⊗ₜ c) ∈ 𝓜.B := by
  have hinj : Function.Injective (restrictRight φ) :=
    hφ.comp (Algebra.TensorProduct.includeRight_injective (FaithfulSMul.algebraMap_injective R k))
  exact ⟨{ R := R
           B := (restrictRight φ).range
           fg := hR
           smooth := .of_equiv (AlgEquiv.ofInjective _ hinj)
           injective := injective_liftBaseChange_range φ hφ
           fraction := hA.mono (range_le_adjoin_range_restrictRight φ) }, fun c => ⟨c, rfl⟩⟩

private theorem exists_model_tmul_mem (hR : R.FG) (φ : k ⊗[R] C →ₐ[k] A)
    (hφ : Function.Injective φ) (hA : GivesAllFractions φ.range) {s : Set k} (hs : s.Finite) :
    ∃ 𝓜 : Model k A, ∀ a ∈ s, ∀ c : C, φ (a ⊗ₜ c) ∈ 𝓜.B := by
  obtain ⟨R', hR', hle, hsR'⟩ : ∃ R' : Subalgebra ℤ k, R'.FG ∧ R ≤ R' ∧ s ⊆ R' :=
    ⟨R ⊔ Algebra.adjoin ℤ s, hR.sup (Subalgebra.fg_def.2 ⟨s, hs, rfl⟩), le_sup_left,
      Algebra.adjoin_le_iff.1 le_sup_right⟩
  let _ : Algebra R R' := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower R R' k := .of_algebraMap_eq fun _ => rfl
  let e := Algebra.TensorProduct.cancelBaseChange R R' k k C
  obtain ⟨𝓜, h𝓜⟩ := exists_model_one_tmul_mem hR' (φ.comp e.toAlgHom) (hφ.comp e.injective)
    (hA.comp_algEquiv e)
  refine ⟨𝓜, fun a ha c => ?_⟩
  have h : e (1 ⊗ₜ ((⟨a, hsR' ha⟩ : R') ⊗ₜ c)) = a ⊗ₜ c := by
    simp [e, Subalgebra.smul_def]
  rw [← h]
  exact h𝓜 _

private theorem exists_model_of_subset_range {S : Type} [CommRing S] [Algebra k S]
    [Algebra.Smooth k S] (f : S →ₐ[k] A) (hf : Function.Injective f)
    (hA : GivesAllFractions f.range) {u : Set A} (hu : u.Finite) (huf : u ⊆ f.range) :
    ∃ 𝓜 : Model k A, u ⊆ 𝓜.B := by
  obtain ⟨R, C, _, _, hR, _, ⟨e⟩⟩ := Algebra.Smooth.exists_subalgebra_fg ℤ k S
  have hsum : ∀ a ∈ u, ∃ t : Finset (k × C), ∑ i ∈ t, f (e.symm (i.1 ⊗ₜ i.2)) = a := by
    intro a ha
    obtain ⟨x, rfl⟩ := f.mem_range.1 (huf ha)
    obtain ⟨t, ht⟩ := TensorProduct.exists_finset (e x)
    exact ⟨t, by rw [← map_sum, ← map_sum, ← ht, e.symm_apply_apply]⟩
  choose! t ht using hsum
  obtain ⟨𝓜, h𝓜⟩ := exists_model_tmul_mem hR (f.comp e.symm.toAlgHom) (hf.comp e.symm.injective)
    (hA.comp_algEquiv e.symm) (hu.biUnion fun a _ => (t a).finite_toSet.image Prod.fst)
  refine ⟨𝓜, fun a ha => ?_⟩
  rw [← ht a ha]
  exact 𝓜.B.sum_mem fun i hi => h𝓜 i.1 (Set.mem_biUnion ha ⟨i, hi, rfl⟩) i.2

private theorem exists_finiteType_givesAllFractions [Algebra.EssFiniteType k A] {u : Set A}
    (hu : u.Finite) :
    ∃ T : Subalgebra k A, Algebra.FiniteType k T ∧ u ⊆ T ∧ GivesAllFractions T := by
  obtain ⟨σ, hσ⟩ := (Algebra.essFiniteType_iff k A).1 ‹_›
  have h : GivesAllFractions (Algebra.adjoin k (σ : Set A)) := fun a => by
    simpa only [mul_comm a] using hσ a
  exact ⟨Algebra.adjoin k (u ∪ σ), .adjoin_of_finite (hu.union σ.finite_toSet),
    Set.subset_union_left.trans Algebra.subset_adjoin,
    h.mono (Algebra.adjoin_mono Set.subset_union_right)⟩

end Descent

theorem exists_model_of_smooth (k : Type) {A : Type} [Field k] [CommRing A] [Algebra k A]
    [Algebra.Smooth k A] {u : Set A} (hu : u.Finite) : ∃ 𝓜 : Model k A, u ⊆ 𝓜.B :=
  exists_model_of_subset_range (AlgHom.id k A) Function.injective_id
    (fun a => ⟨1, one_mem _, isUnit_one, 1 * a, rfl⟩) hu fun a _ => ⟨a, rfl⟩

private theorem exists_smooth_of_isFractionRing (k T L : Type) [Field k] [CommRing T] [IsDomain T]
    [Field L] [Algebra k T] [Algebra k L] [Algebra T L] [IsScalarTower k T L] [IsFractionRing T L]
    [Algebra.FiniteType k T] [Algebra.FormallySmooth k L] :
    ∃ S : Subalgebra k L, Algebra.Smooth k S ∧ ∀ t : T, algebraMap T L t ∈ S := by
  have : Algebra.FinitePresentation k T := Algebra.FinitePresentation.of_finiteType.1 ‹_›
  have : IsLocalization (⊥ : Ideal T).primeCompl L := by rwa [Ideal.primeCompl_bot]
  have : Algebra.IsSmoothAt k (⊥ : Ideal T) := Algebra.FormallySmooth.of_equiv
    ((IsLocalization.algEquiv (⊥ : Ideal T).primeCompl L _).restrictScalars k)
  obtain ⟨g, hg, _⟩ := Algebra.IsSmoothAt.exists_notMem_smooth k (⊥ : Ideal T)
  have hunit : IsUnit (IsScalarTower.toAlgHom k T L g) := by simpa using hg
  let f : Localization.Away g →ₐ[k] L := IsLocalization.Away.liftAlgHom g hunit
  have hf (t : T) : f (algebraMap T _ t) = algebraMap T L t := by simp [f]
  have hinj : Function.Injective f :=
    IsLocalization.injective_of_map_algebraMap_zero (M := .powers g) (f := f.toRingHom)
      (h := fun t ht => by
        rw [IsFractionRing.to_map_eq_zero_iff.1 ((hf t).symm.trans ht), map_zero])
  exact ⟨f.range, .of_equiv (AlgEquiv.ofInjective f hinj), fun t => ⟨_, hf t⟩⟩

theorem exists_model_of_field (k : Type) {L : Type} [Field k] [CharZero k] [Field L] [Algebra k L]
    [Algebra.EssFiniteType k L] {u : Set L} (hu : u.Finite) : ∃ 𝓜 : Model k L, u ⊆ 𝓜.B := by
  obtain ⟨T, _, huT, hT⟩ := exists_finiteType_givesAllFractions (k := k) hu
  have : IsFractionRing T L := IsFractionRing.of_field T L fun a => by
    obtain ⟨s, hs, hunit, hsa⟩ := hT a
    exact ⟨⟨s * a, hsa⟩, ⟨s, hs⟩, (mul_div_cancel_left₀ a hunit.ne_zero).symm⟩
  obtain ⟨S, _, hS⟩ := exists_smooth_of_isFractionRing k T L
  have hle : T ≤ S.val.range := fun t ht => ⟨⟨t, hS ⟨t, ht⟩⟩, rfl⟩
  exact exists_model_of_subset_range S.val Subtype.val_injective (hT.mono hle) hu
    fun a ha => hle (huT ha)

end GrothendieckKatz
