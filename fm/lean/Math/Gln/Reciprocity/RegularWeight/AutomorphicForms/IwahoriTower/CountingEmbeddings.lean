import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.SplitFieldEmbeddings
open scoped NumberField Pointwise Classical
open NumberField
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace NonPolarizableAndCovers
namespace EmbeddingCountOverPlace
open CharactersWithLocalConditions AutomorphyLiftingStatement NonPolarizableAndCovers.SplitFieldEmbeddingCount

variable {p : ℕ} [Fact p.Prime]

def resE {K K₁ : Fld} (h : K ≤ K₁) (τ : K₁ →+* ℂ) : K →+* ℂ := τ.comp (IntermediateField.inclusion h).toRingHom

theorem same_res {F K K₁ : Fld} [NumberField F] [NumberField K] [NumberField K₁] (ι : Ql p ≃+* ℂ) (hFK : F ≤ K)
    (hK : K ≤ K₁) (hs : ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q → AutomorphyLiftingStatement.loc F Q ≤ Gal K) {w : Pl K₁}
    {τ₁ τ₂ : K₁ →+* ℂ} (o1 : NonPolarizableAndCovers.OvT ι τ₁ w) (o2 : NonPolarizableAndCovers.OvT ι τ₂ w)
    (e : resE (hFK.trans hK) τ₁ = resE (hFK.trans hK) τ₂) : resE hK τ₁ = resE hK τ₂ := by
  obtain ⟨J, hJ⟩ := lift (ι.symm.toRingHom.comp τ₁)
  obtain ⟨g, hg⟩ := embed J (ι.symm.toRingHom.comp τ₂)
  simp only [RingHom.comp_apply] at hJ hg
  have hJ' : ∀ x : K₁, J x = ι.symm (τ₁ x) := fun x => hJ x
  have hg' : ∀ x : K₁, ι.symm (τ₂ x) = J (g x) := fun x => hg x
  have eF : ∀ y : F, τ₁ (IntermediateField.inclusion (hFK.trans hK) y) =
      τ₂ (IntermediateField.inclusion (hFK.trans hK) y) := fun y => RingHom.congr_fun e y
  have gF : g ∈ Gal F := (IntermediateField.mem_fixingSubgroup_iff F g).2 fun y hy => by
    have := eF ⟨y, hy⟩
    have h3 := congrArg ι.symm this
    rw [← hJ', hg'] at h3
    exact (J.injective h3).symm
  have hun : (pJ J).under (𝓞 K₁) = (g⁻¹ • pJ J).under (𝓞 K₁) := by
    ext x
    rw [Ideal.under_def, Ideal.under_def, Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_inv_pointwise_smul_iff,
      mem_pJ_iff_norm_lt_one, mem_pJ_iff_norm_lt_one]
    show ‖J ((x : K₁) : Qb)‖ < 1 ↔ ‖J (g ((x : K₁) : Qb))‖ < 1
    rw [hJ', ← hg']
    exact (o1 x).symm.trans (o2 x)
  have := (pJ_isMaximal J).isPrime
  have : (g⁻¹ • pJ J).IsPrime := by rw [Ideal.pointwise_smul_eq_comap]; exact Ideal.IsPrime.comap _
  obtain ⟨k, hk, hk'⟩ := CharactersWithLocalConditions.trans_primes K₁ (pJ J) (g⁻¹ • pJ J) hun
  have hd : g * k ∈ CharactersWithLocalConditions.Dec (pJ J) := by
    show (g * k) • pJ J = pJ J
    rw [mul_smul, ← hk', smul_inv_smul]
  have hgk : g * k ∈ Gal K := hs (pJ J) (pJ_isMaximal J) (p_mem J) ⟨hd, (Gal F).mul_mem gF (Gal_anti (hFK.trans hK) hk)⟩
  have gK : g ∈ Gal K := by
    have := (Gal K).mul_mem hgk ((Gal K).inv_mem (Gal_anti hK hk))
    simpa using this
  ext x
  have h4 := hg (IntermediateField.inclusion hK x)
  have h5 : g ((IntermediateField.inclusion hK x : K₁) : Qb) = ((IntermediateField.inclusion hK x : K₁) : Qb) :=
    (IntermediateField.mem_fixingSubgroup_iff K g).1 gK x x.2
  rw [h5, hJ'] at h4
  exact (ι.symm.injective h4).symm

end EmbeddingCountOverPlace
end NonPolarizableAndCovers

namespace NonPolarizableAndCovers
namespace EmbeddingCountOverPlace
open CharactersWithLocalConditions AutomorphyLiftingStatement

theorem fiber_le {K K₁ : Fld} [NumberField K] [NumberField K₁] (hK : K ≤ K₁) (σ : K →+* ℂ) :
    (Finset.univ.filter fun τ : K₁ →+* ℂ => resE hK τ = σ).card ≤
      @Module.finrank K K₁ _ _ (IntermediateField.inclusion hK).toRingHom.toAlgebra.toModule := by
  letI : Algebra K K₁ := (IntermediateField.inclusion hK).toRingHom.toAlgebra
  letI : Algebra K ℂ := σ.toAlgebra
  let f : {τ // τ ∈ Finset.univ.filter fun τ : K₁ →+* ℂ => resE hK τ = σ} → (K₁ →ₐ[K] ℂ) := fun τ =>
    { toRingHom := τ.1
      commutes' := fun x => by
        have := (Finset.mem_filter.1 τ.2).2
        exact RingHom.congr_fun this x }
  have hf : Function.Injective f := fun a b e => Subtype.ext (by
    ext x
    exact AlgHom.congr_fun e x)
  have h1 := Nat.card_le_card_of_injective f hf
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at h1
  exact h1.trans (card_algHom_le_finrank K K₁ ℂ)

end EmbeddingCountOverPlace
end NonPolarizableAndCovers

namespace NonPolarizableAndCovers
namespace EmbeddingCountOverPlace
open CharactersWithLocalConditions AutomorphyLiftingStatement
variable {p : ℕ} [Fact p.Prime]

theorem two_mul_card_complexPlaces (K : Fld) [NumberField K] [IsCMField K] : 2 * Fintype.card (AutomorphicRepresentationsGL.CP K) = Module.finrank ℚ K := by
  have h := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
  rw [NumberField.IsTotallyComplex.nrRealPlaces_eq_zero, zero_add] at h
  have e : Fintype.card (AutomorphicRepresentationsGL.CP K) = NumberField.InfinitePlace.nrComplexPlaces K := by
    simp only [NumberField.InfinitePlace.nrComplexPlaces, Fintype.card_eq_nat_card]
  rw [e, h]

theorem two_card {F K K₁ : Fld} [NumberField F] [NumberField K] [NumberField K₁] [IsCMField K₁] (ι : Ql p ≃+* ℂ)
    (hFK : F ≤ K) (hK : K ≤ K₁) (hs : ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q → AutomorphyLiftingStatement.loc F Q ≤ Gal K)
    (hD : 4 * Module.finrank ℚ F ≤ Module.finrank ℚ K) (w : Pl K₁) :
    2 * (Finset.univ.filter fun τ : K₁ →+* ℂ => NonPolarizableAndCovers.OvT ι τ w).card ≤ Fintype.card (AutomorphicRepresentationsGL.CP K₁) := by
  letI : Algebra K K₁ := (IntermediateField.inclusion hK).toRingHom.toAlgebra
  haveI : IsScalarTower ℚ K K₁ := IsScalarTower.of_algebraMap_eq fun x => Subtype.ext (by
    show ((algebraMap ℚ K₁ x : K₁) : Qb) = ((algebraMap ℚ K x : K) : Qb)
    simp)
  haveI : FiniteDimensional K K₁ := FiniteDimensional.right ℚ K K₁
  set S := Finset.univ.filter fun τ : K₁ →+* ℂ => NonPolarizableAndCovers.OvT ι τ w with hS
  set d := Module.finrank K K₁ with hd
  have c1 : S.card ≤ d * (S.image (resE hK)).card := by
    refine Finset.card_le_mul_card_image S d fun σ _ => ?_
    refine le_trans (Finset.card_le_card fun τ hτ => ?_) (fiber_le hK σ)
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hτ).2⟩
  have c2 : (S.image (resE hK)).card ≤ Module.finrank ℚ F := by
    rw [← NumberField.Embeddings.card F ℂ, ← Finset.card_univ]
    refine Finset.card_le_card_of_injOn (fun σ => σ.comp (IntermediateField.inclusion hFK).toRingHom)
      (fun _ _ => Finset.mem_univ _) ?_
    intro σ₁ h1 σ₂ h2 e
    obtain ⟨τ₁, t1, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨τ₂, t2, rfl⟩ := Finset.mem_image.1 h2
    exact same_res ι hFK hK hs (Finset.mem_filter.1 t1).2 (Finset.mem_filter.1 t2).2 e
  have c3 := Module.finrank_mul_finrank ℚ K K₁
  have c4 := two_mul_card_complexPlaces K₁
  rw [← hd] at c3
  have c5 : 2 * S.card ≤ 2 * (d * Module.finrank ℚ F) := by
    have := Nat.mul_le_mul_left d c2
    omega
  have c6 : 4 * (d * Module.finrank ℚ F) ≤ Module.finrank ℚ K * d := by
    have := Nat.mul_le_mul_right d hD
    nlinarith
  omega

end EmbeddingCountOverPlace
end NonPolarizableAndCovers
