import Gln.Reciprocity.AllWeights.EtaleCohomology.KisinLocalConstancy.Family

noncomputable section

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.Induction

variable {ℓ : ℕ} [Fact ℓ.Prime] {A : Type} [CommRing A] (𝓕 : Family ℓ A)

theorem matches_trans {B B' B'' : Type} [CommRing B] [CommRing B'] [CommRing B''] {a : A →+* B} {a' : A →+* B'}
    {a'' : A →+* B''} {e : 𝓕.T a ≃ₗ[ℤ_[ℓ]] 𝓕.T a'} {e' : 𝓕.T a' ≃ₗ[ℤ_[ℓ]] 𝓕.T a''} {γ : B →+* B} {γ' : B' →+* B'}
    {γ'' : B'' →+* B''} (m : 𝓕.Matches e γ γ') (m' : 𝓕.Matches e' γ' γ'') : 𝓕.Matches (e.trans e') γ γ'' := fun h => by
  obtain ⟨h', H'⟩ := m h
  obtain ⟨h'', H''⟩ := m' h'
  exact ⟨h'', fun t => by rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, H', H'']⟩

theorem map_square {B B' : Type} [CommRing B] [CommRing B'] {a : A →+* B} {a' : A →+* B'} {j : B →+* B'}
    (hj : j.comp a = a') {γ : B →+* B} {γ' : B' →+* B'} (sq : j.comp γ = γ'.comp j) (h : γ.comp a = a)
    (h' : γ'.comp a' = a') (t : 𝓕.T a) : 𝓕.map j hj (𝓕.map γ h t) = 𝓕.map γ' h' (𝓕.map j hj t) := by
  have h₁ : (j.comp γ).comp a = a' := by rw [RingHom.comp_assoc, h, hj]
  have h₂ : (γ'.comp j).comp a = a' := sq ▸ h₁
  have e₁ := LinearMap.congr_fun (𝓕.map_comp h hj h₁) t
  have e₂ := LinearMap.congr_fun (𝓕.map_comp hj h' h₂) t
  have key : ∀ (u v : B →+* B') (hu : u.comp a = a') (hv : v.comp a = a'), u = v → 𝓕.map u hu = 𝓕.map v hv := by
    rintro u v hu hv rfl
    rfl
  rw [key _ _ h₁ h₂ sq] at e₁
  exact e₁.symm.trans e₂

theorem exists_closed {Ω Ω' : Type} [Field Ω] [IsAlgClosed Ω] [Field Ω'] [IsAlgClosed Ω'] {a : A →+* Ω} {a' : A →+* Ω'}
    {j : Ω →+* Ω'} (hj : j.comp a = a') : ∃ e : 𝓕.T a ≃ₗ[ℤ_[ℓ]] 𝓕.T a', ∀ (γ : Ω →+* Ω) (γ' : Ω' →+* Ω'),
      j.comp γ = γ'.comp j → 𝓕.Matches e γ γ' ∧ 𝓕.Matches e.symm γ' γ := by
  refine ⟨LinearEquiv.ofBijective _ (𝓕.closed j hj), fun γ γ' sq => ⟨fun h => ?_, fun h' => ?_⟩⟩
  · have h' : γ'.comp a' = a' := by rw [← hj, ← RingHom.comp_assoc, ← sq, RingHom.comp_assoc, h]
    exact ⟨h', map_square 𝓕 hj sq h h'⟩
  · have h₁ : j.comp (γ.comp a) = j.comp a := by rw [← RingHom.comp_assoc, sq, RingHom.comp_assoc, hj, h']
    have h : γ.comp a = a := RingHom.ext fun x => j.injective (RingHom.congr_fun h₁ x)
    refine ⟨h, fun t => ?_⟩
    obtain ⟨t, rfl⟩ := (LinearEquiv.ofBijective _ (𝓕.closed j hj)).surjective t
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_eq]
    exact (map_square 𝓕 hj sq h h' t).symm

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.Induction
