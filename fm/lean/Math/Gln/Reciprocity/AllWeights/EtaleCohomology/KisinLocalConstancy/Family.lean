import Mathlib

noncomputable section

open Function

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

def IsRankOne {Ω : Type} [Field Ω] (O : ValuationSubring Ω) : Prop :=
  O ≠ ⊤ ∧ ∀ π : Ω, π ≠ 0 → O.valuation π < 1 → ∀ x : Ω, ∃ n : ℕ, π ^ n * x ∈ O

def OneVariable (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] : Prop :=
  ∀ x : Ω, x ∉ Set.range (algebraMap k Ω) → Algebra.IsAlgebraic (IntermediateField.adjoin k {x}) Ω

structure Family (ℓ : ℕ) [Fact ℓ.Prime] (A : Type) [CommRing A] where
  T : ∀ {B : Type} [CommRing B], (A →+* B) → ModuleCat.{0} ℤ_[ℓ]
  map : ∀ {B B' : Type} [CommRing B] [CommRing B'] {a : A →+* B} {a' : A →+* B'} (j : B →+* B'),
    j.comp a = a' → (T a →ₗ[ℤ_[ℓ]] T a')
  map_id : ∀ {B : Type} [CommRing B] {a : A →+* B} (h : (RingHom.id B).comp a = a), map (RingHom.id B) h = LinearMap.id
  map_comp : ∀ {B B' B'' : Type} [CommRing B] [CommRing B'] [CommRing B''] {a : A →+* B} {a' : A →+* B'} {a'' : A →+* B''}
    {j : B →+* B'} {j' : B' →+* B''} (h : j.comp a = a') (h' : j'.comp a' = a'') (h'' : (j'.comp j).comp a = a''),
    map (j'.comp j) h'' = map j' h' ∘ₗ map j h
  closed : ∀ {Ω Ω' : Type} [Field Ω] [IsAlgClosed Ω] [Field Ω'] [IsAlgClosed Ω'] {a : A →+* Ω} {a' : A →+* Ω'} (j : Ω →+* Ω')
    (h : j.comp a = a'), Bijective (map j h)
  generic : ∀ {Ω : Type} [Field Ω] [IsAlgClosed Ω] {O : ValuationSubring Ω}, IsRankOne O → ∀ {a : A →+* O} {a' : A →+* Ω}
    (h : (algebraMap O Ω).comp a = a'), Bijective (map (algebraMap O Ω) h)
  special : ∀ {Ω : Type} [Field Ω] [IsAlgClosed Ω] {O : ValuationSubring Ω}, IsRankOne O → ∀ {a : A →+* O}
    {a' : A →+* IsLocalRing.ResidueField O} (h : (IsLocalRing.residue O).comp a = a'), Bijective (map (IsLocalRing.residue O) h)
  finite : ∀ {Ω : Type} [Field Ω] [IsAlgClosed Ω] (a : A →+* Ω), Module.Finite ℤ_[ℓ] (T a)
  smooth : ∀ {L Ω : Type} [Field L] [Field Ω] [IsAlgClosed Ω] [Algebra L Ω] [Algebra.IsAlgebraic L Ω] (a : A →+* Ω),
    (∀ x, a x ∈ Set.range (algebraMap L Ω)) → ∀ n : ℕ, ∃ S : Finset Ω, ∀ γ : Gal(Ω/L), (∀ s ∈ S, γ s = s) →
      ∀ (h : (γ : Ω →+* Ω).comp a = a) (t : T a), ∃ s : T a, map (γ : Ω →+* Ω) h t - t = (ℓ : ℤ_[ℓ]) ^ n • s

def Family.Matches {ℓ : ℕ} [Fact ℓ.Prime] {A B B₀ : Type} [CommRing A] [CommRing B] [CommRing B₀] (𝓕 : Family ℓ A)
    {a : A →+* B} {b : A →+* B₀} (e : 𝓕.T a ≃ₗ[ℤ_[ℓ]] 𝓕.T b) (γ : B →+* B) (γ₀ : B₀ →+* B₀) : Prop :=
  ∀ h : γ.comp a = a, ∃ h₀ : γ₀.comp b = b, ∀ t, e (𝓕.map γ h t) = 𝓕.map γ₀ h₀ (e t)

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
