import Gln.Reciprocity.AllWeights.EtaleCohomology.KisinLocalConstancy.SmoothProjectiveFibres
import Gln.Reciprocity.AllWeights.Schemes.SpreadingOut.Main

set_option maxHeartbeats 200000

noncomputable section

open AlgebraicGeometry CategoryTheory Limits UnitarySimilitudeShimura

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace Constancy

section

variable {ℓ : ℕ} [Fact ℓ.Prime] {K Ω K₀ Ω₀ : Type} [Field K] [Field Ω] [Algebra K Ω] [Field K₀] [Field Ω₀] [Algebra K₀ Ω₀]
  {X X₀ Y : Scheme.{0}} {f : X ⟶ Spec (.of K)} {f₀ : X₀ ⟶ Spec (.of K₀)} {i : ℕ} {R : Gal(Ω/K) → Gal(Ω₀/K₀) → Prop}

variable (ℓ f f₀ i R) in
def Corresponds : Prop :=
  ∃ c : (EtaleCohomologyTheory.W ℓ).H (bc f (algebraMap K Ω)) i ≃ₗ[ℚ_[ℓ]] (EtaleCohomologyTheory.W ℓ).H (bc f₀ (algebraMap K₀ Ω₀)) i,
    ∀ (g : Gal(Ω/K)) (σ : Gal(Ω₀/K₀)), R g σ → (EtaleCohomologyTheory.W ℓ).pull (galMap f₀ (algebraMap K₀ Ω₀) (σ : Ω₀ →+* Ω₀)) i =
      c.conj ((EtaleCohomologyTheory.W ℓ).pull (galMap f (algebraMap K Ω) (g : Ω →+* Ω)) i)

theorem corresponds_of_matches {A : Type} [CommRing A] [Algebra ℚ A] {d : ℕ} {a : A →+* K} {b : A →+* K₀} {f₁ : Y ⟶ Spec (.of A)}
    {g₁ : X ⟶ Y} (h₁ : SP d f₁) (square : IsPullback g₁ f f₁ (spectrumMap₂ a))
    (e : (family ℓ h₁ i).T ((algebraMap K Ω).comp a) ≃ₗ[ℤ_[ℓ]] (family ℓ h₁ i).T ((algebraMap K₀ Ω₀).comp b))
    (he : ∀ g σ, R g σ → (family ℓ h₁ i).Matches e (g : Ω →+* Ω) (σ : Ω₀ →+* Ω₀)) :
    Corresponds ℓ f (pullback.snd f₁ (spectrumMap₂ b)) i R :=
  have ⟨c, hc⟩ := exists_of_matches h₁ square i e
  ⟨c, fun g σ h => hc g σ (he g σ h)⟩

theorem Corresponds.exists_isCohomology [IsAlgClosed Ω₀] [CharZero Ω₀] (h : Corresponds ℓ f f₀ i R) {r : ℕ}
    {ρ : Gal(Ω/K) →* GL (Fin r) (PadicAlgCl ℓ)} (hρ : IsCohomology f i ρ) :
    ∃ ρ₀ : Gal(Ω₀/K₀) →* GL (Fin r) (PadicAlgCl ℓ), IsCohomology f₀ i ρ₀ ∧ ∀ g σ, R g σ → ρ g = ρ₀ σ := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨b, hb⟩ := hρ
  obtain ⟨ρ₀, hρ₀⟩ := exists_isCohomology_of_basis (b.map c)
  refine ⟨ρ₀, ⟨b.map c, hρ₀⟩, fun g σ h => Units.ext ?_⟩
  rw [hb g, hρ₀ σ, hc g σ h, toMatrix_conj]

end

theorem exists_corresponds {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime] (ne : ℓ ≠ p) {F : IntermediateField ℚ_[p] (PadicAlgCl p)}
    {X : Scheme.{0}} {f : X ⟶ Spec (.of F)} {d : ℕ} (hf : IsVariety d f) (i : ℕ) (ε : CharactersWithLocalConditions.Qb →+* PadicAlgCl p) :
    ∃ (k : CharactersWithLocalConditions.Fld) (_ : NumberField k) (X₀ : Scheme.{0}) (f₀ : X₀ ⟶ Spec (.of k)), (∀ x ∈ k, ε x ∈ F) ∧ IsVariety d f₀ ∧
      Corresponds ℓ f f₀ i fun (g : Gal(PadicAlgCl p/F)) (σ : Gal(CharactersWithLocalConditions.Qb/k)) => ∀ x, ε (σ x) = g (ε x) := by
  obtain ⟨A, _, _, _, a, Y, f₁, g₁, h₁, square⟩ := hf.exists_model
  have sp := h₁.sp
  obtain ⟨k, nf, b, mem, e, he⟩ := exists_point (family ℓ sp i) ne F ε a
  have H := corresponds_of_matches (ℓ := ℓ) (i := i) (b := b)
    (R := fun (g : Gal(PadicAlgCl p/F)) (σ : Gal(CharactersWithLocalConditions.Qb/k)) => ∀ x, ε (σ x) = g (ε x)) sp square
  revert e he H
  generalize family ℓ sp i = 𝓕
  intro e he H
  exact ⟨k, nf, _, pullback.snd f₁ (spectrumMap₂ b), mem, h₁.of_isPullback (IsPullback.of_hasPullback _ _), H e he⟩

end Constancy

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
