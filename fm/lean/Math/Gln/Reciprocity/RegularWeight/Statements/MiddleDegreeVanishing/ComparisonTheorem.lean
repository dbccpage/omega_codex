import Gln.Functoriality.SmallRank.EtaleCohomology.UniformisedVarieties.Statement
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UnitaryVanishing
open UniformisedCohomology
def MainZ : Prop := ∀ (Λ : Type) [CommRing Λ] (p k : ℕ) [Coef Λ p k] (d : ℕ) (X Xb : SmallScheme₂) (j : X ⟶ Xb) [IsOpenImmersion j]
  (f : Xb ⟶ Sp ℂ) [SmoothOfRelativeDimension d (j ≫ f)] (G D S : Type) [Group G] [TopologicalSpace D] [MulAction G D]
  [MulAction G S] (u : D → S → Pts (j ≫ f)), IsProj f → Nonempty (D ≃ₜ (Fin (2 * d) → ℝ)) → Orient G D →
  Unif (j ≫ f) G D S u → ∃ β : ∀ b : ℕ, EtaleHypercohomology (done Λ X) b ≃ₗ[Λ] groupCohomology (funRep Λ G S) b,
    ∀ (C : SmallScheme₂) (c₁ c₂ : C ⟶ X) [IsFinite c₁] [Etale c₁] [IsFinite c₂] [Etale c₂] (h : c₂ ≫ j ≫ f = c₁ ≫ j ≫ f)
      (S' : Type) [MulAction G S'] (u' : D → S' → Pts (c₁ ≫ j ≫ f)) (π₁ π₂ : S' →[G] S),
      Unif (c₁ ≫ j ≫ f) G D S' u' → (∀ x s, (u' x s).map c₁ rfl = u x (π₁ s)) →
      (∀ x s, (u' x s).map c₂ h = u x (π₂ s)) →
      (∀ s, (π₁ ⁻¹' {s}).Finite) → (∀ s, (π₂ ⁻¹' {s}).Finite) →
      ∀ (Cb : SmallScheme₂) (jC : C ⟶ Cb) [IsOpenImmersion jC] (cb₁ cb₂ : Cb ⟶ Xb), IsProj (cb₁ ≫ f) → cb₂ ≫ f = cb₁ ≫ f →
      IsPullback jC c₁ cb₁ j → IsPullback jC c₂ cb₂ j →
      ∀ (P : EtaleCohomologyTheory.D Λ X) (φ : DerivedArrowOver c₂ 0 (done Λ C) P) (hφ : φ.IsPush) (τ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P), IsTr φ τ →
      ∀ σ : funRep Λ G S' ⟶ funRep Λ G S, (∀ (a : S' → Λ) (s : S), (σ.hom a : S → Λ) s = ∑ᶠ s' ∈ π₂ ⁻¹' {s}, a s') →
      ∀ (b : ℕ) (x : EtaleHypercohomology (done Λ X) b), β b (trL hφ τ b (puL Λ c₁ b x)) =
        groupCohomology.map (MonoidHom.id G) (funPull Λ π₁ ≫ σ) b (β b x)
end UnitaryVanishing
