import Gln.Results.AllFields.AbelianVarieties.Statement

set_option autoImplicit false

open NumberField Filter Topology AlgebraicGeometry CategoryTheory ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace MainClauses.ArithmeticGeometry.AbelGeometry
open MainClauses.AbelianCuspForms (AbelianVariety Pair Rep Constituent GaloisGroup IsInertiaAt)
open AutomorphicRepresentation (Fam)
open AbelianModularity (IsTate)
open MainClauses.ArithmeticGeometry.Field (Factors IsChart)
open AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂ (GoodReductionAt)

def St_comparison : Prop := ∀ (F : Type) [Field F] [NumberField F], Comparison F

def St_projective : Prop := ∀ (F : Type) [Field F] [NumberField F] (A : AbelianVariety F) (g : ℕ), SmoothOfRelativeDimension g A.X.hom →
  IsVariety g A.X.hom ∧ ∀ v, GoodReductionAt A v → Field.HasGoodReduction g A.X.hom v

def St_local : Prop := ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F] (ℓ r m : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) (w : ℤ) (ψ : Fam F r) (D : Factors F)
  (ρ : GaloisGroup F →* GL (Fin r) (PadicAlgCl ℓ)), Field.IsGaloisSide rec w ψ D m ι ρ → ∀ v : MainClauses.AbelianCuspForms.Place F,
  ((ℓ : 𝓞 F) ∉ v.asIdeal → ((ψ.fin v).Unr ↔ ∀ σ, IsInertiaAt v σ → ρ σ = 1) ∧ ((ψ.fin v).N = 0 ↔ ∀ᶠ σ in 𝓝 1, IsInertiaAt v σ → ρ σ = 1)) ∧
  ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (σ : k ≃+* F) θ, IsChart σ θ → AbelianMotives.ClassicalResults₂.WeightOneSystems.GoodIff (ρ.comp θ.toMonoidHom) (AutomorphicRepresentationsGL.plE σ v) (ψ.fin v).Unr

def St_reduction : Prop := ∀ (F : Type) [Field F] [NumberField F] (A : AbelianVariety F) (ℓ r : ℕ) [Fact ℓ.Prime] (ρ : GaloisGroup F →* GL (Fin r) (PadicAlgCl ℓ)), IsTate A ρ →
  ∀ v : MainClauses.AbelianCuspForms.Place F, (ℓ : 𝓞 F) ∉ v.asIdeal → (GoodReductionAt A v ↔ ∀ σ, IsInertiaAt v σ → ρ σ = 1) ∧ (PotentiallyGoodAt A v ↔ ∀ᶠ σ in 𝓝 1, IsInertiaAt v σ → ρ σ = 1)

def St_parts : Prop := ∀ (F : Type) [Field F] [NumberField F] (ℓ r : ℕ) [Fact ℓ.Prime] (ρ : GaloisGroup F →* GL (Fin r) (PadicAlgCl ℓ)),
  (∀ (A : AbelianVariety F) lam d n (t : Rep F ℓ n), IsTate A ρ → Constituent A lam d t → IsSubquotient (dual t.toMonoidHom) (dual ρ) ∧ ∀ σ, ρ σ = 1 → t σ = 1) ∧
  ∀ P : Pair F ℂ, IsTate P.A ρ → ∃ (s : ℕ) (ι : Fin s → PadicAlgCl ℓ ≃+* ℂ) (d n : Fin s → ℕ) (t : ∀ i, Rep F ℓ (n i)),
    (∀ i, Constituent P.A (fun e => (ι i).symm (P.φ e)) (d i) (t i)) ∧ ∀ σ, (∀ i, t i σ = 1) → ρ σ = 1

def St_weights : Prop := ∀ (F : Type) [Field F] [NumberField F] (X : Scheme.{0}) (f : X ⟶ Spec (.of F)) (d ℓ r n : ℕ) [Fact ℓ.Prime] (H : GaloisGroup F →* GL (Fin r) (PadicAlgCl ℓ))
  (ρ : GaloisGroup F →* GL (Fin n) (PadicAlgCl ℓ)), IsVariety d f → IsCohomology f 1 H → IsIrreducible ρ → IsSubquotient ρ H → ∀ e h, Field.HasWeights ρ e h → ∀ a ∈ h, a = 0 ∨ a = 1

def St_forms : Prop := ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F], Forms ε rec F

end MainClauses.ArithmeticGeometry.AbelGeometry
