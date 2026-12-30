import Gln.Results.Clauses.AutomorphicForms.AbstractNumberField.Statement
import Gln.Results.Clauses.NumberFields.ReciprocityModels.AdicDefs
import Gln.Results.Clauses.AutomorphicForms.IsobaricReciprocity.Statement

set_option autoImplicit false

open NumberField Filter

noncomputable section
namespace MainClauses.ArithmeticGeometry.Model
open CharactersWithLocalConditions (Fld Qb)
open AutomorphicRepresentation (Rep Fam)

variable (rec : LocalCorrespondence.Rec) {F : Type} [Field F] [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ)

def Algebraic (ψ : Fam F r) : Prop := ∀ τ l u, CompletedLFunctionResults.wt (ψ.inf τ) l u ≠ ⊥ → ∃ p : ℤ, u + l / 2 = p

def Matching (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)) (ψ : Fam F r) : Prop :=
  ∃ b, CompletedLFunctionResults.HasFrobeniusEigenvalues ψ b ∧ ∀ᶠ v in cofinite, Eigenvalues ι ρ v.asIdeal (b v)

def CompatibleAlong {k : Fld} [NumberField k] (σ : k ≃+* F) (R : Gal(Qb/k) →* GL (Fin r) (PadicAlgCl ℓ)) (ψ : Fam F r) (A : AutomorphicTensorProduct.Isob k) : Prop :=
  (∃ wt, IsExact ι R A wt) ∧ ∀ v V (M : LocalCorrespondence.LocalFieldModel (LocalCorrespondence.lf v)) (h : M.pt = WeilDeligneTheory.ptV k (AutomorphicRepresentationsGL.plE σ v)), WeilDeligneDictionary.Ext' σ M → ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsWeilDeligne R (AutomorphicRepresentationsGL.plE σ v) V →
    (V.map ι.toRingHom).Iso (h ▸ M.fl (ψ.fin v))

variable (F r) in
structure AdicReciprocity : Prop where
  galois (ψ : Fam F r) : Isobaric rec ψ .univ → Algebraic ψ → ∃ ρ, Geometric ρ ∧ IsSemisimple ρ ∧ Matching ι ρ ψ
  automorphic (ρ) : Geometric ρ → IsSemisimple ρ → ∃ ψ : Fam F r, Isobaric rec ψ .univ ∧ Matching ι ρ ψ
  form_unique (ρ) (ψ ψ' : Fam F r) : Isobaric rec ψ .univ → Isobaric rec ψ' .univ → Matching ι ρ ψ → (Matching ι ρ ψ' ↔ ψ.Iso ψ')
  representation_unique (ρ ρ' : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)) (ψ) : Isobaric rec ψ .univ → Continuous ρ → IsSemisimple ρ → Continuous ρ' → IsSemisimple ρ' →
    Matching ι ρ ψ → (Matching ι ρ' ψ ↔ ∃ T, ∀ g, ρ' g = T * ρ g * T⁻¹)
  cuspidal (ρ) (ψ : Fam F r) : Geometric ρ → IsSemisimple ρ → Isobaric rec ψ .univ → Matching ι ρ ψ → Algebraic ψ ∧ (IsIrreducible ρ ↔ ∃ π : Rep F r, π.Cuspidal ∧ π.Rec rec ψ)
  models (k : Fld) [NumberField k] (σ : k ≃+* F) : (∃ θ, IsTransport σ θ) ∧ Nonempty (Qb ≃ₐ[k] AlgebraicClosure k) ∧ ∀ θ ρ (ψ : Fam F r) A, IsTransport σ θ → Has σ ψ A →
    (Geometric ρ ↔ IsGeometric (ρ.comp θ.toMonoidHom)) ∧ (Algebraic ψ ↔ IsLAlgebraic A) ∧ (Matching ι ρ ψ ↔ Matches ι (ρ.comp θ.toMonoidHom) A) ∧
    (Geometric ρ → IsSemisimple ρ → Matching ι ρ ψ → ∀ i : Qb ≃ₐ[k] AlgebraicClosure k, CompatibleAlong ι σ ((ρ.comp θ.toMonoidHom).comp i.autCongr.toMonoidHom) ψ A)

end MainClauses.ArithmeticGeometry.Model

def MainClauses.ArithmeticGeometry.ModelsAdic : Prop := MainClauses.ArithmeticGeometry.Models ∧ ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F] (ℓ r : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ),
  MainClauses.ArithmeticGeometry.Model.AdicReciprocity rec F r ι
