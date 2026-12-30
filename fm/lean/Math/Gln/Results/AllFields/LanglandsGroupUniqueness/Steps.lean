import Gln.Results.AllFields.LanglandsGroupUniqueness.Statement
import Gln.Results.AllFields.SatoTateIndependence.Steps

set_option autoImplicit false

noncomputable section

open NumberField Filter Function
open GeneralLinearForms.MainStatements₂ (unitaryMatrixEigenvalues)
open GeneralLinearForms.Unique (Cpt Generic CentralIsogenyKernel componentMapKernel)
open GeneralLinearForms.MainStatements₂.LanglandsGroupUniqueness (Same Isogenous)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate)
open GeneralLinearForms.Langlands (Compact)

namespace SectionsAndComplements.Close.Gr.Two
open LocalLanglandsTheory MainClauses.ArithmeticGeometry
open CharactersWithLocalConditions (Fld)
open Lift (U)
open Transfer (Grp)
open WeilForm (Weil IsTied)

def St_split : Prop := ∀ D : Datum, D.IsLanglands → (Compact D ↔ Nonempty (Splitting D))
def St_isogenous : Prop := ∀ D D' : Datum, D.IsLanglands → D'.IsLanglands → ∀ (S : Splitting D) (S' : Splitting D'), Same S.Frobenius S'.Frobenius S.γ S'.γ ∧ Isogenous S.Frobenius S'.Frobenius S.γ S'.γ
def St_quotient : Prop := ∀ (ι : Type) (Γ G A : Cpt) (W X : Sys ι Γ) (p : W.Z →ₜ* G) (π : G →ₜ* A) (δ : A →ₜ* Γ), Generic Γ → IsPair W X → Splits p → Abelian G → Surjective π → CentralIsogenyKernel G ≤ componentMapKernel π →
  (∀ z, δ (π (p z)) = W.γ z) → ∃ u : X.Z →ₜ* A, DenseRange u ∧ (∀ z, δ (u z) = X.γ z) ∧ ∀ d (r : A →ₜ* U d), HasSameFrobeniusEigenvalues W X (r.comp (π.comp p)) (r.comp u)
def FrobeniusClassesCriterion : Prop := ∀ 𝒲 : Candidate, 𝒲.IsWeil → ∀ D₀ D : Datum, D₀.IsLanglands → D.IsLanglands → ∀ (k : Fld) [NumberField k] (w₀ : Grp D₀ k →* Weil 𝒲 k) (w : Grp D k →* Weil 𝒲 k),
  IsTied D₀ w₀ → Continuous w → (∀ z, 𝒲.gal (w z) = D.gal z) →
  (∀ d (r : Weil 𝒲 k →ₜ* U d), ∀ᶠ v in cofinite, ∀ z₀ z, Joint.IsFrobenius v z₀ → Joint.IsFrobenius v z → unitaryMatrixEigenvalues (r (w₀ z₀)) = unitaryMatrixEigenvalues (r (w z))) → IsTied D w
def St_maps : Prop := ∀ D : Datum, D.IsLanglands → ∀ 𝒲 : Candidate, 𝒲.IsWeil → ∀ (k : Fld) [NumberField k],
  ((∃ w : Grp D k →* Weil 𝒲 k, IsTied D w) ↔ ∃ ν : Grp D k → ℂ, IsNorm 1 ν) ∧ (Compact D → ∃ w : Grp D k →* Weil 𝒲 k, IsTied D w ∧ Surjective w)

theorem uniqueness_of (a : St_split) (b : St_isogenous) (c : St_maps) : Uniqueness := fun D h => ⟨a D h, fun D' h' => b D D' h h', c D h⟩

end SectionsAndComplements.Close.Gr.Two
