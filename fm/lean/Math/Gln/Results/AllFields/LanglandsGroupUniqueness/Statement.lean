import Gln.Results.AllFields.WeilForm.Statement
import Gln.Results.AllFields.WeilFormLifts.GlobalParameterDefs

set_option autoImplicit false

open NumberField

noncomputable section
namespace SectionsAndComplements.Close.Gr
open LocalLanglandsTheory MainClauses.ArithmeticGeometry
open CharactersWithLocalConditions (Fld)
open Transfer (Grp)
open GeneralLinearForms.MainStatements₂.LanglandsGroupUniqueness (Same Isogenous)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate)

structure Splitting (D : Datum) : Type 1 where
  G : Type
  [group : Group G]
  [topology : TopologicalSpace G]
  [isGroup : IsTopologicalGroup G]
  [compact : CompactSpace G]
  [metrizable : TopologicalSpace.MetrizableSpace G]
  f : D.Z ≃ₜ* Multiplicative ℝ × G
  modulus (p : Nat.Primes) (σ) (n : ℤ) (c) : Deg (D.P p) p σ n → (f (D.w p σ * D.s p c)).1.toAdd = n * Real.log p
  γ : G →ₜ* GQ
  gal (z) : γ (f z).2 = D.gal z
attribute [instance] Splitting.group Splitting.topology Splitting.isGroup Splitting.compact Splitting.metrizable

def Splitting.Frobenius {D : Datum} (S : Splitting D) (p : Nat.Primes) (x : S.G) : Prop := ∃ σ c, Deg (D.P p) p σ (-1) ∧ IsConj (S.f (D.w p σ * D.s p c)).2 x

def Uniqueness : Prop := ∀ D : Datum, D.IsLanglands → (GeneralLinearForms.Langlands.Compact D ↔ Nonempty (Splitting D)) ∧
  (∀ D' : Datum, D'.IsLanglands → ∀ (S : Splitting D) (S' : Splitting D'), Same S.Frobenius S'.Frobenius S.γ S'.γ ∧ Isogenous S.Frobenius S'.Frobenius S.γ S'.γ) ∧
  ∀ 𝒲 : Candidate, 𝒲.IsWeil → ∀ (k : Fld) [NumberField k], ((∃ w : Grp D k →* WeilForm.Weil 𝒲 k, WeilForm.IsTied D w) ↔ ∃ ν : Grp D k → ℂ, IsNorm 1 ν) ∧
    (GeneralLinearForms.Langlands.Compact D → ∃ w : Grp D k →* WeilForm.Weil 𝒲 k, WeilForm.IsTied D w ∧ Function.Surjective w)

end SectionsAndComplements.Close.Gr
