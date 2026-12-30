import Gln.Results.Clauses.AutomorphicForms.Newforms.Statement
import Gln.Reciprocity.FontaineMazur.DeRham.StatementNonnegativeWeights

set_option autoImplicit false

open NumberField Filter

namespace MainClauses.ArithmeticGeometry.Deligne
open GeneralLinearForms.MainStatements₂.Classical2 ReciprocityAllWeights.GaloisAwayFromEll ReciprocityAllWeights.LocalGlobalCompatibility
open CharactersWithLocalConditions (Fld Qb)
open AutomorphicTensorProduct (CF)

def St_back : Prop := ∀ (k : Fld) [NumberField k], Nonempty (k ≃+* ℚ) → ∀ (π : CF k) (κ : Kind) (e : ℕ), π.f.Unitary → π.rk = 2 →
  (∃ m > 0, ∀ᶠ v in cofinite, (AutomorphicTensorProduct.satI {π} v).prod ^ m = 1) → (e = 0 ∨ e = 1 ∧ κ.k = 0) → LocalLanglandsTheory.shifts {π} = κ.shifts e 1 →
  ∃ N, ∃ χ : DirichletCharacter ℂ N, ∃ f b η, Normal κ χ f b e η ∧ Newform.HasEigenvalues χ b {π}

def St_example : Prop := ∃ N, ∃ χ : DirichletCharacter ℂ N, ∃ f b η, Normal (.hol 11) χ f b 0 η

def St_order : Prop := ∀ (k : Fld) [NumberField k] (π : CF k), π.f.Unitary → (∀ τ, (π.f.inf τ).sum = 0) →
  ∃ m > 0, ∀ᶠ v in cofinite, (AutomorphicTensorProduct.satI {π} v).prod ^ m = 1

def St_finite : Prop := ∀ (F : Fld) [NumberField F] (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) (r : ℕ)
  (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)) (P : AutomorphicRepresentationsGL.Cusp F (Fin r)), 0 < r → IsIrreducibleGeometric ρ → ReciprocityAllWeights.GaloisAwayFromEll.Matches σ ρ P →
  P.Unitary → (∀ τ, P.inf τ = Multiset.replicate r 0) → (Set.range ρ).Finite

def St_integral : Prop := ∀ (F : Fld) [NumberField F] (i : Qb ≃ₐ[F] AlgebraicClosure F) (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ)
  (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)), IsIrreducibleGeometric ρ →
  (∀ ι, ∃ h, HasWeights (ρ.comp i.autCongr.toMonoidHom) ι h ∧ ∀ a ∈ h, 0 ≤ a) → FontaineMazurTheory.HasNonnegativeWeights ρ

end MainClauses.ArithmeticGeometry.Deligne
