import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTateUniqueness.Statement02

set_option autoImplicit false

noncomputable section

open NumberField
open FontaineMazurTheory.SatoTate (IsMaximalCompact algebraicGroup)
open GeneralLinearForms.Unique (CentralIsogenyKernel IrrOn)
open GeneralLinearForms.Unique.Image (Primitive LowRank)

namespace MainClauses.ArithmeticGeometry.Name
open LocalLanglandsTheory MainClauses.ArithmeticGeometry.Param MainClauses.ArithmeticGeometry.Joint
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (satI)
open Lift (U)

def standard {n : ℕ} (Γ : Subgroup (U n)) : Γ →ₜ* U n := ⟨Γ.subtype, continuous_subtype_val⟩
def IsRigid {n : ℕ} (Γ : Subgroup (U n)) : Prop := CentralIsogenyKernel Γ = ⊥ ∨ IrrOn Set.univ (standard Γ) ∧ (Primitive (standard Γ) ∨ LowRank n)

variable (D : Datum) (k : Fld) [NumberField k]
def Cases : Prop := ∀ (n : ℕ) B (ρ : Rep D k n), IsParameter B ρ →
  ((∀ π ∈ B, Squarefree π.rk) ∨ (B.card = 1 ∧ LowRank n) ∨ ∀ x ∈ connectedComponent (1 : image ρ), ∀ y ∈ connectedComponent (1 : image ρ), Commute x y) → IsRigid (image ρ)
def Conjugate : Prop := ∀ (n : ℕ) (ρ : Rep D k n) L q, IsField ρ L q → IsRigid (image ρ) → ∀ (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) R A B c K,
  IsGeometric R → MainClauses.ArithmeticGeometry.Matches σ R A → IsUnitaryPart (satI A) B → IsParameter B ρ → IsMaximalCompact (algebraicGroup σ.toRingHom R) K →
    ∃ (p : K →* Gal(L/k)) (e : _) (b : _), Agree σ R q c p e ∧ Carries p q e b ⊤

def Whole : Prop := Result ∧ ∀ D : Datum, D.IsLanglands → ∀ (k : Fld) [NumberField k], Cases D k ∧ Conjugate D k

end MainClauses.ArithmeticGeometry.Name
