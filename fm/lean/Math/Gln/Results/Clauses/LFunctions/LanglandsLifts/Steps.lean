import Gln.Results.Clauses.LFunctions.LanglandsLifts.Defs

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex
open scoped Classical ComplexConjugate Pointwise

noncomputable section
namespace MainClauses.ArithmeticGeometry.Lift
open LocalLanglandsTheory AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (Isob)

def St_unitary : Prop := ∀ (G : Type) [Group G] (n : ℕ) (ρ ρ' : G →* U n), (∀ g, (ρ g).val.trace = (ρ' g).val.trace) → ∃ a : U n, ∀ g, ρ' g = a * ρ g * a⁻¹
def St_inf : Prop := ∀ (m : ℕ) (χ : ℂˣ →* U m), (∀ φ φ', IsComplexWeilSum χ φ → IsComplexWeilSum χ φ' → φ = φ') ∧ ∀ J φ φ', IsRealWeilSum χ J φ → IsRealWeilSum χ J φ' → φ = φ'
def St_artin : Prop := ∀ (m : ℕ) (x : Pt) (ρ : WW x.k x.P × SU2 →* U m) (φ : Par x), IsSum x ρ φ → (∀ φ', IsSum x ρ φ' → φ' = φ) ∧
  (∀ b, IsArtinFactor x ρ b ↔ b = (φ.filter fun a => IsUnramifiedIrreducible a.1.1).map fun a => (a.1.1.1 (Phi x.k x.P), a.1.2)) ∧
  ∀ z, euler x.q ((φ.filter fun a => IsUnramifiedIrreducible a.1.1).map fun a => (a.1.1.1 (Phi x.k x.P), a.1.2)) z = ParameterLFactorInv φ z
def St_shapiro : Prop := St_unitary → ∀ (G : Type) [Group G] (k : Fld) (s : ℕ) (E : Fin s → Fld) (n : Fin s → ℕ) (l l' : G →* LGroup k E n),
  (∀ g, (l g).right = (l' g).right) → (∀ g i (t : Gal k), (t : GQ)⁻¹ * (l g).right * t ∈ Gal (E i) → ((l g).left i t).val.trace = ((l' g).left i t).val.trace) →
  ∃ a : LGroup k E n, a.right = 1 ∧ ∀ g, l' g = a * l g * a⁻¹

end MainClauses.ArithmeticGeometry.Lift
