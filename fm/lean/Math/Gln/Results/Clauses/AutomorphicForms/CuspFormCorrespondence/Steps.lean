import Gln.Results.Clauses.AutomorphicForms.CuspFormCorrespondence.Statement
import Gln.Reciprocity.LocalLanglands.GodementJacquet.ParameterStatement

set_option autoImplicit false

open NumberField Filter Complex
open scoped Classical ComplexConjugate

namespace MainClauses.ArithmeticGeometry.Dict
open WeilDeligneTheory
open CharactersWithLocalConditions (Fld)

def Edition : Prop := ∀ (F : Type) [Field F] [NumberField F], GeneralLinearForms.MainStatements₂.OverField F

def St_vector : Prop := ∀ (k : Fld) [NumberField k] (n : ℕ) (σ : AutomorphicRepresentationsGL.Cusp k (Fin n)) (e : RamanujanSelberg.G k n ≃ₜ* RamanujanSelberg.GK k n), 0 < n → σ.Unitary → RamanujanSelberg.IsAdelicModelComparison e → ∀ ψ ∈ σ.fin, ψ ≠ 0 →
  RamanujanSelberg.IsCuspForm (fun g => ψ (e g)) ∧ GeneralLinearForms.MainStatements₂.FiniteLevel (fun g => ψ (e g)) ∧ ∀ᶠ v in cofinite, RamanujanSelberg.Sat v (fun g => ψ (e g)) (AutomorphicTensorProduct.sat (σ.loc v))

def St_characters : Prop := ∀ (k : Fld) [NumberField k], Characters k

def St_zeta : Prop := ∀ (k : Fld) [NumberField k], Characters k → ∀ (v : RamanujanSelberg.Pl k) (n : ℕ) (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) v)) (β : Multiset ℂ) (a : ℤ) (w : ℂ),
  GeneralLinearForms.MainStatements₂.IsLFactor (v := v) (n := n) β (WeightedShifting.coeffs (F := v.adicCompletion k) (n := n) ρ.π) → GeneralLinearForms.MainStatements₂.IsLFactor (v := v) (n := n) (β.map conj) {f : GeneralLinearForms.MainStatements₂.GeneralLinearAtPlace v n → ℂ | (fun h => f h⁻¹) ∈ WeightedShifting.coeffs (F := v.adicCompletion k) (n := n) ρ.π} →
  GeneralLinearForms.MainStatements₂.IsEpsilon (v := v) (n := n) β a w (WeightedShifting.coeffs (F := v.adicCompletion k) (n := n) ρ.π) → LocalLanglandsTheory.IsGodementJacquetFactors (ptV k v) (psi (ptV k v)) ρ (AutomorphicTensorProduct.eulerPolynomial₂ β) (AutomorphicTensorProduct.eulerPolynomial₂ (β.map conj))
    fun s => w * ((RamanujanSelberg.q v ^ a * GeneralLinearForms.MainStatements₂.radius v ^ n : ℝ) : ℂ) ^ (1 / 2 - s)

def St_products : Prop := Edition → ∀ (k : Fld) [NumberField k], Products k
def St_lifts : Prop := Edition → ∀ (k : Fld) [NumberField k], Lifts k
def St_baseChange : Prop := Edition → ∀ (k : Fld) [NumberField k], BaseChange k
def St_induction : Prop := Edition → ∀ (k : Fld) [NumberField k], Induction k

end MainClauses.ArithmeticGeometry.Dict
