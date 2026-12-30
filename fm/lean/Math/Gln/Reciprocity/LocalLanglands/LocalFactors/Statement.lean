import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsComparison.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.OperationsStatement
import Gln.Reciprocity.LocalLanglands.GodementJacquet.ParameterStatement
import Gln.Results.Clauses.LFunctions.SerreFactors.ConductorStatement

set_option autoImplicit false

open NumberField Complex MeasureTheory

noncomputable section
namespace LocalLanglandsTheory.LocalFactorsConductors
open WeilDeligneTheory (Pt Par WeilDeligneRep₂ psi nPsi epsPsi)
open SymmetricPowerDeduction.Loc (ParameterLFactorInv tenP dualP parameterDim shift)
open GeneralLinearForms.SatakeSystemBackground (eulerFactorPolynomial qs)
open GeneralLinearForms.Local (CompletionLanglandsSubgroup)
open GeneralLinearForms.Deligne (Weil Constants IsDeligneLanglands)
open GeneralLinearForms.LocalBijection (Irr Map IsParameter IsLocal Factors conductor dual nu)
open GeneralLinearForms.LocalLanglandsComparisonSteps (Induces emb Over DualOf underlyingRep)
open MainClauses.ArithmeticGeometry (IsArtinExponent)

variable (x : Pt)
structure Words : Prop where
  choices : WeilDeligneTheory.IsStd x (psi x) ∧ WeilDeligneTheory.GoodPsi x (psi x) ∧ WeilDeligneTheory.IsEps WeilDeligneTheory.deligneEpsilon ∧ AutomorphicRepresentationsGL.IsRec x (AutomorphicRepresentationsGL.rec' x)
  norm : RamanujanSelberg.q x.v = x.q
  standard μ ψ : GeneralLinearForms.GodementJacquetLocalFactors.IsStandard (v := x.v) μ ψ ↔ μ = WeilDeligneTheory.sd x (psi x) ∧ ψ = complexChar x (psi x)
  measure ψ : WeilDeligneTheory.GoodPsi x ψ → selfDual x ψ = WeilDeligneTheory.sd x ψ
  different : (∃ D, GeneralLinearForms.RankinSelbergDefinitions.IsDif (k := x.k) D) ∧ ∀ D, GeneralLinearForms.RankinSelbergDefinitions.IsDif D → ‖GeneralLinearForms.RankinSelbergDefinitions.pv x.v D.val‖ = (x.q : ℝ) ^ nPsi x (psi x)
  generic n (π : Irr x.v n) ψ : π.Generic (complexChar x ψ) ↔ AutomorphicRepresentationsGL.Generic (underlyingRep π) ψ
  zeta n (π : Irr x.v n) ψ β β' P : WeilDeligneTheory.GoodPsi x ψ → π.StandardFactors (selfDual x ψ) (complexChar x ψ) β β' P → IsGodementJacquetFactors x ψ (underlyingRep π) (AutomorphicTensorProduct.eulerPolynomial₂ β) (AutomorphicTensorProduct.eulerPolynomial₂ β') P

variable {p : Nat.Primes} (i : Qb →+* PadicAlgCl p)
structure Parameters : Prop where
  left (φ : Par x) : (∃! θ, DualOf i θ φ) ∧ ∀ θ, DualOf i θ φ → IsParameter (parameterDim φ) θ
  right n (θ : CompletionLanglandsSubgroup (emb x i) → ℂ) : IsParameter n θ → ∃! φ, DualOf i θ φ
  operations θ θ' (φ φ' : Par x) : DualOf i θ φ → DualOf i θ' φ' →
    DualOf i (θ + θ') (φ + φ') ∧ DualOf i (θ * θ') (tenP φ φ') ∧ DualOf i (dual θ) (dualP φ) ∧ ∀ r : ℝ, DualOf i (nu r * θ) (shift r φ)

variable {x} in
def AreFactors (φ : Par x) (β : Multiset ℂ) (P : ℂ → ℂ) : Prop := 0 ∉ β ∧ ∀ s, eulerFactorPolynomial β (qs x.v s) = ParameterLFactorInv φ s ∧ P s = epsPsi x (psi x) φ s
variable {x} in
structure IsExponent (φ : Par x) (c : ℕ) : Prop where
  artin : (∃ V : WeilDeligneRep₂ x.k x.P ℂ (parameterDim φ), V.par = φ) ∧ ∀ n (V : WeilDeligneRep₂ x.k x.P ℂ n), V.par = φ → IsArtinExponent V c
  epsilon : epsPsi x (psi x) φ (1 / 2) ≠ 0 ∧ ∀ s, epsPsi x (psi x) φ s = epsPsi x (psi x) φ (1 / 2) * (x.q : ℂ) ^ ((c + nPsi x (psi x) * parameterDim φ) * (1 / 2 - s))
  character (χ : x.Kˣ →* ℂˣ) : Continuous χ → φ = WeilDeligneTheory.parameterOfQuasicharacter x χ → c = WeilDeligneTheory.cond x χ

structure OfParameters (ε : Constants) : Prop where
  factors θ (φ : Par x) : DualOf i θ φ → (∃ β P, Factors x.v ε θ β P) ∧ ∀ β P, Factors x.v ε θ β P ↔ AreFactors φ β P
  conductors θ (φ : Par x) β P : DualOf i θ φ → Factors x.v ε θ β P → ∃ c : ℕ, conductor θ β = c ∧ IsExponent φ c
  constants d (σ : Weil (emb x i) → ℂ) : Automorphic.IsChar d σ → ∃ η, WeilDeligneTheory.IsCh x.k x.P d η ∧ (∀ (w : Weil (emb x i)) g, Over i w g → σ w⁻¹ = η g) ∧
    (ε (emb x i) σ : ℂ) = WeilDeligneTheory.deligneEpsilon x (psi x) (WeilDeligneTheory.sd x (psi x)) (η * WeilDeligneTheory.nrm x.k x.P (1 / 2))

variable {x} in
abbrev recOf {n : ℕ} (π : Irr x.v n) : Par x := AutomorphicRepresentationsGL.rec' x (Fin n) (underlyingRep π)
structure OfRepresentations (ε : Constants) (par : Map x.v (emb x i)) : Prop where
  dualOfParameter n (π : Irr x.v n) : DualOf i (par π) (recOf π)
  standard n (π : Irr x.v n) : ∃ β β' P P', Factors x.v ε (par π) β P ∧ Factors x.v ε (dual (par π)) β' P' ∧ AreFactors (recOf π) β P ∧ AreFactors (dualP (recOf π)) β' P' ∧
    π.StandardFactors (WeilDeligneTheory.sd x (psi x)) (complexChar x (psi x)) β β' P ∧ IsGodementJacquetFactors x (psi x) (underlyingRep π) (AutomorphicTensorProduct.eulerPolynomial₂ β) (AutomorphicTensorProduct.eulerPolynomial₂ β') P
  level m (π : Irr x.v (m + 1)) : AutomorphicRepresentationsGL.Generic (underlyingRep π) (psi x) → ∃ c, π.HasLevel c ∧ IsExponent (recOf π) c
  pairs n m (π : Irr x.v n) (π' : Irr x.v m) : ∃ β β' P P', Factors x.v ε (par π * par π') β P ∧ Factors x.v ε (dual (par π * par π')) β' P' ∧
    AreFactors (tenP (recOf π) (recOf π')) β P ∧ AreFactors (dualP (tenP (recOf π) (recOf π'))) β' P' ∧
    (AutomorphicRepresentationsGL.Generic (underlyingRep π) (psi x) → AutomorphicRepresentationsGL.Generic (underlyingRep π') (psi x) → ∀ Q Q' E, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (underlyingRep π) (underlyingRep π') (psi x) Q Q' E ↔ Q = AutomorphicTensorProduct.eulerPolynomial₂ β ∧ Q' = AutomorphicTensorProduct.eulerPolynomial₂ β' ∧ E = P) ∧
    ∀ (le : m ≤ n) ϖ, RamanujanSelberg.Unif x.v ϖ → π.Tempered → π'.Tempered → π.Rankin (WeilDeligneTheory.sd x (psi x)) (complexChar x (psi x)) ϖ le π' β P

def Result : Prop := ∀ x : Pt, Words x ∧ (∃ (p : Nat.Primes) (i : Qb →+* PadicAlgCl p), Induces x i) ∧ ∀ (p : Nat.Primes) (i : Qb →+* PadicAlgCl p), Induces x i → Parameters x i ∧
  (∃ a, ∃ (ε : Constants) (par : Map x.v (emb x i)), IsLocal a ε par) ∧ (∀ ε : Constants, IsDeligneLanglands ε → OfParameters x i ε) ∧
  ∀ a (ε : Constants) (par : Map x.v (emb x i)), IsLocal a ε par → OfRepresentations x i ε par

end LocalLanglandsTheory.LocalFactorsConductors
