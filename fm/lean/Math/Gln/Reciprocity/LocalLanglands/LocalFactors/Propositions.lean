import Gln.Reciprocity.LocalLanglands.LocalFactors.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.Steps

set_option autoImplicit false

open NumberField Complex MeasureTheory

namespace LocalLanglandsTheory.LocalFactorsConductors
open WeilDeligneTheory (Pt Par psi nPsi)
open GeneralLinearForms.Deligne (Weil Constants)
open GeneralLinearForms.LocalBijection (Irr Map IsLocal Factors conductor Corollaries GenericCriterion GenericLevels)
open GeneralLinearForms.LocalLanglandsComparisonSteps (Induces emb Over DualOf underlyingRep)

section
variable {x : Pt} {p : Nat.Primes} (i : Qb →+* PadicAlgCl p)
structure LocalFactorHypotheses (a : Weil (emb x i) →ₜ* x.Kˣ) (ε : Constants) (par : Map x.v (emb x i)) : Prop where
  induces : Induces x i
  loc : IsLocal a ε par
  dualOfIffEq n (π : Irr x.v n) φ : DualOf i (par π) φ ↔ φ = recOf π
  corollaries : Corollaries a ε par
  factors : GeneralLinearForms.LocalBijection.St_factors x.v (emb x i) ε
  generic : GenericCriterion ε par
  levels : GenericLevels ε par
variable (x) in
def Same (ε : Constants) : Prop := ∀ θ (φ : Par x), DualOf i θ φ → (∃ β P, Factors x.v ε θ β P) ∧ ∀ β P, Factors x.v ε θ β P ↔ AreFactors φ β P
end

def St_measure : Prop := ∀ x : Pt, RamanujanSelberg.q x.v = x.q ∧ (∀ μ ψ, GeneralLinearForms.GodementJacquetLocalFactors.IsStandard (v := x.v) μ ψ ↔ μ = WeilDeligneTheory.sd x (psi x) ∧ ψ = complexChar x (psi x)) ∧ (∀ ψ, WeilDeligneTheory.GoodPsi x ψ → selfDual x ψ = WeilDeligneTheory.sd x ψ) ∧
  (∃ D, GeneralLinearForms.RankinSelbergDefinitions.IsDif (k := x.k) D) ∧ ∀ D, GeneralLinearForms.RankinSelbergDefinitions.IsDif D → ‖GeneralLinearForms.RankinSelbergDefinitions.pv x.v D.val‖ = (x.q : ℝ) ^ nPsi x (psi x)
def St_zeta : Prop := ∀ (x : Pt) n (π : Irr x.v n) ψ, (π.Generic (complexChar x ψ) ↔ AutomorphicRepresentationsGL.Generic (underlyingRep π) ψ) ∧
  ∀ β β' P, WeilDeligneTheory.GoodPsi x ψ → π.StandardFactors (selfDual x ψ) (complexChar x ψ) β β' P → IsGodementJacquetFactors x ψ (underlyingRep π) (AutomorphicTensorProduct.eulerPolynomial₂ β) (AutomorphicTensorProduct.eulerPolynomial₂ β') P
def St_parameters : Prop := ∀ (x : Pt) (p : Nat.Primes) (i : Qb →+* PadicAlgCl p) a (ε : Constants) (par : Map x.v (emb x i)), LocalFactorHypotheses i a ε par → Parameters x i
def St_same : Prop := ∀ (x : Pt) (p : Nat.Primes) (i : Qb →+* PadicAlgCl p) a (ε : Constants) (par : Map x.v (emb x i)), Words x → Parameters x i → LocalFactorHypotheses i a ε par → Same x i ε
def St_conductors : Prop := ∀ (x : Pt) (p : Nat.Primes) (i : Qb →+* PadicAlgCl p) a (ε : Constants) (par : Map x.v (emb x i)), Words x → Parameters x i → LocalFactorHypotheses i a ε par → Same x i ε →
  ∀ θ (φ : Par x) β P, DualOf i θ φ → Factors x.v ε θ β P → ∃ c : ℕ, conductor θ β = c ∧ IsExponent φ c
def St_constants : Prop := ∀ (x : Pt) (p : Nat.Primes) (i : Qb →+* PadicAlgCl p) a (ε : Constants) (par : Map x.v (emb x i)), Words x → Parameters x i → LocalFactorHypotheses i a ε par → Same x i ε →
  ∀ d (σ : Weil (emb x i) → ℂ), Automorphic.IsChar d σ → ∃ η, WeilDeligneTheory.IsCh x.k x.P d η ∧ (∀ (w : Weil (emb x i)) g, Over i w g → σ w⁻¹ = η g) ∧
    (ε (emb x i) σ : ℂ) = WeilDeligneTheory.deligneEpsilon x (psi x) (WeilDeligneTheory.sd x (psi x)) (η * WeilDeligneTheory.nrm x.k x.P (1 / 2))
def St_representations : Prop := ∀ (x : Pt) (p : Nat.Primes) (i : Qb →+* PadicAlgCl p) a (ε : Constants) (par : Map x.v (emb x i)), Words x → Parameters x i → LocalFactorHypotheses i a ε par → OfParameters x i ε →
  OfRepresentations x i ε par

end LocalLanglandsTheory.LocalFactorsConductors
