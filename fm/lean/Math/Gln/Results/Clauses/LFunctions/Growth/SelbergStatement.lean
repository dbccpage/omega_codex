import Gln.Results.Clauses.LFunctions.Growth.Statement

set_option autoImplicit false

open NumberField Filter Complex
open scoped Classical ComplexConjugate

noncomputable section
namespace MainClauses.ArithmeticGeometry.Growth
open LocalLanglandsTheory
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF Isob)

def IsSeries {k : Fld} [NumberField k] (L : AutomorphicTensorProduct.Pl k → ℂ → ℂ) (a : ℕ → ℂ) : Prop :=
  ∀ s : ℂ, 1 < s.re → LSeriesSummable a s ∧ HasProd (fun v => (L v s)⁻¹) (LSeries a s)

structure IsSelberg (k : Fld) [NumberField k] (L : AutomorphicTensorProduct.Pl k → ℂ → ℂ) (T : Multiset ℝ) (n : ℕ) : Prop where
  series : ∃ a, IsSeries L a ∧ ∀ ε : ℝ, 0 < ε → a =O[atTop] fun n => (n : ℝ) ^ ε
  lindelof : ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (∀ s : ℂ, 1 < s.re → HasProd (fun v => (L v s)⁻¹) (f s / (T.map fun τ : ℝ => s - 1 - τ * I).prod)) ∧
    Lindelof fun s => f s / (T.map fun τ : ℝ => s - 1 - τ * I).prod
  member (m) : T = Multiset.replicate m 0 → ∃ F : Selberg, IsSeries L F.a ∧ F.m = m ∧ F.degree = n * Module.finrank ℚ k ∧ F.RiemannHypothesis ∧
    (∃ μ η Λ, Completes L μ T F.conductor η Λ) ∧ ∀ μ C η Λ, Completes L μ T C η Λ → C = F.conductor ∧ F.gamma = μ.map fun x => (1 / 2, x / 2)

def Orthogonality (k : Fld) [NumberField k] : Prop := ∀ (A B : Isob k) (a b : ℕ → ℂ), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit B → IsSeries (localLFactorInv A) a → IsSeries (localLFactorInv B) b →
  MertensSum (fun p => a p * conj (b p)) ((A ×ˢ B).countP fun p => p.1 = p.2)

def Factorisation (k : Fld) [NumberField k] : Prop := ∀ (K : Fld) [NumberField K] (B : Isob K) (b : ℕ → ℂ), AutomorphicTensorProduct.Unit B → IsSeries (localLFactorInv B) b →
  (∃! A : Isob k, AutomorphicTensorProduct.Unit A ∧ IsSeries (localLFactorInv A) b) ∧
  (∀ (A : Isob k) (a : CF k → ℕ → ℂ), IsSeries (localLFactorInv A) b → (∀ π ∈ A, IsSeries (localLFactorInv {π}) (a π)) → ∀ s : ℂ, 1 < s.re → LSeries b s = (A.map fun π => LSeries (a π) s).prod) ∧
  ∀ (K' : Fld) [NumberField K'] (B' : Isob K') (b' : ℕ → ℂ) (π : CF k) (a : ℕ → ℂ), AutomorphicTensorProduct.Unit B' → IsSeries (localLFactorInv B') b' → π.f.Unitary → IsSeries (localLFactorInv {π}) a →
    (∀ s : ℂ, 1 < s.re → LSeries a s = LSeries b s * LSeries b' s) → B = 0 ∨ B' = 0

def SelbergClass : Prop := Words ∧ (∀ (k : Fld) [NumberField k], Families IsSelberg k) ∧ (∃ (k : Fld) (_ : NumberField k), Module.finrank ℚ k = 1) ∧
  ∀ (k : Fld) [NumberField k], Module.finrank ℚ k = 1 → Orthogonality k ∧ Factorisation k

end MainClauses.ArithmeticGeometry.Growth
