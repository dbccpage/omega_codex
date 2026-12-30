import Gln.Results.Clauses.LFunctions.Poles.Statement

set_option autoImplicit false

open NumberField Complex

namespace MainClauses.ArithmeticGeometry

def OrderLeOne (f : ℂ → ℂ) : Prop := ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, ∀ s, ‖f s‖ ≤ K * Real.exp (‖s‖ ^ (1 + δ))

def Grand.St_euler : Prop := GrandRiemannWithPoles → ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (A : AutomorphicTensorProduct.Isob k),
  (∀ v, SymmetricPowerDeduction.Loc.parameterDim (LocalLanglandsTheory.finiteParameter (WeilDeligneTheory.ptV k v) A) = AutomorphicTensorProduct.rank A ∧ ∀ a ∈ LocalLanglandsTheory.finiteParameter (WeilDeligneTheory.ptV k v) A, a.2 = 0) →
  ∃ M : ℝ, ∀ s a : ℂ, 2 ≤ s.re → HasProd (fun v => (LocalLanglandsTheory.localLFactorInv A v s)⁻¹) a → ‖a‖ ≤ M

def Grand.St_order : Prop := ∀ (μ : Multiset ℂ) (T : Multiset ℝ) (C M : ℝ) (η : ℂ) (Λ f : ℂ → ℂ), (∀ x ∈ μ, 0 ≤ x.re) → 0 < C → ‖η‖ = 1 →
  (∀ s, Λ s = η * starRingEnd ℂ (Λ (1 - starRingEnd ℂ s))) → RankinSelbergTheory.Poly f →
  (∀ s : ℂ, 2 ≤ s.re → ‖f s‖ ≤ M * ‖(T.map fun τ : ℝ => s - 1 - τ * I).prod‖) →
  (∀ s : ℂ, 0 < s.re → Λ s = f s * (C : ℂ) ^ (s / 2) * (T.map fun τ : ℝ => s - τ * I).prod * (μ.map fun x => Gammaℝ (s + x)).prod) →
  ∀ x : ℝ, OrderLeOne fun s => Λ (s + x) / (C : ℂ) ^ ((s + x) / 2)

end MainClauses.ArithmeticGeometry
