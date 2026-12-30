import Gln.Results.Clauses.EllipticCurves.ComplexMultiplication.SemisimplicitySteps

set_option autoImplicit false

noncomputable section

open Matrix Map

namespace MainClauses.ArithmeticGeometry.Law

open FontaineMazurTheory.Elliptic

variable {K : Type} [Field K] (W : WeierstrassCurve K)

def Signs (X : Matrix (Fin 2) (Fin 2) ℤ) (s : AlgebraicClosure K) (N : ℕ) : Prop :=
  open scoped Classical in ∃ e : (Fin 2 → ZMod N) →+ Pt W (AlgebraicClosure K), WeierstrassCurve.IsTorsionBasis e ∧
    ∀ (g : Gal(AlgebraicClosure K/K)) (M : GL (Fin 2) (ZMod N)), (∀ v, ptMap W (g : _ →ₐ[K] _) (e v) = e (M.val *ᵥ v)) →
      (g s = s → M.val * Modular.reduce N X = Modular.reduce N X * M.val) ∧ (g s = -s → M.val * Modular.reduce N X = -(Modular.reduce N X * M.val))

def Multiplies (D : ℤ) (s : AlgebraicClosure K) : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] ρ, IsTateRep (ℓ := ℓ) W ρ →
  ∃ Y : Matrix (Fin 2) (Fin 2) ℤ_[ℓ], Y.trace = 0 ∧ Y.det = -D ∧ ∀ g, (g s = s → ρ g * Y = Y * ρ g) ∧ (g s = -s → ρ g * Y = -(Y * ρ g))

def St_level : Prop := ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (e : K →+* ℂ) (α : ℂ), HasComplexMultiplier (W.map e) α →
  W.c₄ ≠ 0 → W.c₆ ≠ 0 → ∃ (X : Matrix (Fin 2) (Fin 2) ℤ) (s : AlgebraicClosure K), X.trace = 0 ∧ X.det ≠ 0 ∧ s ^ 2 = -X.det ∧
    (α ∈ Set.range e ↔ s ∈ Set.range (algebraMap K _)) ∧ ∀ (N : ℕ) [NeZero N], Signs W X s N
def St_limit : Prop := ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (X : Matrix (Fin 2) (Fin 2) ℤ) (s : AlgebraicClosure K),
  X.trace = 0 → (∀ (N : ℕ) [NeZero N], Signs W X s N) → Multiplies W (-X.det) s
def St_special : Prop := HasComplexMultiplier ⟨0, 0, 0, 1, 0⟩ Complex.I ∧
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (e : K →+* ℂ) (α : ℂ), HasComplexMultiplier (W.map e) α →
    W.c₄ = 0 ∨ W.c₆ = 0 → ∃ (D : ℤ) (s : AlgebraicClosure K), D ≠ 0 ∧ s ^ 2 = D ∧ (α ∈ Set.range e ↔ s ∈ Set.range (algebraMap K _)) ∧ Multiplies W D s

end MainClauses.ArithmeticGeometry.Law
