/-
  CompositionalAssurance.EvaluatedPathKernel
  Formalization of Evaluated Path Kernel (EPK) composition, G1-G3 factorization,
  and exact residual decomposition.

  AuthorityEffect: None.
-/

import CompositionalAssurance.Basic

namespace CompositionalAssurance

set_option linter.unusedVariables false

/-- Discrete trajectory representation with boundary state. -/
structure DiscretePath (α : Type) where
  startState : α
  endState : α
  identifier : Nat
  deriving DecidableEq

/-- Path concatenation over boundary state. -/
def pathConcat {α : Type} (p1 p2 : DiscretePath α) (_h : p1.endState = p2.startState) :
    DiscretePath α :=
  ⟨p1.startState, p2.endState, p1.identifier + p2.identifier⟩

/-- Single-path Evaluated Path Kernel contribution. -/
def pathWeight (evaluator : Bool) (weight : Int) : Int :=
  if evaluator then weight else 0

/-- Evaluated Path Kernel for a pair of boundary states across composed paths. -/
def epkPair (e1 e2 eg : Bool) (w1 w2 : Int) : Int :=
  pathWeight eg (w1 * w2)

/-- Local product kernel. -/
def epkLocal (e1 e2 : Bool) (w1 w2 : Int) : Int :=
  (pathWeight e1 w1) * (pathWeight e2 w2)

/-- Evaluator residual contribution: R_E = Delta_E * w1 * w2. -/
def epkResidual (e1 e2 eg : Bool) (w1 w2 : Int) : Int :=
  (gluingDefect e1 e2 eg) * w1 * w2

/-- Theorem: Local product kernel factors into product of path weights. -/
theorem epkLocal_factors (_e1 _e2 : Bool) (w1 w2 : Int) :
    epkLocal _e1 _e2 w1 w2 = (pathWeight _e1 w1) * (pathWeight _e2 w2) := by
  rfl

/-- Theorem: Evaluator factorization (G3) implies zero residual and exact EPK factorization. -/
theorem epk_factorization_under_G3 (e1 e2 eg : Bool) (w1 w2 : Int)
    (hG3 : eg = (e1 && e2)) :
    epkPair e1 e2 eg w1 w2 = epkLocal e1 e2 w1 w2 := by
  subst hG3
  dsimp [epkPair, epkLocal, pathWeight]
  cases e1 <;> cases e2 <;> simp

/-- Master Identity: Global EPK = Local Factored EPK + Evaluator Residual. -/
theorem epk_residual_decomposition (e1 e2 eg : Bool) (w1 w2 : Int) :
    epkPair e1 e2 eg w1 w2 = epkLocal e1 e2 w1 w2 + epkResidual e1 e2 eg w1 w2 := by
  dsimp [epkPair, epkLocal, epkResidual, pathWeight, gluingDefect]
  cases e1 <;> cases e2 <;> cases eg <;> simp [Int.neg_mul, Int.add_right_neg]

/-- Corollary: Residual vanishes if and only if gluing defect vanishes for non-zero weights. -/
theorem epk_residual_zero_iff_defect_zero (e1 e2 eg : Bool) (w1 w2 : Int)
    (hw1 : w1 ≠ 0) (hw2 : w2 ≠ 0) :
    epkResidual e1 e2 eg w1 w2 = 0 ↔ gluingDefect e1 e2 eg = 0 := by
  dsimp [epkResidual]
  constructor
  · intro h
    have h1 := Int.mul_eq_zero.mp h
    cases h1 with
    | inl hd =>
      have hd2 := Int.mul_eq_zero.mp hd
      cases hd2 with
      | inl hres => exact hres
      | inr h_w1 => contradiction
    | inr h_w2 => contradiction
  · intro h
    rw [h]
    simp

end CompositionalAssurance
