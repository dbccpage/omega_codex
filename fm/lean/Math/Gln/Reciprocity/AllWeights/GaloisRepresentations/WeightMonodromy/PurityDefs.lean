import Mathlib

open Matrix

namespace ReciprocityAllWeights.WeightMonodromy₂

variable {k n : Type} [Field k] [Fintype n] [DecidableEq n]

noncomputable def weightPart (Φ : Matrix n n k) (Q : ℕ) (m : ℤ) : Submodule k (n → k) :=
  ⨆ α ∈ {α : k | ∀ e : k →+* ℂ, ‖e α‖ ^ 2 = (Q : ℝ) ^ m}, Module.End.maxGenEigenspace Φ.mulVecLin α

def IsPure (Φ N : Matrix n n k) (Q : ℕ) (w : ℤ) : Prop :=
  ⨆ i : ℤ, weightPart Φ Q (w + i) = ⊤ ∧ ∀ i : ℕ, Set.BijOn (N ^ i).mulVec (weightPart Φ Q (w + i)) (weightPart Φ Q (w - i))

end ReciprocityAllWeights.WeightMonodromy₂
