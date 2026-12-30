import Mathlib

namespace GaussianFoundations.Lines
variable {α : Type*} [CompleteLattice α]

structure IsFlag (u : ℝ → α) : Prop where
  anti : Antitone u
  top {c : ℝ} : c ≤ 0 → u c = ⊤

def Homogeneous (R X : ℝ → α) (Y : α) : Prop := ∀ t, Y ≤ Y ⊓ R t ⊔ Y ⊓ X t

end GaussianFoundations.Lines
