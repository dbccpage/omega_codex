import Gln.GaussianModel.QuaternionForms.Ramification.Defs

namespace QuaternionForms.Local
open Subgroup

variable {D : Type*} [Group D] [TopologicalSpace D]

structure SquareData (R : ℝ → Subgroup D) (n n₀ : ℕ) (s₀ : ℝ) (H A J : Subgroup D) : Prop where
  isOpen : IsOpen (H : Set D)
  le_left : H ≤ A
  le_right : A ≤ J
  le_inertia : J ≤ R 0
  normal_left : J ≤ normalizer (H : Set D)
  normal_right : J ≤ normalizer (A : Set D)
  index : H.relIndex J ≤ n
  below : Below (up R J) H s₀
  abelian : ∀ a ∈ A, Centralises a A H
  witness : ∃ (W : Subgroup D) (b : ℝ), A ≤ normalizer (W : Set D) ∧ n₀ ≤ W.relIndex A ∧ n₀ ≤ b ∧ OneBreak (up R A) W b

end QuaternionForms.Local
