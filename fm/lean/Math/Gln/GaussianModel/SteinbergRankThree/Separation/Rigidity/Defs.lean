import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Order.Filter.SmallSets

namespace SteinbergRankThree.Separation
open Filter Topology
open scoped MatrixGroups

variable {H P : Type*} [Group H] [MulAction H P]

structure IsNear (R : P → P → Prop) (σ : Equiv.Perm P) (O C V : Set H) : Prop where
  comm (g : H) (x) : σ (g • x) = g • σ x
  step {x y} : R x y → ∀ c ∈ C, ∃ e ∈ V, R (c • x) (e • c • y)
  next {x y} : R x y → ∃ e ∈ V, R (σ x) (e • σ y)
  free {x y} : R x y → ∀ e ∈ O, R x (e • y) → e ∈ V

def Rigid : Prop := ∀ (ι : Type) [Finite ι], ∃ C : Set (ι → SL(3, ℝ)), IsCompact C ∧ ∀ O ∈ 𝓝 (1 : ι → SL(3, ℝ)), ∀ O' ∈ 𝓝 (1 : ι → SL(3, ℝ)), ∃ V ∈ 𝓝 1,
  ∀ (P : Type 1) [MulAction (ι → SL(3, ℝ)) P] (R : P → P → Prop) (σ), IsNear R σ O C V → ∀ x y, R x y →
    ∃ u ∈ O', ∀ (g : ι → SL(3, ℝ)) (n : ℕ), ∃ e ∈ O', R (g • (σ ^ n) x) (e • g • u • (σ ^ n) y)

end SteinbergRankThree.Separation
