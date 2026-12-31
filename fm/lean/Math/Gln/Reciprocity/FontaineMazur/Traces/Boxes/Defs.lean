import Gln.Reciprocity.FontaineMazur.Traces.Model

noncomputable section

open CatZeroCone EuclideanCone
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Traces

variable {Ω V : Type} [Finite Ω] [Nonempty Ω] [AddCommGroup V]

@[simps] def shear (T : V → V) : Equiv.Perm (V × V) where
  toFun v := (v.1 + T v.2, v.2)
  invFun v := (v.1 - T v.2, v.2)
  left_inv v := by simp
  right_inv v := by simp

variable [Finite V]

namespace Points

variable (P : Points)

def move (e : Equiv.Perm Ω) (x : P.Point Ω) : ℝ := dist (P.relabel e x) x

def Below (θ : ℝ) (T : V → V) (x y : P.Point V) : Prop :=
  P.move (shear T) (P.sum x y) ≤ θ * ‖P.whole V‖

structure IsBox (θ : ℝ) (x : P.Point V) : Prop where
  nonneg : 0 ≤ θ
  norm_le : ‖x‖ ≤ 2 * ‖P.whole V‖
  zero_below : P.Below θ id 0 x
  below_self : P.Below θ id x x
  below_whole : P.Below θ id x (P.whole V)
  abs_le : |‖x‖ ^ 2 - ⟪x, P.whole V⟫| ≤ θ * ‖P.whole V‖ ^ 2

def rel (x y : P.Point Ω) : ℝ := ⟪x, P.whole Ω⟫ - ⟪x, y⟫

namespace Pairing

variable {P} (β : P.Pairing)

def rel (x y : P.Point Ω) : ℝ := ⟪x, P.whole Ω⟫ - β.pair x y

def Below (θ : ℝ) (T : V → V) (x y : P.Point V) : Prop :=
  ∀ z, |β.pair z (P.relabel (shear T) (P.sum x y)) - β.pair z (P.sum x y)| ≤ ‖z‖ * (θ * ‖P.whole V‖)

class KeepsMass : Prop where
  add_nonpos : ∀ {Ω : Type} [Finite Ω] [Nonempty Ω] (x : P.Point Ω),
    β.pair (P.whole Ω) x + β.pair (P.neg Ω) x ≤ 0

end Pairing

end Points

end FontaineMazurTheory.Traces
