import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Basic.ENNReal.Basic
noncomputable section
namespace SteinbergRankThree.Isogeny
open scoped ENNReal

class HasDim (R : Type) [Ring R] where
  dim {M : Type} [AddCommGroup M] [Module R M] : Submodule R M → ℝ≥0∞
  dim_ne_top_of_fg {M : Type} [AddCommGroup M] [Module R M] {A : Submodule R M} : A.FG → dim A ≠ ⊤
  dim_map_add {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (A : Submodule R M) :
    dim (A.map f) + dim (A ⊓ LinearMap.ker f) = dim A
  dim_le_of_fg {M : Type} [AddCommGroup M] [Module R M] {A : Submodule R M} {d} : (∀ B ≤ A, B.FG → dim B ≤ d) → dim A ≤ d
export HasDim (dim dim_ne_top_of_fg dim_map_add dim_le_of_fg)

variable {R M : Type} [Ring R] [HasDim R] [AddCommGroup M] [Module R M]

def realDim (A : Submodule R M) : ℝ := (dim A).toReal

def excess (A B : Submodule R M) : ℝ := realDim (A.map B.mkQ)
