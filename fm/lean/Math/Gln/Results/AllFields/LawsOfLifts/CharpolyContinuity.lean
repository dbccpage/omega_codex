import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Topology.Instances.Matrix

set_option autoImplicit false

open Matrix

namespace SectionsAndComplements.Close.LawsOfLifts.Tr
variable {X : Type} [TopologicalSpace X] {n : ℕ} {A B : X → Matrix (Fin n) (Fin n) ℂ} (a : Continuous A)
include a

theorem continuous_product (b : Continuous B) : Continuous fun x => A x * B x := a.matrix_mul b

theorem continuous_charpoly (z : ℂ) : Continuous fun x => (A x).charpoly.eval z := by
  simp only [eval_charpoly]
  exact (continuous_const.sub a).matrix_det

end SectionsAndComplements.Close.LawsOfLifts.Tr
