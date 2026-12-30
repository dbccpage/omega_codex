import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

set_option autoImplicit false

open Matrix Complex

namespace MainClauses.ArithmeticGeometry.AllSums.Cover
variable {X : Type} [TopologicalSpace X] {n : ℕ}

theorem continuous_conj {ρ : X → GL (Fin n) ℂ} (h : Continuous ρ) (a : GL (Fin n) ℂ) : Continuous fun u => (a * ρ u * a⁻¹).val :=
  (continuous_const.matrix_mul (Units.continuous_val.comp h)).matrix_mul continuous_const

theorem continuous_scalar {p : X → ℝ} (h : Continuous p) (t : ℝ) : Continuous fun z => exp ((t * p z : ℝ) * I) • (1 : Matrix (Fin n) (Fin n) ℂ) :=
  ((continuous_ofReal.comp (continuous_const.mul h)).mul continuous_const).cexp.smul continuous_const

end MainClauses.ArithmeticGeometry.AllSums.Cover
