import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.Defs

set_option autoImplicit false

open NumberField Matrix

namespace MainClauses.ArithmeticGeometry.Congruence.Basics
open AutomorphicRepresentation (InfiniteAdeleSpace)

theorem ring_inf (F : Type) [Field F] : IsTopologicalRing (InfiniteAdeleSpace F) := inferInstance
theorem mul_inf (F : Type) [Field F] : ContinuousMul (InfiniteAdeleSpace F) := inferInstance
theorem add_pi (F ι : Type) [Field F] : ContinuousAdd (ι → InfiniteAdeleSpace F) := inferInstance

theorem exp_conj {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (q : GL (Fin n) 𝕜) (X : Matrix (Fin n) (Fin n) 𝕜) (t : 𝕜) :
    q⁻¹ * (Matrix.isUnit_exp (t • X)).unit * q = (Matrix.isUnit_exp (t • ((q⁻¹).val * X * q.val))).unit := by
  refine Units.ext ?_
  show (q⁻¹).val * NormedSpace.exp (t • X) * q.val = NormedSpace.exp (t • ((q⁻¹).val * X * q.val))
  rw [← Matrix.exp_units_conj', Matrix.mul_smul, Matrix.smul_mul]

end MainClauses.ArithmeticGeometry.Congruence.Basics
