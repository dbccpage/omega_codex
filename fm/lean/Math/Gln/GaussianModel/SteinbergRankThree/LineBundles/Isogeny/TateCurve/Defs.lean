import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.TateCurve.ComplexPoints
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.ThetaFunctions
namespace SteinbergRankThree.Isogeny
open Bundles Half
open scoped UpperHalfPlane

class Tate [Datum] extends TatePeriod where
  t : ℚ
  τ : ℍ
  parameter_eq : parameter τ = t
  point : Clˣ → Pt Cl
  uniformises : IsThetaUniformisation (t : Cl) point
  isSystem : IsSystem 1 fun a w => (point w).x a
  isTheta : IsTheta 2 fun w => (point w).η

theorem Tate.sq_ne [Datum] [Tate] : Tate.t ^ 2 ≠ 1 := fun h => parameter_sq_ne Tate.τ (by rw [parameter_eq]; exact mod_cast h)

end SteinbergRankThree.Isogeny
