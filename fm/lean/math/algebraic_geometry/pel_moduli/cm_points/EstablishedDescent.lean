import algebraic_geometry.pel_moduli.cm_points.Descent
import arithmetic_geometry.descent.cm_variety.Abelian
import arithmetic_geometry.descent.cm_variety.Moduli

/-! # Established Descent -/

namespace OAI.AlgebraicGeometry.PELModuli.CMPoints.EstablishedDescent

/-! Apply the proved CMAbelianVariety theorems with their full arithmetic-model and
actual moduli-point conclusions. -/

theorem abelian_descent : Descent.AbelianInput :=
  ArithmeticGeometry.Descent.CMVariety.Abelian.cm_abelian_variety_has_number_field_model

theorem moduli_descent : Descent.ModuliInput :=
  ArithmeticGeometry.Descent.CMVariety.Moduli.Abelian.cm_moduli_point_is_algebraic

end OAI.AlgebraicGeometry.PELModuli.CMPoints.EstablishedDescent
