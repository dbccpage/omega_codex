import Gln.Results.AllFields.AbelianVarieties.CechKernel
import Gln.Results.AllFields.AbelianVarieties.CechClass
import Gln.Results.AllFields.AbelianVarieties.MultiplicationOnCohomology
import Gln.Results.AllFields.AbelianVarieties.TorsionCharacterClasses
import Gln.Results.AllFields.AbelianVarieties.TateModuleDuality
import Gln.Results.AllFields.AbelianVarieties.Projectivity
import Gln.Results.AllFields.AbelianVarieties.Reduction
import Gln.Results.AllFields.AbelianVarieties.InertiaAndWeights
import Gln.Results.AllFields.AbelianVarieties.FormsAndFamilies
import Gln.Results.AllFields.AbelianVarieties.Assembly
import Gln.Results.Clauses.AbelianVarieties.Assembly.ComparisonOfStatements
import Gln.Motives.AbelianVarieties.ClassicalResults.Assembly.MainTheorems.Main

set_option autoImplicit false

namespace MainClauses.ArithmeticGeometry.AbelGeometry

theorem result : Result :=
  have h := MainClauses.ArithmeticGeometry.Field.abelianVarieties.2 AbelianMotives.ClassicalResults₂.PeriodTheorem.faltings
  have one := (h.2 (MainClauses.AbelianCuspForms.twoAdic_hypothesis_of_shtuka_formulation AbelianMotives.ClassicalResults₂.MainTheorems₄.abelian_main_theorem_ell_two)).2
  over_of h.1 one (st_comparison (st_level cechCohomologyIsKernel_holds cechClassAdditiveNatural_holds) st_kill) st_projective st_local st_reduction (st_parts h.1) st_weights (st_forms one)

end MainClauses.ArithmeticGeometry.AbelGeometry
