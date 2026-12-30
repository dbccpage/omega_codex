import Gln.Reciprocity.RegularWeight.Assembly.RegularAlgebraic.FromInteriorCohomology
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.Main
import Gln.Reciprocity.RegularWeight.Assembly.Reciprocity.GaloisRepresentationExistence
import Gln.Reciprocity.RegularWeight.Assembly.RegularAlgebraic.PolarisedTwist
import Gln.Reciprocity.RegularWeight.NumberFields.CMFields.ChineseRemainderElement
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace NonPolarizableAndCovers.Fin0
open RegularReciprocity RegularReciprocity.St
variable (rk : WeightedShifting.SiegelBlockStatements.RkW)
include rk
theorem intS_of_rank_pos (s : Prop) : ∀ n, 0 < n → J.InteriorClassesShiftFamilies s n := WeightedShifting.intS_holds s
theorem crystalline_of_spherical_cm : W0.CrisC := FromInteriorCohomology.crystalline_of_spherical_of_interiorCohomology (intS_of_rank_pos rk _)
theorem automorphicPotSemistableCM_holds : J.AutomorphicPotSemistableCM := FromInteriorCohomology.automorphicPotSemistableCM_of_interiorCohomology (intS_of_rank_pos rk _)
theorem geoSt2 : GeometricInRank .pst False 2 ∧ GeometricInRank .dR False 2 := FromInteriorCohomology.geoSt2 (intS_of_rank_pos rk _)
theorem geometric_potCrystalline_rank_two : GeometricInRank .pcr True 2 := FromInteriorCohomology.geoCr (intS_of_rank_pos rk _) 2 (fontaineMazur_below_rank_two _)
theorem geometric_cm_potCrystalline (p1 : W0.PotentialAutomorphyAll .pcr) : W0.GeoC .pcr True := FromInteriorCohomology.geometric_cm_potCrystalline_of_galoisRep (intS_of_rank_pos rk _) ReciprocityAssembly.galoisRepExistsAlmostEverywhere_holds p1
theorem geometric_potSemistable_and_deRham (p1 : W0.PotentialAutomorphyAll .pst) : W0.GeoC .pst False ∧ W0.GeoC .dR False := FromInteriorCohomology.geometric_potSemistable_and_deRham (intS_of_rank_pos rk _) ReciprocityAssembly.galoisRepExistsAlmostEverywhere_holds p1
end NonPolarizableAndCovers.Fin0
end
section
namespace NonPolarizableAndCovers.End
open RegularReciprocity RegularReciprocity.St
theorem rkW : WeightedShifting.SiegelBlockStatements.RkW := by
  intro _ iw F _ _ p _ ι k S w w₀ m J lam X pr prq hy e he b
  obtain ⟨P, P', h1, h2, h3⟩ := IntegralDuality.ProjectionMatrixOfIdempotent.proj_mat _ b p k hy.kpos (IntegralDuality.TraceRankEquality.smulHom e)
    (fun Y hY => IntegralDuality.SkewHermitianLocalSpan.skew_lattice_property_of_ew hy he Y hY) (fun Y hY => IntegralDuality.SkewHermitianLocalSpan.projection_idem hy he Y hY) _
    (IntegralDuality.TraceRankEquality.rank_eq hy ι IntegralDuality.chineseRemainderElementExists_of b he)
  exact ⟨P, P', h1, h2, fun Y hY => h3 Y hY⟩
theorem crystalline_of_spherical_regularAlgebraic : W0.CrisC := Fin0.crystalline_of_spherical_cm rkW
theorem automorphicPotSemistableCM_regularAlgebraic : J.AutomorphicPotSemistableCM := Fin0.automorphicPotSemistableCM_holds rkW
theorem geoSt2 : GeometricInRank .pst False 2 ∧ GeometricInRank .dR False 2 := Fin0.geoSt2 rkW
theorem geometric_potCrystalline_rank_two : GeometricInRank .pcr True 2 := Fin0.geometric_potCrystalline_rank_two rkW
theorem geometric_cm_potCrystalline_of_automorphy (p1 : W0.PotentialAutomorphyAll .pcr) : W0.GeoC .pcr True := Fin0.geometric_cm_potCrystalline rkW p1
theorem geometric_potSemistable_and_deRham (p1 : W0.PotentialAutomorphyAll .pst) : W0.GeoC .pst False ∧ W0.GeoC .dR False := Fin0.geometric_potSemistable_and_deRham rkW p1
end NonPolarizableAndCovers.End
end
