import Gln.Reciprocity.RegularWeight.Assembly.RegularAlgebraic.PolarisedTwist
import Gln.Reciprocity.RegularWeight.AutomorphicForms.NonPolarizable.Main
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableFamilies.TraceForm
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RefinementsAtP.LocalDataOverP
namespace NonPolarizableAndCovers.FromInteriorCohomology
open RegularReciprocity RegularReciprocity.St
theorem hI : ∀ (p : ℕ) [Fact p.Prime], SemistableCompatibility.T.SemistableIntegralPeriods p := fun p _ => SemistableCompatibility.A.intP p
section
variable (h : ∀ n, 0 < n → J.InteriorClassesShiftFamilies True n)
include h
theorem crystalline_of_spherical_of_interiorCohomology : W0.CrisC := NonPolarizableAndCovers.crystalline_spherical (J.dsB_of_interiorClasses _ h)
theorem geoCr (n : ℕ) (f : FontaineMazurBelowRank .pcr n) : GeometricInRank .pcr True n := NonPolarizableAndCovers.Top.geoCr (J.dsB_of_interiorClasses _ h) n f
theorem geometric_cm_potCrystalline_of_galoisRep (l3 : GaloisRepExistsAlmostEverywhere) (p1 : W0.PotentialAutomorphyAll .pcr) : W0.GeoC .pcr True := NonPolarizableAndCovers.Top.geometric_cm_potCrystalline_of_polarisedTwist (J.dsB_of_interiorClasses _ h) l3 p1
end
section
variable (h : ∀ n, 0 < n → J.InteriorClassesShiftFamilies False n)
include h
theorem automorphicPotSemistableCM_of_interiorCohomology : J.AutomorphicPotSemistableCM := NonPolarizableAndCovers.automorphicPotSemistableCM_holds₂ hI SemistableCompatibility.BlockE.localGlobalIwahoriDefinite_holds (J.dsB_of_interiorClasses _ h)
theorem geoSt2 : GeometricInRank .pst False 2 ∧ GeometricInRank .dR False 2 := NonPolarizableAndCovers.geoSt2 hI SemistableCompatibility.BlockE.localGlobalIwahoriDefinite_holds DeRhamReciprocity.Top.potentialAutomorphy_zero_potCrystalline (J.dsB_of_interiorClasses _ h)
theorem geometric_potSemistable_and_deRham (l3 : GaloisRepExistsAlmostEverywhere) (p1 : W0.PotentialAutomorphyAll .pst) : W0.GeoC .pst False ∧ W0.GeoC .dR False :=
  NonPolarizableAndCovers.geometric_potSemistable_and_deRham hI SemistableCompatibility.BlockE.localGlobalIwahoriDefinite_holds DeRhamReciprocity.Top.potentialAutomorphy_zero_potCrystalline (J.dsB_of_interiorClasses _ h) l3 p1
end
end NonPolarizableAndCovers.FromInteriorCohomology
