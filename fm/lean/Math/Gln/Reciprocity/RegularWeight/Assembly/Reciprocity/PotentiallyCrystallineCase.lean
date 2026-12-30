import Gln.Reciprocity.RegularWeight.Assembly.Reciprocity.GaloisRepresentationExistence
import Gln.Reciprocity.RegularWeight.Assembly.Reciprocity.PotentialAutomorphy
import Gln.Reciprocity.RegularWeight.AutomorphicForms.AutomorphyLifting.ComparisonPlaces
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.GaloisPoints.NearbyPoints
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.ExactWeights.PolarisedForms
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Oddness.DeterminantSign
namespace ReciprocityAssembly
open RegularReciprocity RegularReciprocity.St
theorem galM_false : W0.GaloisRepOfForms False := ReciprocityAssembly₂.galoisRepOfForms_false galoisRepExistsAlmostEverywhere_holds
theorem liftX1 (d : NormFunctor.DegreeShiftingLocalGlobalCharpoly) : DeRhamReciprocity.AutomorphyLiftingStatement₂ DeRhamReciprocity.potCrystallineLocalTheory False False := NormFunctor.liftOne False galM_false (NormFunctor.C.degreeShiftingWeakening_holds d)
theorem potential_automorphy_of_degreeShifting (d : NormFunctor.DegreeShiftingLocalGlobalCharpoly) : W0.PAs := DeRhamReciprocity.potentialAutomorphy_symmetricType fil galM_false (liftX1 d)
theorem l4pure (d : NormFunctor.DegreeShiftingLocalGlobalCharpoly) : FontaineMazurPureWeights .pcr :=
  ReciprocityAssembly₂.l4pure galoisRepExistsAlmostEverywhere_holds (DeRhamReciprocity.potentialAutomorphy_extension fil galM_false (liftX1 d))
theorem l4sym_of_degreeShifting (d : NormFunctor.DegreeShiftingLocalGlobalCharpoly) : FontaineMazurSymmetricMonodromy := ReciprocityAssembly₂.l4sym galoisRepExistsAlmostEverywhere_holds (potential_automorphy_of_degreeShifting d)
theorem l3cris (w : ∀ s, NonPolarizableAndCovers.J.DsB s) : GaloisRepresentationCrystalline :=
  World.redCris2 W0 basic hodge w0Laws w0Calc w0Red (World.quadBC W0 basic hodge w0Laws w0Calc) galoisRepExistsAlmostEverywhere_holds (NonPolarizableAndCovers.crystalline_spherical (w True))
theorem reciprocity_main_theorem (w : ∀ s, NonPolarizableAndCovers.J.DsB s) (hI : ∀ (p : ℕ) [Fact p.Prime], SemistableCompatibility.T.SemistableIntegralPeriods p) (l : SemistableCompatibility.T.LocalGlobalIwahoriDefinite)
    (pa : W0.PotentialAutomorphyAll .dR) :
    ReciprocityBijection .pst ∧ ReciprocityBijection .dR ∧ RegularGlobalReciprocity .pst ∧ RegularGlobalReciprocity .dR ∧ GaloisRepresentationIrreducible ∧ GaloisRepresentationGeometric .pst ∧ GaloisRepresentationGeometric .dR ∧ PureHodgeTateWeights .dR :=
  ReciprocityAssembly₂.top galoisRepExistsAlmostEverywhere_holds (World.potentialAutomorphyAvoiding_pst pa) (NonPolarizableAndCovers.geometric_potSemistable_and_deRham hI l pa0 (w False) galoisRepExistsAlmostEverywhere_holds (World.potentialAutomorphyAvoiding_pst pa)).2
end ReciprocityAssembly
