import Gln.Reciprocity.RegularWeight.Assembly.Reciprocity.PotentiallyCrystallineCase
import Gln.Reciprocity.RegularWeight.Assembly.RegularAlgebraic.FromInteriorCohomology
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.Main
import Gln.Reciprocity.RegularWeight.Assembly.Reciprocity.RankTwo
import Gln.Reciprocity.RegularWeight.Assembly.Reciprocity.PolarisedForms
import Gln.Reciprocity.RegularWeight.Assembly.RegularAlgebraic.PolarisedTwist
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
namespace ReciprocityAssembly
open RegularReciprocity RegularReciprocity.St
theorem intS_of_pos : ∀ s n, 0 < n → NonPolarizableAndCovers.J.InteriorClassesShiftFamilies s n := WeightedShifting.interior_of_vanishing van
theorem dsB (s : Prop) : NonPolarizableAndCovers.J.DsB s := NonPolarizableAndCovers.J.dsB_of_interiorClasses s (intS_of_pos s)
theorem l3crisR : GaloisRepresentationCrystalline := l3cris dsB
theorem l3twoR : GaloisRepresentationRankTwo .pst ∧ GaloisRepresentationRankTwo .dR :=
  have g := NonPolarizableAndCovers.FromInteriorCohomology.geoSt2 (intS_of_pos False)
  ⟨ReciprocityAssembly₂.galoisRep_rank_two galoisRepExistsAlmostEverywhere_holds g.1, ReciprocityAssembly₂.galoisRep_rank_two galoisRepExistsAlmostEverywhere_holds g.2⟩
theorem l3pol : GaloisRepresentationPolarised .pst ∧ GaloisRepresentationPolarised .dR := ReciprocityAssembly₂.galoisRep_polarised_potSemistable_and_deRham NonPolarizableAndCovers.Top.polarisedFormDeRham_holds
theorem locSan : LocalComponentsWellDefined := RegularReciprocity.LocalGlobal₂.locSan
theorem topR (pa : W0.PotentialAutomorphyAll .dR) :
    ReciprocityBijection .pst ∧ ReciprocityBijection .dR ∧ RegularGlobalReciprocity .pst ∧ RegularGlobalReciprocity .dR ∧ GaloisRepresentationIrreducible ∧ GaloisRepresentationGeometric .pst ∧ GaloisRepresentationGeometric .dR ∧ PureHodgeTateWeights .dR :=
  reciprocity_main_theorem dsB NonPolarizableAndCovers.FromInteriorCohomology.hI SemistableCompatibility.BlockE.localGlobalIwahoriDefinite_holds pa
end ReciprocityAssembly
