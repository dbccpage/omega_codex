import Gln.Reciprocity.RegularWeight.Assembly.Reciprocity.GaloisRepresentationExistence
import Gln.Reciprocity.RegularWeight.Assembly.Reciprocity.LocalGlobalZeroMonodromy
import Gln.Reciprocity.RegularWeight.Assembly.Reciprocity.PotentialAutomorphy
import Gln.Reciprocity.RegularWeight.Assembly.Reciprocity.PadicHodgeProperties
import Gln.Reciprocity.RegularWeight.Assembly.Reciprocity.PotentialSemistability
import Gln.Reciprocity.RegularWeight.Assembly.Reciprocity.DegreeShifting
import Gln.Reciprocity.RegularWeight.Assembly.Reciprocity.DeRhamPurity
namespace ReciprocityAssembly
open RegularReciprocity RegularReciprocity.St
theorem r1 : L1 ∧ FontaineMazurPotSemistableCases ∧ FontaineMazurDeRhamCases ∧ GaloisRepExistsConjUnramified ∧ GaloisRepExistsAlmostEverywhere ∧ FontaineMazurPureWeights .pcr ∧ FontaineMazurPureWeights .pst ∧ FontaineMazurPureWeights .dR ∧ FontaineMazurSymmetricMonodromy ∧ GaloisRepresentationCrystalline ∧ GaloisRepPotSemistable ∧
    GaloisRepresentationRankTwo .pst ∧ GaloisRepresentationRankTwo .dR ∧ GaloisRepresentationPolarised .pst ∧ GaloisRepresentationPolarised .dR ∧ LocalGlobalMonodromyZero ∧ LocalComponentsWellDefined ∧ GaloisRepresentationUnique ∧ StrongMultiplicityOneForAttached :=
  ⟨l1, l2.1, l2.2, galoisRepExistsConjUnramified_holds, galoisRepExistsAlmostEverywhere_holds, l4pureD.1, purity_deRham_and_potSemistable.2, purity_deRham_and_potSemistable.1, l4pureD.2, l3crisR, galoisRepPotSemistable_holds, l3twoR.1, l3twoR.2,
    l3pol.1, l3pol.2, lgZero, locSan, ReciprocityAssembly₂.uniqG, ReciprocityAssembly₂.uniqA⟩
end ReciprocityAssembly
