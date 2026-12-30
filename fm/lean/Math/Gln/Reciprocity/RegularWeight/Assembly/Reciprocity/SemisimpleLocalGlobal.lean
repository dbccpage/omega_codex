import Gln.Reciprocity.RegularWeight.Assembly.Reciprocity.OddnessAndSigns
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.SemisimpleCompatibility
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Oddness.DeterminantSign
namespace RegularReciprocity.ReciprocityAssembly₂
open St
theorem localGlobalSemisimple_of (l3 : GaloisRepExistsAlmostEverywhere) (g : WeightedShifting.IwahoriCuspGaloisRepresentation) : LocalGlobal₂.LocalGlobalSemisimple₂ := LocalGlobal₂.localGlobalSemisimpleOfIwahori_holds l3 (LocalGlobal₂.iwahoriLocalGlobalSemisimple_of g)
theorem semisimple_local_global_of_galois_reps (l3 : GaloisRepExistsAlmostEverywhere) (g : WeightedShifting.IwahoriCuspGaloisRepresentation) : LocalGlobalSemisimple ∧ GaloisRepresentationExists := localGlobalSemisimple_of_galoisRepExists l3 (localGlobalSemisimple_of l3 g)
end RegularReciprocity.ReciprocityAssembly₂
