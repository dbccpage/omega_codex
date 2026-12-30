import Gln.Reciprocity.RegularWeight.Assembly.Reciprocity.LocalGlobalAtP
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriLevel.IntegralPoints
import Gln.Reciprocity.RegularWeight.Families.PatchedFunctors.OperatorActionUniqueness
namespace ReciprocityAssembly
open RegularReciprocity RegularReciprocity.St
theorem r2c : LocalGlobalSemisimple ∧ LocalGlobalFull ∧ GaloisRepresentationExists ∧ (∀ k, ReciprocityAtAllUnramified k ∧ FontaineMazurExactUnramified k) ∧ LocalGlobalFullAtP :=
  have h := away EichlerShimuraIwahori.V.IwahoriStalkLift.iwahoriEichlerShimuraPackage_holds shVarI
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, localGlobalFullAtP_holds⟩
end ReciprocityAssembly
