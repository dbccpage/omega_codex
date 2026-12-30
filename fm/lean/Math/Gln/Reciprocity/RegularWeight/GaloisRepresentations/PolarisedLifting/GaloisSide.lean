import Gln.Reciprocity.RegularWeight.GaloisRepresentations.FramedDeformations.Main
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LinearPaths.Main
import Gln.Reciprocity.RegularWeight.GaloisCohomology.PoitouTate.Main
import Gln.Reciprocity.RegularWeight.GaloisCohomology.GreenbergWiles.LocalExistence
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeformationPaths.BlockConjugation
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LinearPaths.TransvectionPaths
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeformationPaths.GlobalData
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeformationPaths.GlobalDataStrong
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeformationPaths.TangentBound
import Gln.Functoriality.SmallRank.Assembly.TensorProduct.FromCohomology
section

namespace FramedDeformation
theorem goodDgp : GtSt.GoodDecompositionGroups := fun l _ F T c v hF _ hT hc => good_decompositionGroup l F T c hF hT hc v
theorem gTop_of (hT : T.TanBd) (hF : PolarisedDeformation.K.Fl) : T.GTop :=
  globalSetup_holds globalPatchedRing_holds pathEx_holds existsTaylorWilesPrimes_holds locEx_holds (offFam_holds elemPath_holds)
    (chainEx_holds hT linPath_holds) hF LinearPaths.tower_holds goodDgp
theorem gTop2_of_tangentBound (hT : T.TanBd) (hF : PolarisedDeformation.K.Fl) : T.StrongGlobalData :=
  strongGlobalSetup_holds globalPatchedRing_holds pathEx_holds existsTaylorWilesPrimes_holds locEx_holds (offFam_holds elemPath_holds)
    (chainEx_holds hT linPath_holds) hF LinearPaths.tower_holds goodDgp
end FramedDeformation
end
section

namespace FramedDeformation
theorem gTop : T.GTop := gTop_of tanBd_holds AutomorphicTensorProduct.TensorProductFromCohomology.fieldConstructions_unconditional
theorem gTop2_holds : T.StrongGlobalData := gTop2_of_tangentBound tanBd_holds AutomorphicTensorProduct.TensorProductFromCohomology.fieldConstructions_unconditional
end FramedDeformation
end
