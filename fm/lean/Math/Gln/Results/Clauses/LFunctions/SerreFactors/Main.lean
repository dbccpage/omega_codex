import Gln.Results.Clauses.LFunctions.SerreFactors.UnitaryTwist
import Gln.Results.Clauses.LFunctions.SerreFactors.EulerFactorsAwayFromEll
import Gln.Results.Clauses.LFunctions.SerreFactors.InvolutionsAndEmbeddings
import Gln.GaussianModel.RankTwo.CombinedTheorems

set_option autoImplicit false

namespace MainClauses.ArithmeticGeometry

theorem serreFactorsOfExact : SerreFactorsOfExact :=
  Factor.ofExact Factor.away Factor.involution Factor.embeddings Factor.unique LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal
    Collection.Top.langlandsGroup.2.2.rootNumber Collection.Top.langlandsGroup.2.2.grandRiemann

theorem serreFactorsAreAutomorphic : SerreFactorsAreAutomorphic :=
  Factor.automorphic Factor.away Factor.involution Factor.embeddings Factor.unique LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal Collection.Top.langlandsGroup.2.2.rootNumber

theorem serreFactors : SerreFactors :=
  Factor.irreducible Factor.embeddings Factor.unique Factor.deligne serreFactorsOfExact serreFactorsAreAutomorphic
    Collection.Top.reciprocity.1 Collection.Top.reciprocity.2.2.2.2.1 Collection.Top.reciprocity.2.2.2.2.2

end MainClauses.ArithmeticGeometry
