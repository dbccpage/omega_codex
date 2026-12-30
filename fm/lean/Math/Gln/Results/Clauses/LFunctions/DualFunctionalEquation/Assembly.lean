import Gln.Results.Clauses.LFunctions.DualFunctionalEquation.Pure
import Gln.Results.Clauses.LFunctions.DualFunctionalEquation.GeometricDual
import Gln.Results.Clauses.LFunctions.DualFunctionalEquation.Semisimple
import Gln.Results.Clauses.LFunctions.DualFunctionalEquation.WeightMonodromy
import Gln.Results.Clauses.GaloisRepresentations.PureRepresentations.TateTwists
import Gln.Results.Clauses.GaloisRepresentations.PureRepresentations.WeightMonodromy
import Gln.GaussianModel.RankTwo.CombinedTheorems

set_option autoImplicit false

namespace MainClauses.ArithmeticGeometry.DualFunctionalEquation

theorem functionalEquation_of (main : PureMotives) (recip : IsobaricReciprocity) (aut : SerreFactorsAreAutomorphic) (art : ArtinConductor)
    (serre : SerrePolesOfExact) (poles : Poles) : FunctionalEquation :=
  have one := pure st_geometric LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal Collection.Top.langlandsGroup.2.2.rootNumber aut art serre main.2.2.2.1
  ⟨main.1, main.2.1, main.2.2.1, poles.1, one, mixed st_geometric one recip LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal⟩

theorem pureWeilDeligne_of (main : PureMotives) (wm : ReciprocityAllWeights.WeightMonodromy₂.WeightMonodromy) : PureWeilDeligne :=
  monodromy main.2.2.2.1 PureGeometricRepresentations.st_geo PureGeometricRepresentations.st_twist wm PureGeometricRepresentations.st_monodromy

end MainClauses.ArithmeticGeometry.DualFunctionalEquation
