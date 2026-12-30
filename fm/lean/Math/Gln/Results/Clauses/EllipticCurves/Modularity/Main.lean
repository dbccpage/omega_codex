import Gln.Results.Clauses.EllipticCurves.Modularity.Assembly
import Gln.Results.Clauses.EllipticCurves.Modularity.TateModuleComparison
import Gln.Results.Clauses.EllipticCurves.Modularity.PotentiallyGoodReduction
import Gln.Results.Clauses.EllipticCurves.Modularity.BadReduction
import Gln.Results.Clauses.EllipticCurves.Modularity.ArtinConductor
import Gln.Results.Clauses.EllipticCurves.Modularity.HodgeTateWeights
import Gln.Results.Clauses.EllipticCurves.Modularity.EulerProduct
import Gln.Results.Clauses.EllipticCurves.Modularity.OverRationals
import Gln.Results.Clauses.LFunctions.Varieties.Main

set_option autoImplicit false

namespace MainClauses.ArithmeticGeometry.Elliptic

theorem result : Result :=
  have h := modularity_of st_bridge st_away st_bad st_conductor st_hodge st_series Variety.result.2.2.2.2 poles_main.2.2.2.2 poles_main.2.1
    Collection.Top.reciprocity.1 LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal Collection.Top.langlandsGroup.2.2.rootNumber TotallyRealModularity.CasselmanNewVector₂.epsilonExponentArtinConductor_holds
  ⟨h, st_rational h⟩

end MainClauses.ArithmeticGeometry.Elliptic
