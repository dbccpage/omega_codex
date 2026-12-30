import Gln.Results.Clauses.LFunctions.SerreFactors.Main
import Gln.Results.Clauses.LFunctions.SerreFactors.Poles
import Gln.Results.Clauses.LFunctions.SerreFactors.Conductor
import Gln.Results.Clauses.LFunctions.Poles.Main
import Gln.Functoriality.SmallRank.EllipticCurves.Conductor.LevelEqualsConductor

set_option autoImplicit false

namespace MainClauses.ArithmeticGeometry

theorem serrePolesOfExact : SerrePolesOfExact :=
  Factor.polesOfExact Factor.away Factor.involution Factor.embeddings Factor.unique LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal
    Collection.Top.langlandsGroup.2.2.rootNumber poles_main.2.1 poles_main.2.2.2.2

theorem serrePoles : SerrePoles :=
  Factor.polesIrreducible serrePolesOfExact Collection.Top.reciprocity.1 Collection.Top.reciprocity.2.2.2.2.1 Collection.Top.reciprocity.2.2.2.2.2

theorem artinConductor : ArtinConductor := Factor.conductor TotallyRealModularity.CasselmanNewVector₂.epsilonExponentArtinConductor_holds

theorem serre_main : SerreFactors ∧ SerrePoles ∧ ArtinConductor ∧ SerreFactorsOfExact ∧ SerreFactorsAreAutomorphic ∧ SerrePolesOfExact :=
  ⟨serreFactors, serrePoles, artinConductor, serreFactorsOfExact, serreFactorsAreAutomorphic, serrePolesOfExact⟩

end MainClauses.ArithmeticGeometry
