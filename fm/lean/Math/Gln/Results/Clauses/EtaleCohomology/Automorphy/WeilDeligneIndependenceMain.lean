import Gln.Results.Clauses.EtaleCohomology.Automorphy.WeilDeligneIndependence
import Gln.Results.Clauses.GaloisRepresentations.PureRepresentations.Main
import Gln.Results.Clauses.LFunctions.Poles.Main

set_option autoImplicit false

namespace MainClauses.ArithmeticGeometry.Etale

theorem independenceAtEveryPlace : IndependenceAtEveryPlace :=
  independenceAtEveryPlace_of pureMotives.2.2.2.2.1 poles_main.2.2.2.2 Collection.Top.reciprocity.1 LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal
    Collection.Top.langlandsGroup.2.2.rootNumber

end MainClauses.ArithmeticGeometry.Etale
