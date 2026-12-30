import Gln.Results.Clauses.LFunctions.Varieties.Assembly
import Gln.Results.Clauses.EtaleCohomology.Automorphy.WeilDeligneIndependenceMain
import Gln.Results.Clauses.LFunctions.SerreFactors.PolesConductorMain
import Gln.PadicHodgeTheory.DeRham.Global.Main
import Gln.Reciprocity.FontaineMazur.WeightMonodromy

set_option autoImplicit false

namespace MainClauses.ArithmeticGeometry.Variety

theorem result : Result :=
  ⟨pureMotives.1, pureMotives.2.1, pureMotives.2.2.1,
    hasseWeilSerre_of Etale.weilConjectures Etale.independenceAtEveryPlace pureMotives.2.2.2.2.1 serreFactorsAreAutomorphic artinConductor poles_main.2.1
      FontaineMazurTheory.weightMonodromyForPureRepresentations ReciprocityAllWeights.EtaleCohomologyOfVarieties.WeightMonodromyCohomology.pureAtAllPlaces LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal,
    arithmetic_of GlobalDeRham.arithmeticRepresentationsAreDeRham pureMotives.2.2.2.1 serrePolesOfExact artinConductor isobaricReciprocity⟩

end MainClauses.ArithmeticGeometry.Variety
