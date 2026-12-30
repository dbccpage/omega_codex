import Gln.Results.Clauses.GaloisRepresentations.PureRepresentations.FromSemisimplification
import Gln.Results.Clauses.GaloisRepresentations.PureRepresentations.Subquotients
import Gln.Results.Clauses.GaloisRepresentations.PureRepresentations.TateTwists
import Gln.Results.Clauses.GaloisRepresentations.PureRepresentations.GeometricRepresentations
import Gln.Results.Clauses.GaloisRepresentations.PureRepresentations.FontaineSemisimplification
import Gln.Results.Clauses.GaloisRepresentations.PureRepresentations.SatakeParametersWeights
import Gln.Results.Clauses.GaloisRepresentations.PureRepresentations.WeightMonodromy
import Gln.Reciprocity.AllWeights.Assembly.WeightMonodromy.AllPrimes
import Gln.Reciprocity.LocalLanglands.Compatibility.Prerequisites

set_option autoImplicit false

namespace MainClauses.ArithmeticGeometry.PureGeometricRepresentations

theorem pureMotives_of (recip : IsobaricReciprocity) (serre : SerreFactorsOfExact) (deligne : LocalConstantsAreDeligne) : PureMotives :=
  have pure := pure_of recip st_image st_geo st_above serre st_twist st_members st_monodromy st_par LocalLanglandsTheory.compatibilityPrerequisites_holds.supercuspidalCorrespondence₅ ReciprocityAllWeights.WeightMonodromy₂.weightMonodromy
  ⟨recip.1, deligne,
    fun _ _ π => ⟨fun v => (LocalCoefficients.locF_holds _ _ π.f v).1, fun v => (((LocalCoefficients.locInf _ _ π.f).1 v).1 _).2 rfl, fun v => (((LocalCoefficients.locInf _ _ π.f).2 v).1 _).2 rfl⟩,
    pure, cohomology_of st_image st_geo pure st_twist ReciprocityAllWeights.EtaleCohomologyOfVarieties.delignePurity ReciprocityAllWeights.EtaleCohomologyOfVarieties.cohomologyIsDeRham.2.2.1, geometric_of recip st_image st_geo st_above⟩

end MainClauses.ArithmeticGeometry.PureGeometricRepresentations
