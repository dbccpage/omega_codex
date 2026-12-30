import Gln.GaussianModel.RankTwo.ClozelConjugation
import Gln.Results.Clauses.AutomorphicForms.IsobaricReciprocity.Main
import Gln.Results.Clauses.GaloisRepresentations.WeightMonodromy.Main
import Gln.Results.Clauses.AutomorphicForms.JointSatoTate.Main
import Gln.Results.Clauses.GaloisRepresentations.Artin.Main
import Gln.Results.AllFields.Rationality.IsobaricSums
import Gln.Results.AllFields.Rationality.LanglandsClassification
import Gln.Results.AllFields.Rationality.LanglandsSubrepresentationModels
import Gln.Results.AllFields.Rationality.RestrictedProductExistence
import Gln.Results.AllFields.Rationality.RestrictedProductConjugates
import Gln.Results.AllFields.Rationality.ComponentsAndFinitePart
import Gln.Results.AllFields.Rationality.ConverseArtinType
import Gln.Results.AllFields.Rationality.ClozelConverseAdic

set_option autoImplicit false

namespace SectionsAndComplements.Close.RationalityOfParameters

theorem result : Result :=
  have c := Collection.Top.conjugates
  have rc := Collection.Top.reciprocity.2.2.2.1
  have every := LocalLanglandsTheory.ConjugatesUnderAutComplex.all (LocalLanglandsTheory.ConjugatesUnderAutComplex.henniart LocalLanglandsTheory.ConjugatesUnderAutComplex.psi_exists (LocalLanglandsTheory.ConjugatesUnderAutComplex.epsilon LocalLanglandsTheory.ConjugatesUnderAutComplex.integral) (LocalLanglandsTheory.ConjugatesUnderAutComplex.pairs LocalLanglandsTheory.ConjugatesUnderAutComplex.integral)) LocalLanglandsTheory.ConjugatesUnderAutComplex.induction
  have p := product
  ⟨c.1, sums every c.2.1 c.2.2 rc (choices exists_product p) p (model every c.2.1 socle),
    converseAdic MainClauses.ArithmeticGeometry.WeightMonodromyEveryPrime.result.2 MainClauses.ArithmeticGeometry.isobaricReciprocity rc, converseZero MainClauses.ArithmeticGeometry.Joint.result.1 MainClauses.ArithmeticGeometry.artin_correspondence_holds⟩

end SectionsAndComplements.Close.RationalityOfParameters
