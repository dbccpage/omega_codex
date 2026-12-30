import Gln.Results.AllFields.Rationality.Main
import Gln.Results.AllFields.Rationality.UniqueModels
import Gln.Results.AllFields.Rationality.ConverseMixedWeights
import Gln.Results.AllFields.Purity.Constituents
import Gln.Results.AllFields.Purity.ArithmeticCriterion

set_option autoImplicit false

namespace SectionsAndComplements.Close.RationalityOfParameters

open MainClauses.ArithmeticGeometry.Purity in
theorem more : UniqueModelsAndConverse :=
  ⟨uniqueModels, converseTraces (st_criterion st_semisimplify st_piece) MainClauses.ArithmeticGeometry.isobaricReciprocity Collection.Top.reciprocity.2.2.2.1⟩

end SectionsAndComplements.Close.RationalityOfParameters
