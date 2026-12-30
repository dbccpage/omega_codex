import Gln.Results.AllFields.RestrictedTensorProducts.UniversalProperty
import Gln.Results.AllFields.RestrictedTensorProducts.FlathTheorem
import Gln.Results.AllFields.RestrictedTensorProducts.IsotypicModules
import Gln.Results.AllFields.RestrictedTensorProducts.PureVector
import Gln.Results.AllFields.RestrictedTensorProducts.MultilinearMap
import Gln.Results.AllFields.RestrictedTensorProducts.Bijectivity
import Gln.Results.AllFields.RestrictedTensorProducts.LocalGroups
import Gln.Results.AllFields.RestrictedTensorProducts.LocalOperators
import Gln.Results.AllFields.RestrictedTensorProducts.ComponentTransport
import Gln.Results.AllFields.RestrictedTensorProducts.InfinitePlace
import Gln.Results.AllFields.RestrictedTensorProducts.FinitePlace
import Gln.Results.AllFields.RestrictedTensorProducts.StandardModules
import Gln.Results.AllFields.RestrictedTensorProducts.IsomorphicFamilies
import Gln.Results.AllFields.RestrictedTensorProducts.Factorisation
import Gln.Results.AllFields.RestrictedTensorProducts.FlathUniqueness
import Gln.Results.AllFields.RestrictedTensorProducts.Hypotheses

set_option autoImplicit false

namespace MainClauses.ArithmeticGeometry.FlathDecomposition

theorem steps : FlathHypotheses :=
  have i := inputs
  have g := asGlobal restrict generate
  have q := asQuotient localInf liftMaps
  have t := asTransport restrict
  ⟨i.1, i.2.1, i.2.2.1, i.2.2.2.1, i.2.2.2.2.1, i.2.2.2.2.2, q.2.1, q.2.2, restrict, t.1, t.2, standard, recIso, asProject isotypic localInf liftMaps g,
    asProduct dixmier isotypic (asPure density isotypic) build (asBijective density) localInf liftMaps localFin approx g,
    asDetermined localInf restrict generate g⟩

theorem result : Result := ⟨universal, fun F _ _ => ⟨Join.factorisation F steps, fun _ _ _ l => Join.uniqueness F steps l⟩⟩

end MainClauses.ArithmeticGeometry.FlathDecomposition
