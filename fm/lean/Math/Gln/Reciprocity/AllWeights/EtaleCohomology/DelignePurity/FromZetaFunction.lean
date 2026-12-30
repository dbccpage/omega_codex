import Gln.Reciprocity.AllWeights.EtaleCohomology.DelignePurity.EigenvalueTheory
import Gln.Reciprocity.AllWeights.EtaleCohomology.DelignePurity.TensorPower
import Gln.Reciprocity.AllWeights.EtaleCohomology.DelignePurity.IntegerCoefficients
import Gln.Reciprocity.AllWeights.Schemes.Bertini.GoodModels
import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.CohomologyStatements
import Gln.Reciprocity.AllWeights.EtaleCohomology.DelignePurity.GoodReduction

noncomputable section

open NumberField IsDedekindDomain AlgebraicGeometry CategoryTheory Limits Filter CharactersWithLocalConditions UnitarySimilitudeShimura

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

theorem delignePurity_of (zeta : ZetaRiemann) : DelignePurity :=
  GoodReductionPurity.purity zeta (fun ℓ _ => EtaleCohomologyTheory.weilCoh ℓ) fun _ _ ι => ⟨etaleTheory ι, fun _ _ _ _ => rfl⟩

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
