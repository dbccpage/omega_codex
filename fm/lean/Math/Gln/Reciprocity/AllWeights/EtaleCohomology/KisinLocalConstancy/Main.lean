import Gln.Reciprocity.AllWeights.EtaleCohomology.KisinLocalConstancy.Correspondence

set_option maxHeartbeats 200000

noncomputable section

open AlgebraicGeometry CategoryTheory Limits UnitarySimilitudeShimura

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

attribute [local irreducible] EtaleCohomologyTheory.W in
theorem localConstancy : LocalConstancy := fun _ _ _ _ ne _ _ _ _ hf i ε => Constancy.exists_corresponds ne hf i ε

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
