import Gln.Reciprocity.AllWeights.PadicHodgeTheory.DeRhamComparison.Statement
import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.FinitenessContinuity

set_option maxHeartbeats 200000

noncomputable section

open AlgebraicGeometry

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison



theorem pure_of_clauses (h : DeRhamOverNumberFields) (fields : OverNumberFields) : PureAtAllPlaces := fun k _ X f d hf ℓ _ i r ρ hρ =>
  have : Algebra.IsAlgebraic k CharactersWithLocalConditions.Qb := .tower_top (K := ℚ) k
  have : IsAlgClosure k CharactersWithLocalConditions.Qb := ⟨inferInstance, inferInstance⟩
  ⟨((fields k X f d hf ℓ i).2 r ρ hρ).1, ((fields k X f d hf ℓ i).2 r ρ hρ).2 _
    ((h k X f d hf ℓ i).2 r ρ hρ (IsAlgClosure.equiv k CharactersWithLocalConditions.Qb (AlgebraicClosure k)))⟩

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
