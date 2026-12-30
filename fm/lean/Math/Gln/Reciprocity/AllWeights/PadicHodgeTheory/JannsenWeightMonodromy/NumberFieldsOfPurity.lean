import Gln.Reciprocity.AllWeights.PadicHodgeTheory.JannsenWeightMonodromy.Statement
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.JannsenWeightMonodromy.PurityAlongEmbedding
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.DeRhamComparison.Statement
import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.FinitenessContinuity

set_option maxHeartbeats 200000

noncomputable section

open NumberField

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

theorem jannsenOverNumberFields_of (tie : LocalGlobalCompatibility.WeilDeligneDefinitionsAgree) (agree : LocalGlobalCompatibility.DeRhamDefinitionsAgree) (dR : DeRhamOverNumberFields) (pure : PureAtAllPlaces) :
    JannsenOverNumberFields := by
  refine ⟨fun k _ X f d h p _ i => ⟨(dR k X f d h p i).1, fun r ρ c => ⟨(dR k X f d h p i).2 r ρ c, (pure k X f d h p i r ρ c).2⟩⟩,
    fun k _ X f d h p _ i r ρ c e => ?_⟩
  have : Algebra.IsAlgebraic k CharactersWithLocalConditions.Qb := .tower_top (K := ℚ) k
  have : IsAlgClosure k CharactersWithLocalConditions.Qb := ⟨inferInstance, inferInstance⟩
  exact isPureAtP_of tie agree (c.continuous h.sp) (IsAlgClosure.equiv k _ _) ((dR k X f d h p i).2 r ρ c _) (pure k X f d h p i r ρ c).2 e

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
