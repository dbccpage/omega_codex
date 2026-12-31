import Gln.GaussianModel.Varieties.Transfer.ReductionToLines
import Gln.GaussianModel.Varieties.Pascal.Main
namespace GaussianVarieties.Transfer

theorem steady [Ground] : Steady := fun A => (Ground.tendsto_rank A).imp fun _ h => h.congr fun w => by
  rw [plainRank, rank_map, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, subst]

end GaussianVarieties.Transfer
