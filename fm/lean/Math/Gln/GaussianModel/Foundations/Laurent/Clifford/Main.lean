import Gln.GaussianModel.Foundations.Laurent.Clifford.Rank
import Gln.GaussianModel.Foundations.CompactLieGroups.RankOne.Main

namespace GaussianFoundations.Laurent
open GaussianFoundations.Lie

theorem Towers.trivial_or_SO3 {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [IsLie G]
    {j : Irrep G → ℂ} (t : Towers G j) (z : Subgroup.center G = ⊥) : Subsingleton G ∨ Nonempty (G ≃ₜ* SpecialOrthogonalThree) :=
  have := t.connected z
  rank_one z (t.proportional z)

end GaussianFoundations.Laurent
