import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Boxes.Main
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Holder.LipschitzBumps
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Holder.Main
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Main

namespace SteinbergRankThree.Descent
open Tower

theorem Base.Ruling.hasTowers {G : Maass.HaarGroup} [HasBumps G] {B : Base G} (R : B.Ruling) {L : RankTwoForms.Ground} (f : R.ground.Hom L) : HasTowers L := by
  obtain ⟨M, holder, ample, -⟩ := exists_members R Set.countable_empty (by simp)
  exact Axioms.hasTowers ⟨M, holder, R.blocks M ample⟩ f

end SteinbergRankThree.Descent
