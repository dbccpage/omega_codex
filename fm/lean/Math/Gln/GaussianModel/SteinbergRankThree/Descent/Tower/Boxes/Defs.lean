import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Ruling
import Gln.GaussianModel.RankTwo.Multipliers.Nagata.TermClasses
import Gln.GaussianModel.RankTwo.Multipliers.Jets.Defs

noncomputable section
namespace SteinbergRankThree.Descent.Base
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Hodge Hodge.Variety
open RankTwoForms (Fun)
variable {G : HaarGroup} {B : Base G} (R : B.Ruling) {L : RankTwoForms.Ground}

def Ruling.lift (f : R.ground.Hom L) (u : ℕ → ℕ) (X : Sys B.Ω) : ℕ → Sys (Fun L.k) :=
  RankTwoForms.Nagata.up f fun n => (R.flow.sys (Real.log (u n)) X).map R.emb.toPPoint

end SteinbergRankThree.Descent.Base
