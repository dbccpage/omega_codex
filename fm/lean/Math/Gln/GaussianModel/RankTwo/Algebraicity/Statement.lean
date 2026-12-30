import Gln.GaussianModel.RankTwo.Algebraicity.Defs
import Gln.GaussianModel.RankTwo.Multipliers.CentresAndBalls

namespace RankTwoForms.Algebraicity₂
open GaussianFoundations GaussianFoundations.Galois Maass Surf

class TheoremB : Prop where
  out {K F : Ground} (_ : Origin K) {e : K.Hom F} {a D} : HardSubspace₂.HardSubspaces (⊤ : SubField K.k) →
    Nef (a, D) → Nef (a, -D) → Recurrent e (a, D) → Algebraic e D

end RankTwoForms.Algebraicity₂
