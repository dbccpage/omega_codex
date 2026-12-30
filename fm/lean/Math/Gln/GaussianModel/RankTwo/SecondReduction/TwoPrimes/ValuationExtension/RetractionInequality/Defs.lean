import Gln.GaussianModel.RankTwo.SecondReduction.TwoPrimes.ValuationExtension.Retraction
import Gln.GaussianModel.RankTwo.SecondReduction.TwoPrimes.ValuationExtension.RetractionInequality.OppositeClasses.Defs
import Gln.GaussianModel.RankTwo.BaseChange.ChernClass

namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Surf

class RetractionsFall : Prop extends TrueClasses where
  out {C A : Ground} (e : C.Hom A) {R : Set Site} (s : Retraction e.emb R) {Y : (Fun A.k).Sub Unit} : On Rᶜ Y → A.S.V.Subsheaf Y →
    letI Y' : (Fun C.k).Sub Unit := s.upow _ Y
    C.S.V.Subsheaf Y' ∧ ∀ α a, Nef α → Nef ((a, 0) - α) → dot α (C.S.poles Y') ≤ dot (e.cl α) (A.S.poles Y)

end RankTwoForms
