import Gln.GaussianModel.RankTwo.SecondReduction.TwoPrimes.ValuationExtension.RetractionInequality.Defs

namespace RankTwoForms.Falls
open GaussianFoundations GaussianFoundations.Galois Maass Surf

class Exact : Prop where
  subsheaf {C A : Ground} (e : C.Hom A) {R : Set Site} (s : Retraction e.emb R) {Y : (Fun A.k).Sub Unit} : On Rᶜ Y → A.S.V.Subsheaf Y →
    C.S.V.Subsheaf (s.upow _ Y : (Fun C.k).Sub Unit)
  le {C A : Ground} (e : C.Hom A) {R : Set Site} (s : Retraction e.emb R) {B : (Fun C.k).Sub Unit} {J : (Fun A.k).Sub Unit} {α} :
    On Rᶜ B → On Rᶜ J → C.S.V.Subsheaf B → A.S.V.const J → Nef α →
      dot α (C.S.poles (s.upow _ (J ⊔ Fun.map e.emb B) : (Fun C.k).Sub Unit)) + dot (e.cl α) (A.S.poles (J ⊓ Fun.map e.emb B)) ≤ dot α (C.S.poles B)

end RankTwoForms.Falls
