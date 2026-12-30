import Gln.GaussianModel.RankTwo.SignComparison.Defs

namespace RankTwoForms.Same
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Planes Points Descent ValuedField Real

variable {τ : Scale} {L Ω : Lin} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {Y : Coordinate W}
  {R : S.Realises Y} {Θ : Integers.Theta L} (Q : Square Θ) [Q.Crossings] {F : Far W} {f : SitedFieldEmbedding S.const.lin F.K} {good : F.IsGood R f} {E : Coeff S}

def Homogeneous (e : E.Hom (huge good 0).coeff) : Prop := ∃ (σ : SitedFieldEmbedding E.k E.k) (e' : E.Hom (half good).coeff), e'.emb = e.emb.comp σ ∧
  Matches (K := F.K) (K' := F.K) Q e.emb e'.emb (fun A => F.limit.lim fun i => Θ.tr (F.p i).frob (A (-(F.p i).frob)))
    fun A => F.limit.lim fun i => Θ.tr ((F.p i).frob + posn (Leg.real (1 / 2)).log) (A (-(F.p i).frob))

end RankTwoForms.Same
