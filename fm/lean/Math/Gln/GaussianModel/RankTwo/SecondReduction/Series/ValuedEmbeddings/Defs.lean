import Gln.GaussianModel.RankTwo.SecondReduction.Series.BoundedFunctions
import Gln.GaussianModel.RankTwo.SecondReduction.Series.ValuedEmbeddings.ValuedSubfields
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Galois.CountableParts
import Gln.GaussianModel.RankTwo.Points.Legs.TaylorSeries

noncomputable section
namespace RankTwoForms.Integers.HugePrime
open GaussianFoundations GaussianFoundations.Galois Maass Points

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings] {W : AllFields τ L}
  (Φ : HugePrime Q W) (F : Far W) {ι α : Type} [Finite ι] {s : α → Type} [∀ a, Finite (s a)]

abbrev named (A : RayPrime → L.Sub ι) : Φ.Star.Sub ι := Φ.diag (Φ.limit.lim fun i => A (Φ.p i))

structure Copy where
  field : SubField Φ.Star
  emb : PartialFieldEmb field F.K
  valued : emb.IsValued
  part : IsPart field
  twists : field.HasTwists

variable {Φ F} in
structure Copy.IsLimitRepresentation (σ : Φ.Copy F) (A : RayPrime → L.Sub ι) : Prop where
  mem : σ.field (Φ.named A)
  eq : σ.emb (Φ.named A) = F.limit.lim fun i => A (F.p i)

end RankTwoForms.Integers.HugePrime
