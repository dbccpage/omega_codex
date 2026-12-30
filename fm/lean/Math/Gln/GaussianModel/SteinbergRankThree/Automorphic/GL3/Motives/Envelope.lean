import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.Motives.Defs
import Gln.GaussianModel.RankTwo.BaseField.RayClass.Defs
import Gln.GaussianModel.Foundations.Motives.Readings.Defs

namespace SteinbergRankThree.Full
open GaussianFoundations GaussianFoundations.Integers Filter Automorphic
open GaussianFoundations.Ideles (Place DegOne)

variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {F : Type} [Field F] [NumberField F] {div : Place F → L.Div} {Z : Flow}
  {N : Cover Θ Z}

structure Envelope (P : RayClassTheory.Part div N) where
  Y : Flow
  W : Motivic Y
  H : Subgroup Y
  V : Weil F H
  q : H →ₜ* P.S
  above : Above W.frob H V.Fr
  surjective : Function.Surjective q
  pos_W (g) : W.pos g = Y.pos g
  pos_V (g) : V.pos g = Y.pos g
  pos_q (g) : Z.pos (q g) = Y.pos g
  isConj : ∀ᶠ 𝔭 : DegOne F in cofinite, IsConj (q (V.Fr 𝔭)) (P.Fr 𝔭)

class HasEnvelopes : Prop where
  out {L : Lin} [World L] [Sheaves L] [Places L] [Integers.Large L] [Motives.HasReadings L] {Θ : Integers.Theta L} {F : Type} [Field F] [NumberField F]
    {div : Place F → L.Div} {Z : Flow} {N : Cover Θ Z} (P : RayClassTheory.Part div N) :
    RayClassTheory.HasNumberFields Θ → (∀ n ≠ 0, Nonempty (RayClassTheory.IdeleCode div n)) → Nonempty (Envelope P)

end SteinbergRankThree.Full
