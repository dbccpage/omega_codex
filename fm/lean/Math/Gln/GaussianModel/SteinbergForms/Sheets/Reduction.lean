import Gln.GaussianModel.MaassForms.TwoLegs.FixedLeg.Defs
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Ultrapower

noncomputable section

namespace SteinbergForms.Sheets
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass RankTwoForms ValuedField
open Maass.Legs (CoverPoint)

variable {L K : Lin} [World L] [Tensor K] [ValuedField K] {Θ : Integers.Theta L} {Z : GaussianFoundations.Flow} (N : Cover Θ Z) (e : Maass.PPoint N.field K)

def Flat : Prop := ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (f : Mat ι κ) ⦃X : L.Sub ι⦄, Neutral X → rk (X.map f) ≤ rk ((red (e X)).map f)

variable {N e} in
def Flat.reduce (h : Flat N e) : CoverPoint N K.Res :=
  let x := ((red (K := K)).toPPoint ⊤).comp e fun _ _ _ _ => trivial
  ⟨fun X => red (e X), N.act.constants_le, x.rk_eq, x.le_comap, x.map_perm, fun f _ n =>
    x.map_map_of_rk f (N.act.constants_le n) (h f n)⟩

variable {N e} in
@[simp] theorem Flat.reduce_apply (h : Flat N e) {ι : Type} [Finite ι] (X : L.Sub ι) : h.reduce X = red (e X) := rfl

structure HasFrobenius (φ : Z) : Prop where
  flat : Flat N e
  period : φ ∈ flat.reduce.periods
  length : Z.HasLength flat.reduce.periods (Z.pos φ)
  unramified : flat.reduce.Unramified

end SteinbergForms.Sheets
