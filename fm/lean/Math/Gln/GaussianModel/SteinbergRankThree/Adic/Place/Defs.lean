import Gln.GaussianModel.SteinbergRankThree.Adic.DeepReduction
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.PrimePowers

noncomputable section

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Half Filter
open Maass.Reduction.ValuationRanks.Valuations (Numbers numbers spot)

variable [Datum] {τ : Scale} {L : Lin} [World L] (W : AllFields τ L)

abbrev ellSpot : Spot ℚ := spot ⟨ℓ, Fact.out⟩

theorem Place.log_pos : 0 < Real.log ℓ := Real.log_pos (mod_cast one_lt_ell)

def ellDiv : L.Div := Real.log ℓ • W.rat.div ellSpot

theorem ellDiv_eq : ellDiv W = Real.log ℓ • W.splitting.div ⟨ℓ, Fact.out⟩ := rfl

@[simp] theorem ddeg_ellDiv_eq_log : ddeg (ellDiv W) = Real.log ℓ := by simp [ellDiv, Wide.divisorDegree_div]

theorem posDiv_ellDiv : PosDiv (ellDiv W) := ⟨Places.smul_div_nonneg Place.log_pos.le (W.rat.div_nonneg _), by simpa using Place.log_pos⟩

theorem ellDiv_map {L' : Lin} [World L'] (φ : Ext L L') : ellDiv (W.map φ) = φ.div (ellDiv W) := (map_smul φ.div ..).symm

variable [Sheaves L] [Places L]

theorem placeLaw_ellDiv : PlaceLaw (ellDiv W) (placesOf (ellDiv W)) := .of (posDiv_ellDiv W)

def ellNumbers : Numbers (ellDiv W) := (numbers _ W.rat).smul Place.log_pos

structure FieldAt (𝒱 : Ultrafilter ℕ) (v : L.Place) extends ValuedLimit 𝒱 (fun _ => L) fun _ => testAt (ellDiv W) v where
  [adicField : AdicField (τ.outer 𝒱) K]
  deep : Deep W 𝒱 K
  hat_eq : deep.hat = point

attribute [instance] FieldAt.adicField

end SteinbergRankThree
