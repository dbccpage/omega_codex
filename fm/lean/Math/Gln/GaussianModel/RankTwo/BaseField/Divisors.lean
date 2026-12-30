import Gln.GaussianModel.RankTwo.Lattices.RayClasses
import Gln.GaussianModel.MaassForms.AdicConstants.LargeMatrices.AllNumberFields

noncomputable section
namespace Maass.AllFields
open GaussianFoundations RankTwoForms
variable {τ : Scale} {L : Lin} [World L] (W : AllFields τ L)

def primes : PrimeDivisors L RayPrime where
  div p := (fldDeg : ℝ) • (W.wide datum.emb).div (some p.ideal)
  div_nonneg _ := smul_nonneg (Nat.cast_nonneg _) ((W.wide _).div_nonneg _)
  divisorDegree_div _ := by simp [Wide.divisorDegree_div, W.unit_wide, fldDeg_pos.ne']
  div_inf h := by
    have := (OrderIso.smulRight (β := L.Div) (Nat.cast_pos (α := ℝ).2 fldDeg_pos)).map_inf
    exact (this ..).symm.trans (by rw [(W.wide _).div_inf (by simpa using RayPrime.ideal_injective.ne h)]; exact smul_zero (fldDeg : ℝ))

theorem primes_div (p) : W.primes.div p = (fldDeg : ℝ) • (W.wide datum.emb).div (some p.ideal) := rfl

end Maass.AllFields
