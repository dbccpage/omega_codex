import Gln.GaussianModel.RankTwo.Planes.Defs
import Gln.GaussianModel.RankTwo.Planes.Matrices.Size
import Gln.GaussianModel.Foundations.Sheaves.Reduction.Main

namespace RankTwoForms.Planes.Degree
open GaussianFoundations Maass Finset
variable {τ : Scale} {L : Lin} [World L] (W : AllFields τ L)

variable {W} in
theorem infty_inf {V} (m : Modulus W V) : W.infty ⊓ V = 0 :=
  let ⟨_, _, l⟩ := m.finite; AllFields.infty_inf_of_le W.infty_inf_div m.nonneg (l.trans_eq smul_sum)

def Divides (V : L.Div) (θ : ℝ) (d : ℤ) : Prop := ∀ ⦃n⦄, (Width.N τ).Ratio n θ → W.Vanishes V fun i => d ^ n i

structure Jets (S : Set Site) (a : ℝ) (n k : ℕ) where
  long : ℤ → L.Map (Fin n) (Fin (k + 1))
  short : ℕ → L.Map (Fin n) Unit
  bdl (t) : Bdl (long t).graph
  mor (ζ : ℕ) : (short ζ).Mor 0 fun _ => (n * a * (Real.log ζ + Real.log 2)) • W.infty
  injective {Z : Finset ℕ} {x} : n ≤ #Z → (∀ ζ ∈ Z, short ζ x = 0) → x = 0
  taylor {t : ℤ} {ζ : ℕ} {V} {Y : L.Sub Unit} : Modulus W V → Divides W V (k * a) (ζ - t) → On S Y →
    (red V (short ζ).graph).relImage (red V ((long t).preimage (Y.pow _))) ≤ red V Y
  interpolate {p : RayPrime} {θ : ℝ} {Z : Finset ℤ} {Y : L.Sub Unit} (X : ℤ → L.Sub Unit) : 0 < θ → n ≤ #Z * (k + 1) →
    (Z : Set ℤ).Pairwise (fun t u => ¬(p : ℤ) ∣ t - u) → On S Y → letI V := power W p θ
    exc (red V (Z.inf fun t => (long t).preimage ((X t).pow _))) ((red V Y).pow _) ≤ (k + 1) * ∑ t ∈ Z, distAt V (X t) Y

end RankTwoForms.Planes.Degree
