import Gln.GaussianModel.RankTwo.SecondReduction.PascalLine.Defs
import Gln.GaussianModel.RankTwo.Square.Kernels.Flow
import Gln.GaussianModel.RankTwo.BaseField.Covers.CoverOfIntegers
import Gln.GaussianModel.Foundations.Moduli.Tripod.Basic

noncomputable section
namespace RankTwoForms.Integers
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places Filter
open GaussianFoundations.Moduli (Rough)
open GaussianFoundations.Integers (fieldOf_ext)
variable {L : Lin} [World L] {ι : Type} [Finite ι] {X : L.Sub ι}

namespace Theta
variable (Θ : Theta L)

abbrev trNorm (t : ℝ) : PartialFieldEmb Θ.field L := Θ.tr (t, 0)

theorem trNorm_zero (m : Θ.field X) : Θ.trNorm 0 X = X := Θ.tr_zero m
theorem trNorm_trNorm (t s) (m : Θ.field X) : Θ.trNorm t (Θ.trNorm s X) = Θ.trNorm (s + t) X := by simpa using Θ.tr_tr (t, 0) (s, 0) m

variable {Θ} [Sheaves L] [Places L] (O : Θ.Over)

theorem Over.tr_code_eq_shift (ξ t) : Θ.tr ξ (O.old.A t) = O.old.A (t + ξ.1) := by
  obtain ⟨u, rfl⟩ := O.position_surjective ξ
  rw [← O.act_eq u (O.auxiliary_comparison (O.old.mem t)), O.N.act_theta, O.toLogPosition_fst]

theorem Over.tr_eq_trNorm (ξ) (m : O.old.field X) : Θ.tr ξ X = Θ.trNorm ξ.1 X :=
  fieldOf_ext (Θ.tr ξ) (Θ.trNorm ξ.1) O.auxiliary_comparison O.auxiliary_comparison (fun n => by rw [Θ.tr_neutral _ n, Θ.tr_neutral _ n]) (fun _ => by rw [O.tr_code_eq_shift, O.tr_code_eq_shift]) m

end Theta

structure Pascal.Tangents [Sheaves L] [Places L] {Θ : Theta L} (Q : Square Θ) [Q.Crossings] where
  size : ℕ → ℕ
  V (n) : Rough L (Fin (size n + 1))
  starts (n) : Starts (V n) 0
  old (n) : (V n).In Q.O.old.field.toClass
  sites (n) : ∃ S : Set Site, S.Countable ∧ (V n).In (On S)
  near : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ξ, 0 < Q.unit x → ((V n).map fun X => val x.2 (Θ.trNorm ξ X)).Near ε
  close (ξ) : ∀ ε > 0, ∀ᶠ n : ℕ × ℕ in atTop, (V n.1).Close ε (((V n.2).map (Θ.trNorm ξ ·)).rescale (Real.exp ξ))

theorem Pascal.Tangents.field [Sheaves L] [Places L] {Θ : Theta L} {Q : Square Θ} [Q.Crossings] (T : Tangents Q) (n) : (T.V n).In Θ.field.toClass :=
  (T.old n).map (f := id) fun _ m => Q.O.auxiliary_comparison m

end RankTwoForms.Integers
