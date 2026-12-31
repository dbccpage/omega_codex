import Gln.GaussianModel.RankTwo.SecondReduction.Series.Sheaves.SpanningGenerators
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Sheaves.BoundedLattice
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Sheaves.BoundedValues
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Minkowski.Main
import Gln.GaussianModel.RankTwo.Square.Interpolation.Main
import Gln.GaussianModel.RankTwo.Square.Division.Main

namespace RankTwoForms.Integers.HugePrime
open GaussianFoundations Maass Square

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings] {W : AllFields τ L}
  (Φ : HugePrime Q W) [GaussianFoundations.Integers.Large L]

instance generates : Φ.Generates where
  out {C d} _ _ _ m c z top a t dis :=
    have top : C (max d 1) = ⊤ := top_unique (top ▸ m (le_max_left ..))
    have p : 0 < max d 1 := by positivity
    (Φ.nonempty_spanning m c z top p a t dis).some.exists_generator m c z top p a t

instance bounds : Φ.Bounds where
  isBounded := isBounded_of_bounded
  isValued := isValued_bounded
  of_ht := bounded_of_ht
  far u a := Φ.bounded_diag_far a u
  generator := Generates.out
  lattice {_ _ F _ k ξ w _ ℓ ρ _} p q l c h u t := by
    simpa [probe, far, Probes.φ, Probes.m] using Φ.exists_lattice ⟨F, k, ξ, w, ℓ, ρ, p, q, l, fun n => (h n).1, fun n => (h n).2.1,
      fun n => le_of_abs_le (h n).2.2.1, t⟩ isValued_bounded c (fun n => (h n).2.2.2) u

end RankTwoForms.Integers.HugePrime
