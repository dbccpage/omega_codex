import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Cover.LatticesOnCover
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.LargePrime.FrameSquare
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Functions.SystemDegree

namespace RankTwoForms.Points.Far.Chart
open GaussianFoundations Maass Lattices Planes Filter RankTwoForms.Integers.Orbits

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} [Sheaves L] [Places L] {F : Far W} [F.Principal] [Countable F.I] {A : F.Pt → F.K.Sub Unit} {B : Bounds} {P : F.Chart}

theorem isSurface (h : P.System A B) {S : Set Site} (c : S.Countable) (d : Disjoint P.low.sites S) (o : ∀ z, On S (A z)) :
    (P.cover P.agrees P.origins).IsSurface (fun g a => ValuedField.red (A (F.dir g (P.origin a)))) (P.jets A) (rank A) B.b S where
  countable := c
  disjoint := d
  on_fn _ _ := Galois.Point.on _ (o _)
  on_jets m g := (hasJets h g).on_jets m.cast_nonneg (by simp) fun _ => o _
  system := isSystem h P.origins
  near _ p := mem_of_superset (B.moves_mem p) fun _ m g _ => (Spec.dist_le ..).trans (h.near g _ p m)
  continuous := continuous_jets h
  exc_sup m g _ x := by simpa only [Nat.card_fin] using (hasJets h g).excess_top_jets_sup_le_mul (P.isLimit_low.nonempty_twice c d).some c (fun _ => o _) x

end RankTwoForms.Points.Far.Chart
