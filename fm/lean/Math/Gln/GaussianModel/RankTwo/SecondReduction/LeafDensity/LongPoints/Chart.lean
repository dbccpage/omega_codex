import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.LongPoints.Main
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.LargePrime.Main
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Cover.Torsion

namespace RankTwoForms.Integers.Dense
open GaussianFoundations Maass Lattices Planes Points Filter MeasureTheory

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {Θ : Integers.Theta L} {F : Far W} [F.Principal] [Countable F.I] {Q : Square Θ} [Q.Crossings]
  [Q.Taylor] [Q.Reciprocity] {Y : Coordinate W} [Q.HasMembers Y] {P : F.Chart} {x : Orbits.Row ℕ P.low} {c η : ℝ}

theorem eventually_integral_boxLaw_le (u : F.HasUnit Q c) (d : Disjoint P.low.sites Y.sites) (pt : ∀ k i, x.pt k i = k * intEmb (F.p i.1).gen / P.c i.1) (m : Member) (n : ℕ) (e : 0 < η) :
    ∀ᶠ s in atTop.comap Leg.toReal, ∀ᶠ R in atTop, ∫ g, dist (x.jets (Fin n) (fun k => F.value Y.toRules (F.fixed g k) (m * Member.ofLegs 1 s)) n)
      ((ValuedField.red (markedPointValue F Y.toRules g (m * Member.ofLegs 1 s))).pow (Fin n)) ∂boxLaw 0 R 1 ≤ η := by
  obtain ⟨_, -, _, h⟩ := Far.exists_bounds_member Y.toRules
  obtain ⟨B, -, -, h⟩ := h m.g (m.pos 0) (m.pos 1)
  have h (s : {s : Leg // (1 : ℝ) ≤ s}) := h P.toPolys (m := m * Member.ofLegs 1 s) d (by simp) (by simp) (by simpa [m.pos] using s.2)
  have r m g : Far.rank (F.value Y.toRules · m) g = 1 / 2 := by simp only [Far.rank, Far.value, F.rk_member, tendsto_const_nhds.limUnder_eq, sub_half]
  refine eventually_integral_boxLaw_le_of_circles (Y := Y) (m := m) (b := B.b) u ⟨fun y => ?_, fun M => ?_, fun M η p => by norm_num [Orbits.totalRankDeviation, Far.value, p.le]⟩ n e
  · simpa only [r] using Far.Chart.circle (h y.1) pt y.2
  · filter_upwards [Ioc_mem_nhdsGT (B.order_pos M one_pos)] with ε l D t k y θ
    simpa only [r] using Far.Chart.integral_fixed (h y.1) pt one_pos (t.mono l.2) k y.2 θ

end RankTwoForms.Integers.Dense
