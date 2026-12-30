import Gln.GaussianModel.Foundations.Graphs.Main
import Gln.GaussianModel.Foundations.MovingDivisors.Main
import Gln.GaussianModel.Foundations.Fibres.Main
import Gln.GaussianModel.Foundations.Integers.Minimality.DivisorDifference

noncomputable section
namespace GaussianFoundations.Moduli.Regular
open Lin.Sub Sheaf Places Filter Topology Set MeasureTheory Graphs

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} (c : Curve L Z) {ι : Type} [Finite ι] {F : L.Sheaf ι} {J : L.Place → ℝ} {s ε : ℝ}

theorem exists_cut (h : c.CurveSheaves F) (r : c.Regular J) (l : sheafCorank F < s + ε) : ∃ J', c.Regular J' ∧
    ∀ᵐ u, J' u ≤ J u ∧ (|share F u - s| < ε → 0 < J u → 0 < J' u) ∧ ∀ a ∈ Ico 0 (J' u), |tail F u a - s| ≤ ε := by
  obtain ⟨J', r', k⟩ : ∃ J', c.Regular J' ∧ ∀ᵐ u, J' u ≤ J u ∧ (s - ε < tail F u 0 → 0 < J u → 0 < J' u) ∧ ∀ a ∈ Ico 0 (J' u), s - ε ≤ tail F u a := by
    obtain m | m := le_or_gt (s - ε) (sheafCorank F)
    · exact ⟨J, r, .of_forall fun u => ⟨le_rfl, fun _ => id, fun _ _ => m.trans (corank_le_tail ..)⟩⟩
    · exact ⟨_, c.C.regularLaws.inf r (c.C.regularLaws.quantile h m), (ae_lt_quantile_iff F).mono fun u e =>
        ⟨inf_le_left, fun a b => lt_min b ((e _ m 0 le_rfl).2 a), fun a b => ((e _ m a b.1).1 (b.2.trans_le inf_le_right)).le⟩⟩
  refine ⟨_, Integers.Minimal.regular_compl r' (Integers.Minimal.regular_support r' (c.C.regularLaws.quantile h l)), ?_⟩
  filter_upwards [k, ae_lt_quantile_iff F, ae_tail_zero F, r.nonneg] with u k e z p
  specialize e _ l 0 le_rfl
  rw [← z, abs_lt]
  by_cases m : 0 < quantile F (s + ε) u
  · rw [indicator_of_notMem (not_not_intro m)]
    exact ⟨p, fun a _ => by linarith [e.1 m], by simp⟩
  · rw [indicator_of_mem m]
    exact ⟨k.1, fun a => k.2.1 (by linarith), fun a b =>
      abs_le.2 ⟨by linarith [k.2.2 a b], by linarith [not_lt.1 (mt e.2 m), antitone_tail F u b.1]⟩⟩

theorem lenMod_near (r : c.Regular J) (h : ∀ᵐ u, ∀ a ∈ Ico 0 (J u), |tail F u a - s| ≤ ε) :
    |lenMod J F - (Nat.card ι - s) * ∫ u, J u| ≤ ε * ∫ u, J u := by
  rw [lenMod, ← integral_const_mul, ← integral_const_mul, ← integral_sub (integrable_lenTo F r.integrable) (r.integrable.const_mul _)]
  refine norm_integral_le_of_norm_le (G := ℝ) (r.integrable.const_mul _) ?_
  filter_upwards [h, r.nonneg] with u h (p : 0 ≤ J u)
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioo 0 (J u)) (f := fun a => Nat.card ι - tail F u a - (Nat.card ι - s)) (C := ε)
    (by simp) fun a m => by simpa [abs_sub_comm] using h a ⟨m.1.le, m.2⟩
  rw [← integral_Ioc_eq_integral_Ioo, integral_sub (integrableOn_sub_tail F _ u _ _) (integrableOn_const (by simp))] at this
  simpa [p, lenTo, mul_comm] using this

theorem exists_divisor (v : L.Place) {I : Type} [Finite I] {ι : I → Type} [∀ i, Finite (ι i)] {F : ∀ i, L.Sheaf (ι i)} (h : ∀ i, c.CurveSheaves (F i))
    (hε : 0 < ε) : ∃ J, c.Regular J ∧ 0 < ∫ u, J u ∧ ∀ i, |lenMod J (F i) - rk (Places.image v (F i)) * ∫ u, J u| ≤ ε * ∫ u, J u := by
  classical
  have := Fintype.ofFinite I
  obtain ⟨J₀, r₀, big⟩ : ∃ J, c.Regular J ∧ ∃ᵐ u, (∀ i, |share (F i) u - share (F i) v| < ε) ∧ 0 < J u := by
    by_cases e : ∃ i, sheafCorank (F i) < share (F i) v
    · obtain ⟨i, e⟩ := e
      obtain ⟨t, l, l'⟩ := exists_between e
      have near : ∀ᶠ u in 𝓝 v, (∀ i, |share (F i) u - share (F i) v| < ε) ∧ t < share (F i) u :=
        (eventually_all.2 fun i => Metric.tendsto_nhds.1 ((continuous_share (F i)).tendsto v) ε hε).and
          (((continuous_share _).tendsto v).eventually_const_lt l')
      refine ⟨_, c.C.regularLaws.quantile (h i) l, (frequently_ae_iff.2 (Measure.measure_pos_of_mem_nhds volume near).ne').mp ?_⟩
      filter_upwards [ae_lt_quantile_iff (F i), ae_tail_zero (F i)] with u e z k using ⟨k.1, (e t l 0 le_rfl).2 (z ▸ k.2)⟩
    · have near i := c.eventually_share (h i)
      obtain ⟨y, f, k⟩ := (c.fine.and (eventually_all.2 near)).exists
      have m := Metric.isOpen_ball (x := (1 : Z)) (ε := 1)
      refine ⟨_, f.regular (.const m.measurableSet Metric.isBounded_ball zero_le_one),
        (f.frequently m.measurableSet (m.measure_ne_zero _ (by simp))).mono fun u p => ⟨fun i => ?_, ?_⟩⟩
      · simpa [k i u (Curve.Point.pure_of_unit p.1).near, (cork_le_share_apply (F i) v).antisymm (not_lt.1 fun l => e ⟨i, l⟩)]
      · simpa [Curve.Point.graph, indicator_of_mem p.2] using p.1
  obtain ⟨J, r, k⟩ : ∃ J, c.Regular J ∧ ∀ᵐ u, ((∀ i, |share (F i) u - share (F i) v| < ε) ∧ 0 < J₀ u → 0 < J u) ∧
      ∀ i ∈ Finset.univ, ∀ a ∈ Ico 0 (J u), |tail (F i) u a - share (F i) v| ≤ ε := by
    induction (Finset.univ : Finset I) using Finset.induction with
    | empty => exact ⟨J₀, r₀, by simp⟩
    | insert i s _ ih =>
      obtain ⟨J, r, k⟩ := ih
      obtain ⟨J', r', k'⟩ := exists_cut c (h i) r ((cork_le_share_apply _ v).trans_lt (lt_add_of_pos_right _ hε))
      refine ⟨J', r', ?_⟩
      filter_upwards [k, k'] with u k k'
      exact ⟨fun a => k'.2.1 (a.1 i) (k.1 a), (Finset.forall_mem_insert ..).2 ⟨k'.2.2, fun j m a b => k.2 j m a ⟨b.1, b.2.trans_le k'.1⟩⟩⟩
  refine ⟨J, r, (integral_pos_iff_support_of_nonneg_ae r.nonneg r.integrable).2
    (pos_iff_ne_zero.2 (frequently_ae_iff.1 (big.mp (k.mono fun _ k a => (k.1 a).ne')))), fun i => ?_⟩
  simpa [share] using lenMod_near c r (k.mono fun _ k => k.2 i (by simp))

theorem le_excess_val {B X : L.Sub ι} (r : c.Reg B) (b : Bdl B) (m : c.C X) (h : ∀ J, c.Regular J → s * ∫ u, J u ≤ excMod J B X) (v) :
    s ≤ exc (val v B) (val v X) := le_of_forall_pos_le_add fun ε hε => by
  obtain ⟨J, j, p, k⟩ := exists_divisor c v (I := Unit) (fun _ => Class.sup _ (Constants.sheaves_sheaf r) (Constants.sheaves_const m)) hε
  have k := (le_abs_self _).trans (k ())
  rw [image_sup, image_sheaf v b, image_sheaf v (c.C.bundle_of_constant m)] at k
  have := (h J j).trans_eq (excMod_eq j.integrable j.nonneg b (c.C.bundle_of_constant m))
  rw [exc, Spec.rk_eq]
  exact le_of_mul_le_mul_right (by linarith) p

end GaussianFoundations.Moduli.Regular
