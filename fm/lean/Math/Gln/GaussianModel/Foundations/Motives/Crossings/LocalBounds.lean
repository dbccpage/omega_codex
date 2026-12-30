import Gln.GaussianModel.Foundations.Motives.Crossings.Measure

noncomputable section
namespace GaussianFoundations.Crossings
open Filter Topology Rules Square Sheaf GaussianFoundations.Cross Places Graphs MeasureTheory Set Metric
open Zeros (RadonOn)
open scoped Pointwise ENNReal
variable {Z : Flow} {A B C P : Z → ℝ} {a b h ε N : ℝ} {K S T : Set Z} {κ : Measure Z} {z : Z}

theorem exists_within_near (r : RadonOn {1}ᶜ κ) (n : 0 ≤ P) (i : Integrable P κ) (p : 0 < ε) :
    ∃ Q, Zeros.Within {1}ᶜ Q ∧ ∫ z, |P z - Q z| ∂κ < ε := by
  obtain ⟨R, mono, k, all⟩ := exists_rings Z
  have t := tendsto_setIntegral_of_monotone (k · |>.1.measurableSet) mono i.integrableOn
  rw [Measure.restrict_eq_self_of_ae_mem (mem_of_superset r.null fun z m => by simpa using all {z} isCompact_singleton (singleton_subset_iff.2 m))] at t
  obtain ⟨j, l⟩ := (t.eventually (lt_mem_nhds (sub_lt_self _ (half_pos p)))).exists
  obtain ⟨g, one, co, s, b⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen (k j).1 isOpen_compl_singleton (k j).2
  have := isFiniteMeasure_restrict.2 (r.finite co s).ne
  obtain ⟨f, l', i'⟩ := (i.restrict (s := tsupport g)).exists_boundedContinuous_integral_sub_le (half_pos p)
  refine ⟨fun z => max (f z) 0 * g z, ⟨by fun_prop, HasCompactSupport.mul_left co, fun z => mul_nonneg (by simp) (b z).1, tsupport_mul_subset_right.trans s⟩, ?_⟩
  have m := (k j).1.measurableSet
  have i₁ := IntegrableOn.integrable_indicator (i.restrict.sub i').abs co.measurableSet; have i₂ := i.indicator m.compl
  refine (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (i₁.add i₂) (.of_forall fun z => ?_)).trans_lt ?_
  · have n : 0 ≤ P z := n z
    by_cases x : z ∈ tsupport g <;> by_cases y : z ∈ R j
    · simp [x, y, one y]; grind
    · simp [x, y, abs_le]; have := b z
      rcases le_total (f z) 0 with l | l <;> simp [l] <;> and_intros <;> nlinarith [this.1, this.2, neg_abs_le (P z - f z), abs_nonneg (P z - f z)]
    · exact absurd (subset_tsupport _ (by simp [one y])) x
    · simp [x, y, image_eq_zero_of_notMem_tsupport x, abs_of_nonneg n]
  · rw [integral_add' i₁ i₂, integral_indicator co.measurableSet, integral_indicator m.compl]
    dsimp only [Pi.sub_apply, Real.norm_eq_abs] at l' ⊢; linarith [integral_add_compl m i]

variable {L : Lin} [World L] [Sheaves L] [Places L] {c : Curve L Z} [MovingDivisors c] [Graphs c] [GraphBoxes c] {v : L.Place}

theorem regular_within (w : Zeros.Within {1}ᶜ P) : c.Regular fun v => ∫ z, P z ∂c.κ v := by
  have i {P} (w : Zeros.Within {1}ᶜ P) := (integral_total ((crosses_total c).radon.integrable w)).2.1
  refine c.C.regularLaws.closed (i w) fun ε p => ?_
  obtain ⟨Q, q, one⟩ := exists_larger w
  obtain ⟨η, p, small⟩ := exists_pos_mul_lt p (∫ v, ∫ z, Q z ∂c.κ v)
  have w' := w.add (q.smul p.le)
  obtain ⟨C, e, l, l'⟩ := c.square.exists_elementary ⟨w.profile, w.1, fun z m => by simp [one z m, p]⟩ w'.isOpen
  have k : Zeros.Within {1}ᶜ C := ⟨l'.2, l'.1.3, l'.1.1, (Zeros.tsupport_subset_of_le l'.1.1 (l'.le w'.isOpen)).trans w'.4⟩
  obtain ⟨A, a, pos, h⟩ := exists_squeeze c 1 k w w' (by simpa using l.3) (by simpa using l'.3)
  obtain ⟨α, le, s, f, m⟩ := ((thin_le (c := c) a.2 a.nonneg pos).and (thin_within ((isClosed_tsupport C).compl_mem_nhds (k.4 · rfl)))).exists
  have cr : Crossing c.square 0 α C := ⟨.zero, f, e.fin, inf_eq_zero s.3 k.3 (disjoint_left.2 s.4)⟩
  obtain ⟨F, wide⟩ := (wide_gt (C := c.square) (mass (0 + α + C))).exists
  have lt := lt_add_of_pos_right (sheafCorank (sheaf (F.K (0 + α)) ⊔ sheaf (F.K (0 + C)))) (div_pos (half_pos m) F.width_pos)
  refine ⟨_, c.C.regularLaws.quantile (Class.sup _ (images_sheaf (F.reg_K _)) (images_sheaf (F.reg_K _))) lt, small.trans_le' ?_⟩
  rw [← integral_mul_const]
  refine integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) ((i q).mul_const η) ?_
  filter_upwards [(κ_spec c).2.2, ae_lt_quantile_iff (sheaf (F.K (0 + α)) ⊔ sheaf (F.K (0 + C)))] with v loc iff
  replace iff := iff _ lt
  simp only [← lt_sub_iff_add_lt', div_lt_iff₀' F.width_pos, width_mul_tail_sub_cork_eq_crossTail F cr wide] at iff
  obtain ⟨h₁, h₂⟩ := h α f.profile le v _ loc.1
  rw [abs_of_nonpos (sub_nonpos.2 (le_of_not_gt fun l => lt_irrefl _ ((iff _ (quantile_nonneg ..)).2 ((half_lt_self m).trans_eq (h₁ _ ⟨quantile_nonneg .., l⟩).symm))))]
  have := not_lt.1 (mt (iff _ (integral_nonneg w'.3)).1 (h₂ ▸ (half_pos m).not_gt))
  rw [integral_add' (loc.radon.integrable w) (loc.radon.integrable (q.smul p.le))] at this
  simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul] at this; linarith

theorem regular_integral (n : 0 ≤ P) (i : Integrable P c.κTotal) : c.Regular fun v => ∫ z, P z ∂c.κ v := by
  refine c.C.regularLaws.closed (integral_total i).2.1 fun ε p => ?_
  obtain ⟨Q, q, l⟩ := exists_within_near (crosses_total c).radon n i p
  obtain ⟨-, j, e⟩ := integral_total (i.sub ((crosses_total c).radon.integrable q)).abs
  refine ⟨_, regular_within q, (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) j ?_).trans_lt (e.symm.trans_lt l)⟩
  filter_upwards [(integral_total i).1] with v i
  rw [← integral_sub i (((κ_spec c).2.1 v).integrable q)]; exact abs_integral_le_integral_abs

variable (c) in
def Binomial : Prop := ∀ a b, 0 ≤ a → 0 ≤ b → GraphBoxes.ℓ c (a + b) a b = 0

namespace Binomial
variable (bin : Binomial c)
include bin

theorem box (p : 0 ≤ a) (q : 0 ≤ b) (l : a + b ≤ h) : c.square.box h a b = 0 := c.square.box_le l le_rfl le_rfl (bin a b p q)

theorem below (p : 0 ≤ a) (q : 0 ≤ b) (l : a + b < h) : c.Below h a b :=
  ⟨(h - (a + b)) / 3, by linarith, bin.box (by linarith) (by linarith) (by linarith)⟩

variable (lim : c.IsLimit v κ)
include lim

theorem vanishes (b : IsOpenProfile B) (q : IsOpenProfile C) (k : IsCompact S) (one : 1 ∉ S) (p : 0 ≤ h)
    (l : ∀ z, 0 < B z → ∀ y ∈ S, B z + h / Z.exp z ≤ C (z * y)) : c.Vanishes C B v (κ.real S * h) := by
  obtain ⟨f, x, w⟩ := exists_inner c.square b
  refine .of_approx (g := fun _ => C) x ⟨fun _ => q.profile, q.profile, by simp⟩ fun n => ?_
  replace w := (w n).2
  obtain ⟨B₁, t, l, h⟩ := Inside.vanishes (C := fun _ => h) ⟨q, ⟨w.1.3, w.2, w.1.1⟩, ⟨k, continuous_const, fun _ => p⟩, fun z m y m' =>
    bin.below (w.1.1 z) (div_nonneg p (Z.exp_pos z).le) (by linarith [w.3 z m, l z ((w.1.1 z).trans_lt (w.3 z m)) y m'])⟩ one
  simpa using (h v κ lim).mono t.self.profile q.profile w.1 q.profile (Within.le ⟨w.1, w.2, l⟩ t.self.isOpen) le_rfl

theorem mul (k : IsCompact S) (k' : IsCompact T) (s : 1 ∉ S) (t : 1 ∉ T) (st : 1 ∉ S * T) (p : 0 < N) (le : ∀ z ∈ S, N ≤ Z.exp z)
    (l : 1 ≤ κ.real S * a) (l' : 1 ≤ κ.real T * b) : 1 ≤ κ.real (S * T) * (a + b / N) := by
  have pa := pos_of_mul_pos_right (one_pos.trans_le l) (by simp); have pb := pos_of_mul_pos_right (one_pos.trans_le l') (by simp)
  refine ge_of_tendsto (x := 𝓝[>] (a + b / N)) ((tendsto_id.const_mul _).mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall fun r lt => ?_)
  obtain ⟨g, w, conv⟩ := exists_outer (k.mul k') (subset_compl_singleton_iff.2 st)
  refine ge_of_tendsto' ((conv κ lim.radon).mul_const r) fun n => ?_
  have q := (w n).1.smul (le_trans (by positivity) lt.out.le)
  obtain ⟨B, b, lt, h⟩ := Inside.vanishes (B := fun _ => a) (C := fun _ => b) ⟨q.isOpen, ⟨k, continuous_const, fun _ => pa.le⟩,
    ⟨k', continuous_const, fun _ => pb.le⟩, fun x m y m' => bin.below pa.le (div_pos pb (Z.exp_pos x)).le (by
      grw [← le x m]; simpa [(w n).2 _ (mul_mem_mul m m')])⟩ t
  obtain ⟨A, a, pos, h'⟩ := Inside.vanishes (c := c) (K := {1}) (B := 0) (C := fun _ => a) ⟨b.self.isOpen, ⟨isCompact_singleton, continuous_const, le_rfl⟩,
    ⟨k, continuous_const, fun _ => pa.le⟩, by simpa using fun y m => .symm (.of_lt pa.le (lt y m))⟩ s
  replace h := ((h v κ lim).of_le (b := 1) (by simpa)).trans ((h' v κ lim).of_le (by simpa)) a.self.profile b.self.profile q.profile
  rw [mul_comm, ← integral_const_mul]
  refine ge_of_tendsto (lim.tendsto q) ?_
  filter_upwards [thin_le a.2 a.nonneg (pos 1 rfl), thin_within ((isClosed_tsupport _).compl_mem_nhds (q.4 · rfl))] with α l ⟨w, _, m⟩
  obtain ⟨x, z⟩ := lim.bounded (w.mono (subset_univ _)) (q.mono (subset_compl_comm.1 w.4))
  exact (le_div_iff₀ m).2 ((h.mono a.self.profile q.profile w.profile q.profile l le_rfl).le_crossLen w.profile q.profile z)

end Binomial

instance : LocalCrossings c := by
  refine ⟨(κ_spec c).1, (κ_spec c).2.1, (κ_spec c).2.2, crosses_total c, excAt_curve, hid_sheaf_sup_eq_ht, regular_integral, fun bin => ?_⟩
  filter_upwards [(κ_spec c).2.2] with v h S T N k k' s t st le
  obtain n | n := le_or_gt N 0; simp [ENNReal.ofReal_of_nonpos n]
  have e {S} (k : IsCompact S) (s : 1 ∉ S) := ofReal_measureReal (h.radon.finite k (subset_compl_singleton_iff.2 s)).ne
  rw [← e k s, ← e k' t, ← e (k.mul k') st]
  obtain p | p := (measureReal_nonneg (μ := c.κ v) (s := S)).eq_or_lt; simp [← p]
  obtain q | q := (measureReal_nonneg (μ := c.κ v) (s := T)).eq_or_lt; simp [← q]
  have l := Binomial.mul bin h.1 k k' s t st n le (mul_inv_cancel₀ p.ne').ge (mul_inv_cancel₀ q.ne').ge
  have r := pos_of_mul_pos_left (one_pos.trans_le l) (by positivity)
  rw [← ENNReal.ofReal_mul n.le, ← ENNReal.ofReal_inv_of_pos r, ← ENNReal.ofReal_inv_of_pos p, ← ENNReal.ofReal_inv_of_pos (mul_pos n q), mul_inv_rev]
  exact (ENNReal.ofReal_le_ofReal ((inv_le_iff_one_le_mul₀' r).2 l)).trans ENNReal.ofReal_add_le

end GaussianFoundations.Crossings
