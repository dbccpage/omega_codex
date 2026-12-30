import Gln.Reciprocity.FontaineMazur.Cover.Sheet.Defs
import Gln.Reciprocity.FontaineMazur.Cover.Sheet.Window
import Gln.Reciprocity.FontaineMazur.Cover.WeakCurve.BaseDivisors
import Gln.Reciprocity.FontaineMazur.Ground.Slope.Tensor
import Gln.Reciprocity.FontaineMazur.Ground.Product.Subspaces
import Gln.Reciprocity.FontaineMazur.WeilPairing.QuadraticForm

noncomputable section

open MeasureTheory Real Set Filter Topology MetricLattice

namespace FontaineMazurTheory.Cover.Sheet

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Places P law} {E W T : Bundle Λ}

@[simps] def Window.scale (w : Window) {t : ℝ} (pos : 0 < t) : Window :=
  { w with order := t * w.order, order_pos := mul_pos pos w.order_pos }

theorem Window.notch_scale (w : Window) {t : ℝ} (pos : 0 < t) (q m : ℕ) (s : ℝ) :
    (w.scale pos).notch q m (t * s) = t • w.notch q m s := by
  ext v
  simp only [notch, cap, block, point, scale, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem Window.exists_notch_bound (w : Window) (q : ℕ) : ∃ C ≥ 0, ∀ τ (pos : 0 < τ) u, ∀ m < q, ∀ s ∈ Icc 0 (τ * w.order),
    Weil.wt (((w.scale pos).move u).notch q m s) ≤ exp u * (τ * C) ∧
    Weil.Q (((w.scale pos).move u).notch q m s) ≤ exp u * (τ ^ 2 * C) := by
  obtain ⟨B, hB⟩ := ((Finset.range q).image fun m => Weil.Q (w.block q m)).exists_le
  refine ⟨max (Weil.wt w.cap) (2 * Weil.Q w.cap + 2 * (w.order ^ 2 * B)), le_max_of_le_left (Weil.wt_nonneg w.cap_nonneg),
    fun τ pos u m lt s ⟨ge, le⟩ => ?_⟩
  obtain ⟨s, rfl⟩ : ∃ s', s = τ * s' := ⟨s / τ, by field_simp⟩
  replace le := le_of_mul_le_mul_left le pos
  replace ge := nonneg_of_mul_nonneg_right ge pos
  rw [notch_move, notch_scale, Weil.wt_translate, Weil.Q_translate, Weil.wt_smul, Weil.Q_smul]
  constructor <;> gcongr _ * (_ * ?_)
  · exact le_max_of_le_left (Weil.wt_mono (w.regular_notch ..) w.regular_cap (w.notch_le_cap _ _ le))
  rw [notch, sub_eq_add_neg, ← neg_smul]
  refine le_max_of_le_right ((Weil.Q_add_le w.regular_cap ((w.regular_block ..).smul _)).trans ?_)
  rw [Weil.Q_smul]
  gcongr _ + 2 * (?_ * ?_)
  exacts [Weil.Q_nonneg _, by nlinarith, hB _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 lt))]

private theorem finsetSup_inf_eq {ι : Type*} {s : Finset ι} {J R : T.Sub} {U : ι → T.Sub} (top : J ⊔ R = ⊤)
    (ge : ∀ i ∈ s, J ≤ U i) : s.sup U ⊓ R = s.sup fun i => U i ⊓ R := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
  · simp
  have below : (s.sup fun i => U i ⊓ R) ≤ s.sup U ⊓ R := Finset.sup_le fun i hi => inf_le_inf_right _ (Finset.le_sup hi)
  have le : s.sup U ≤ (s.sup fun i => U i ⊓ R) ⊔ J := Finset.sup_le fun i hi => by
    rw [← inf_top_eq (U i), ← top, sup_comm J, ← inf_sup_assoc_of_le _ (ge i hi)]
    exact sup_le_sup_right (Finset.le_sup (f := fun i => U i ⊓ R) hi) _
  refine le_antisymm ((inf_le_inf_right _ le).trans ?_) below
  rw [sup_inf_assoc_of_le _ (below.trans inf_le_right)]
  exact sup_le le_rfl (Finset.le_sup_of_le hj (inf_le_inf_right _ (ge j hj)))

theorem degGE_sup_inf_marked (t : Tensor E W T) [IsSpace W] (w : Window) {q : ℕ} (hq : 0 < q) {sheets cells : Finset K}
    {d a b g : ℝ} {S Q} (hS : IsWeakCurve P.line d S) (hQ : Weil.Regular Q) (Q0 : 0 ≤ Q) (apart : ∀ v, w.cap v = 0 ∨ Q v = 0)
    (room : Weil.deg w.cap + Weil.deg Q < d) {M : ℝ → K → W.Sub} {Γ : K → T.Sub} {D : K → Pt K → ℝ}
    (ha : ∀ m < q, ∀ s ∈ Icc 0 w.order, BaseCurve.exactHeight d (w.notch q m s + Q) / d ≤ a)
    (hM : ∀ m < q, ∀ β ∈ sheets, (M (w.point q m) β).DegGE (-b))
    (hΓ : ∀ γ ∈ cells, Γ γ ≤ t.left (S (base Q)) ∧ (Γ γ).DegGE (-g)) (hD : ∀ γ x, D γ x ∈ Icc 0 w.order) :
    ((cells.sup fun γ => (Γ γ ⊔ t.left (S (base w.cap))) ⊓ w.marked q S t sheets M (D γ)) ⊓ t.left (S (base Q))).DegGE
      (-(cells.card * (g + 2 * a + q * sheets.card * (a + (d - Weil.deg Q) / d * b)))) := by
  have := hS.isNeutral
  have := t.isNeutral
  have dQ : IsDivisor (base Q : Pt OneSheet → ℝ) := isDivisor_base Q0 hQ.integrable
  have top : S (base w.cap) ⊔ S (base Q) = ⊤ := by
    rw [← hS.map_inf_of_admissible w.isDivisor_cap.base dQ, ← hS.map_zero]
    · congr 1; ext x
      rcases apart x.u with e | e
      exacts [by simpa [e] using Q0 x.u, by simpa [e] using w.cap_nonneg x.u]
    · exact .of_le_base (c := w.cap + Q) (sup_le (base_mono (le_add_of_nonneg_right Q0))
        (base_mono (le_add_of_nonneg_left w.cap_nonneg))) (w.regular_cap.add hQ).integrable
        (by rwa [Weil.deg_add w.regular_cap hQ])
  have notch : ∀ m < q, ∀ s ∈ Icc 0 w.order, (S (base (w.notch q m s)) ⊓ S (base Q)).DegGE (-a) := fun m lt s hs => by
    have le := w.notch_le_cap q m hs.2
    have ge := w.notch_nonneg lt hs.1
    rw [← hS.map_add (w.isDivisor_notch lt hs.1).base dQ fun x =>
      (apart x.u).imp_left fun e => le_antisymm ((le x.u).trans e.le) (ge x.u)]
    refine (hS.degGE_base ((w.regular_notch q m s).add hQ) (add_nonneg ge Q0) ?_).mono (neg_le_neg (ha m lt s hs))
    rw [Weil.deg_add (w.regular_notch ..) hQ]
    linarith [Weil.deg_mono (w.regular_notch ..) w.regular_cap le]
  have cap : (t.left (S (base w.cap)) ⊓ t.left (S (base Q))).DegGE (-a) := by
    have := notch 0 hq w.order ⟨w.order_pos.le, le_rfl⟩
    rw [w.notch_order] at this
    rw [← InfHomClass.map_inf]
    exact ⟨t.finDeg_left this.1, by rw [t.deg_left this.1, IsSpace.dim_eq, one_mul]; exact this.2⟩
  have valQ : val (S (base Q)) = (d - Weil.deg Q) / d := by
    rw [eq_div_iff hS.pos.ne', mul_comm, hS.val_base hQ.integrable Q0, max_eq_left (by linarith [w.deg_cap_pos])]
  have marked (γ) : (w.marked q S t sheets M (D γ) ⊓ t.left (S (base Q))).DegGE
      (∑ _i ∈ Finset.range q ×ˢ sheets, -(a + (d - Weil.deg Q) / d * b) + -a) := by
    let F := fun i : ℕ × K => t.left (S (base (w.notch q i.1 (D γ ⟨w.point q i.1, i.2⟩))) ⊓ S (base Q)) ⊓
      t.right (M (w.point q i.1) i.2)
    have eq : w.marked q S t sheets M (D γ) = (Finset.range q ×ˢ sheets).sup F ⊔ t.left (S (base w.cap)) := by
      refine le_antisymm (sup_le le_sup_right (Finset.sup_le fun i hi => ?_)) (sup_le (le_sup_of_le_right
        (Finset.sup_mono_fun fun i _ => inf_le_inf_right _ (t.left_mono inf_le_left))) le_sup_left)
      have mem := hD γ ⟨w.point q i.1, i.2⟩
      have le := hS.anti (w.isDivisor_notch (Finset.mem_range.1 (Finset.mem_product.1 hi).1) mem.1).base
        w.isDivisor_cap.base (base_mono (w.notch_le_cap q i.1 mem.2))
      rw [← inf_top_eq (S (base (w.notch _ _ _))), ← top, sup_comm (S _), ← inf_sup_assoc_of_le _ le, t.left_sup_inf_right]
      exact sup_le_sup (Finset.le_sup (f := F) hi) inf_le_left
    rw [eq, sup_inf_assoc_of_le _ (Finset.sup_le fun i _ => inf_le_of_left_le (t.left_mono inf_le_right))]
    refine .sup (.finsetSup fun i hi => ?_) cap
    rw [Finset.mem_product, Finset.mem_range] at hi
    have h₁ := notch i.1 hi.1 _ (hD γ ⟨w.point q i.1, i.2⟩)
    have h₂ := hM i.1 hi.1 i.2 hi.2
    refine ⟨(t.finDeg_left h₁.1).inf (t.finDeg_right h₂.1), le_trans ?_ (t.deg_inf h₁.1 h₂.1).ge⟩
    have key {v v' x y : ℝ} (h0 : 0 ≤ v) (h : v ≤ v') (hx : x ≤ 0) (le : x ≤ y) : v' * x ≤ v * y := by nlinarith
    exact le_trans (by linarith) (add_le_add
      (key (CompleteMetricLattice.val_nonneg _) ((val_mono le_top).trans_eq (IsSpace.dim_eq (W := W))) h₁.nonpos h₁.2)
      (key (CompleteMetricLattice.val_nonneg _) ((val_mono inf_le_right).trans_eq valQ) h₂.nonpos h₂.2))
  rw [finsetSup_inf_eq (J := t.left (S (base w.cap))) (by rw [← SupHomClass.map_sup, top, TopHomClass.map_top])
    fun γ _ => le_inf le_sup_right (by exact le_sup_left), ← mul_neg, ← nsmul_eq_mul, ← Finset.sum_const]
  refine .finsetSup fun γ hγ => ?_
  rw [inf_inf_distrib_right, sup_inf_assoc_of_le _ (hΓ γ hγ).1]
  refine (((hΓ γ hγ).2.sup cap).inf (marked γ)).mono ?_
  simp only [Finset.sum_const, Finset.card_product, Finset.card_range, nsmul_eq_mul, Nat.cast_mul]
  linarith

theorem exists_degGE_sup_inf_marked (P : PrimeDepths Λ) (t : Tensor E W T) [IsSpace W] (w : Window) {q : ℕ} (hq : 0 < q)
    (sheets cells : Finset K) (h : ℝ) : ∃ C > 0, ∀ τ (pos : 0 < τ) {d S Q}, IsWeakCurve P.line d S → Weil.IsTest Q →
    0 ≤ Q → C * τ ≤ d - Weil.deg Q → ∀ (M : ℝ → K → W.Sub) (Γ : K → T.Sub),
    (∀ u, ∀ β ∈ sheets, (M u β).DegGE (-(h * τ * exp u))) → (∀ γ ∈ cells, Γ γ ≤ t.left (S (base Q)) ∧ (Γ γ).FinDeg) →
    ∀ᶠ u in atTop, ∀ D : K → Pt K → ℝ, (∀ γ x, D γ x ∈ Icc 0 (τ * w.order)) →
      ((cells.sup fun γ => (Γ γ ⊔ t.left (S (base ((w.scale pos).move u).cap))) ⊓
        ((w.scale pos).move u).marked q S t sheets M (D γ)) ⊓ t.left (S (base Q))).DegGE
        (-(C * (d - Weil.deg Q) * τ * exp u / d)) := by
  obtain ⟨B, B0, bound⟩ := w.exists_notch_bound q
  obtain ⟨C, ⟨one, wide⟩, large⟩ := (((eventually_ge_atTop (1 : ℝ)).and (eventually_gt_atTop (w.order * w.width))).and
    (eventually_ge_atTop (cells.card * (1 + 2 * (3 * B + 1) +
      q * sheets.card * (3 * B + 1 + |h| * exp (w.start + w.width)))))).exists
  refine ⟨C, by linarith, fun τ pos d S Q hS hQ Q0 room M Γ hM hΓ => ?_⟩
  have dpos := hS.pos
  obtain ⟨e, he⟩ : ∃ e, d - Weil.deg Q = e := ⟨_, rfl⟩
  rw [he] at room ⊢
  have le : τ ≤ e := by nlinarith
  have epos := pos.trans_le le
  have lim : Tendsto (fun u => e * τ * exp u) atTop atTop := tendsto_exp_atTop.const_mul_atTop (by positivity)
  obtain ⟨R, hR⟩ := hQ.hasCompactSupport.isCompact.bddAbove
  filter_upwards [eventually_ge_atTop (R - w.start), lim.eventually_ge_atTop (e * Weil.wt Q + 2 * Weil.Q Q),
    cells.eventually_all.2 fun γ _ => (lim.atTop_div_const dpos).eventually_ge_atTop (-(Γ γ).deg)] with u far low small D hD
  refine (degGE_sup_inf_marked t ((w.scale pos).move u) hq hS hQ.regular Q0 (a := (3 * B + 1) * (e * τ * exp u) / d)
    (b := |h| * τ * exp (w.start + w.width + u)) (g := e * τ * exp u / d) (fun v => ?_) ?_ (fun m lt s hs => ?_)
    (fun m lt β hβ => (hM _ β hβ).mono ?_) (fun γ hγ => ⟨(hΓ γ hγ).1, (hΓ γ hγ).2, neg_le.1 (small γ hγ)⟩) hD).mono ?_
  · refine or_iff_not_imp_right.2 fun ne => ?_
    have := hR (subset_tsupport Q ne)
    rw [Window.cap_apply, if_neg fun h => by linarith [show w.start + u < v from h.1]]
  · simp only [Window.deg_cap, Window.move, Window.scale]
    nlinarith
  · obtain ⟨h₁, h₂⟩ := bound τ pos u m lt s hs
    have reg := ((w.scale pos).move u).regular_notch q m s
    have ge := ((w.scale pos).move u).notch_nonneg lt hs.1
    generalize ((w.scale pos).move u).notch q m s = N at *
    gcongr
    rw [BaseCurve.exactHeight, Weil.deg_add reg hQ.regular, Weil.wt_add reg hQ.regular, add_comm (Weil.deg N), ← sub_sub, he]
    linarith [Weil.Q_add_le reg hQ.regular, mul_le_mul_of_nonneg_left h₁ epos.le,
      mul_le_mul_of_nonneg_left le (show 0 ≤ exp u * τ * B by positivity),
      mul_nonneg (Weil.deg_nonneg ge) (add_nonneg (Weil.wt_nonneg ge) (Weil.wt_nonneg Q0))]
  · rw [Window.point_move]
    gcongr -(?_ * _ * exp (?_ + _))
    exacts [le_abs_self h, (w.scale pos).point_le lt.le]
  · rw [he, exp_add, neg_le_neg_iff]
    convert mul_le_mul_of_nonneg_right large (show 0 ≤ e * τ * exp u / d by positivity) using 1 <;> first | rfl | ring

end FontaineMazurTheory.Cover.Sheet
