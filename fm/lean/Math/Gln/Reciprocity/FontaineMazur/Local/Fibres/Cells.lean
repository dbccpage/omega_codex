import Gln.Reciprocity.FontaineMazur.Local.Fibres.Gauge
import Gln.Reciprocity.FontaineMazur.Local.Fibres.Marking
import Gln.Reciprocity.FontaineMazur.Local.Fibres.PlaceSums

noncomputable section

open MeasureTheory Set Real Filter Topology

namespace FontaineMazurTheory.Local.Gauge

open Cover

variable {K : Type} [Group K] [TowerGroup K] {g : Gauge K} {M a b ϱ ω r : ℝ} {B : Set (Pt K)} {x : Pt K}

theorem exists_thin_level {α : Type} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] {l : α → ℝ}
    (meas : Measurable l) (int : Integrable l μ) (t₀ : ℝ) {e : ℝ} (he : 0 < e) :
    ∃ R, |R - t₀| ≤ e ∧ ∀ r > 0, μ.real {y | |R - l y| ≤ r} ≤ 4 * (μ.real univ / e) * r := by
  have i t : Integrable (fun y => |t - l y|) μ := ((integrable_const t).sub int).abs
  let W t := ∫ y, |t - l y| ∂μ
  have lip t t' : W t ≤ W t' + μ.real univ * |t - t'| := by
    rw [← smul_eq_mul, ← integral_const, ← integral_add (i t') (integrable_const _)]
    exact integral_mono (i t) ((i t').add (integrable_const _)) fun y => by grind
  have cont : Continuous W := (LipschitzWith.of_le_add_mul' _ lip).continuous
  obtain ⟨R, mem, top⟩ := (isCompact_closedBall t₀ e).exists_isMaxOn (Metric.nonempty_closedBall.2 he.le)
    (f := fun t => W t - μ.real univ / e * (t - t₀) ^ 2) (Continuous.continuousOn (by fun_prop))
  have top t : W t - μ.real univ / e * (t - t₀) ^ 2 ≤ W R - μ.real univ / e * (R - t₀) ^ 2 := by
    obtain le | le := le_total |t - t₀| e
    · exact top le
    refine le_trans ?_ (top (Metric.mem_closedBall_self he.le))
    have : μ.real univ / e * (e * |t - t₀|) ≤ μ.real univ / e * (t - t₀) ^ 2 := by rw [← sq_abs, sq]; gcongr
    rw [← mul_assoc, div_mul_cancel₀ _ he.ne'] at this
    linarith [lip t t₀]
  refine ⟨R, mem, fun r hr => le_of_mul_le_mul_right ?_ (mul_pos two_pos hr)⟩
  have m : MeasurableSet {y | |R - l y| ≤ r} := measurableSet_le (by fun_prop) measurable_const
  have ind := (integrable_const (μ := μ) (2 * r)).indicator m
  have := integral_mono (ind.add ((i R).const_mul 2)) ((i (R + 2 * r)).add (i (R - 2 * r))) fun y => by
    simp only [Pi.add_apply, indicator, mem_setOf_eq]
    split_ifs <;> grind
  rw [integral_add' ind ((i R).const_mul 2), integral_add' (i _) (i _), integral_indicator_const _ m,
    integral_const_mul, smul_eq_mul] at this
  linarith [top (R + 2 * r), top (R - 2 * r)]

theorem ball_subset_strip : g.ball x r ⊆ strip (x.u - r) (x.u + r) := fun _ h => u_mem_of_dist_le (le_of_lt h)

theorem volume_ball_ne_top' : volume (g.ball x r) ≠ ⊤ := measure_ne_top_of_subset ball_subset_strip volume_strip_ne_top

theorem volume_real_ball_pos' (hr : 0 < r) : 0 < volume.real (g.ball x r) :=
  ENNReal.toReal_pos ((g.isOpen_ball x r).measure_ne_zero _ ⟨x, by simpa [ball]⟩) volume_ball_ne_top'

theorem Doubling.one_le (h : g.Doubling M) : 1 ≤ M := by
  have sub : g.ball 1 (1 / 2) ⊆ g.ball 1 (2 * (1 / 2)) := fun y (m : g.dist 1 y < 1 / 2) => m.trans (by norm_num)
  exact (le_mul_iff_one_le_left (volume_real_ball_pos' one_half_pos)).1
    ((measureReal_mono sub volume_ball_ne_top').trans (h _ one_half_pos le_rfl))

variable (g) in
theorem exists_net_strip (le : a ≤ b) (hr : 0 < r) : ∃ s : Finset (Pt K), (s : Set (Pt K)) ⊆ strip a b ∧
    s.card * volume.real (g.ball 1 r) ≤ b - a + 2 * r ∧ ∀ x ∈ strip a b, ∃ k ∈ s, g.dist k x < 2 * r := by
  have card (s : Finset (Pt K)) (sub : (s : Set (Pt K)) ⊆ strip a b) (disj : (s : Set (Pt K)).PairwiseDisjoint (g.ball · r)) :
      s.card * volume.real (g.ball 1 r) ≤ b - a + 2 * r := by
    have e x : volume.real (g.ball x r) = volume.real (g.ball 1 r) := congrArg ENNReal.toReal (g.volume_ball x r)
    have : volume.real (⋃ k ∈ s, g.ball k r) ≤ volume.real (strip (a - r) (b + r) : Set (Pt K)) :=
      measureReal_mono (iUnion₂_subset fun k hk y hy => ⟨by linarith [(ball_subset_strip hy).1, (sub hk).1],
        by linarith [(ball_subset_strip hy).2, (sub hk).2]⟩) volume_strip_ne_top
    rw [measureReal_biUnion_finset disj (fun k _ => (g.isOpen_ball k r).measurableSet) fun _ _ => volume_ball_ne_top',
      Finset.sum_congr rfl fun k _ => e k, Finset.sum_const, nsmul_eq_mul, volume_real_strip (by linarith)] at this
    linarith
  by_contra! no
  have all (n : ℕ) : ∃ s : Finset (Pt K), s.card = n ∧ (s : Set (Pt K)) ⊆ strip a b ∧
      (s : Set (Pt K)).PairwiseDisjoint (g.ball · r) := by
    induction n with
    | zero => exact ⟨∅, by simp⟩
    | succ n ih =>
      obtain ⟨s, rfl, sub, disj⟩ := ih
      obtain ⟨x, hx, far⟩ := no s sub (card s sub disj)
      refine ⟨s.cons x fun m => by linarith [far x m, g.dist_self x], s.card_cons _, ?_⟩
      rw [Finset.coe_cons]
      exact ⟨insert_subset hx sub, disj.insert fun k hk _ => disjoint_left.2 fun y (h₁ : g.dist x y < r) (h₂ : g.dist k y < r) => by
        linarith [far k hk, g.dist_triangle k y x, g.dist_comm y x]⟩
  obtain ⟨n, lt⟩ := exists_lt_nsmul (volume_real_ball_pos' (g := g) (x := 1) hr) (b - a + 2 * r)
  obtain ⟨s, rfl, sub, disj⟩ := all n
  exact (card s sub disj).not_gt (by simpa using lt)

theorem Doubling.exists_rounding (h : g.Doubling M) (le : a ≤ b) (hϱ : ϱ ∈ Ioc (0 : ℝ) 1) :
    ∃ c : SimpleFunc (Pt K) (Pt K), (∀ x, c x ∈ strip a b) ∧ (∀ x ∈ strip a b, g.dist (c x) x < ϱ) ∧
      ∀ r > 0, volume {x ∈ strip a b | ∃ y, g.dist x y ≤ r ∧ c y ≠ c x} ≤
        .ofReal (32 * M ^ 2 * (b - a + 1) * (r / ϱ)) := by
  classical
  obtain ⟨pos, le_one⟩ := hϱ
  have hM := h.one_le
  obtain ⟨s, sub, card, cover⟩ := g.exists_net_strip le (div_pos pos four_pos)
  have : IsFiniteMeasure (volume.restrict (g.ball 1 ϱ)) := isFiniteMeasure_restrict.2 volume_ball_ne_top'
  obtain ⟨R, hR, thin⟩ := exists_thin_level (volume.restrict (g.ball 1 ϱ)) g.continuous.measurable
    ((g.continuous.continuousOn.integrableOn_compact (isCompact_u_mem _ _)).mono_set ball_subset_strip)
    (5 * ϱ / 8) (e := ϱ / 8) (by positivity)
  obtain ⟨R₁, R₂⟩ := abs_le.1 hR
  let pick (t : Set s) : Pt K := if h : t.Nonempty then h.some else .central a
  refine ⟨(SimpleFunc.ofFinite pick).comp (fun x => {k : s | g.dist k x < R})
    (measurable_set_iff.2 fun k => measurableSet_setOf.1 (g.isOpen_ball k R).measurableSet), fun x => ?_, fun x hx => ?_,
    fun r hr => ?_⟩
  · change dite _ _ _ ∈ _
    split_ifs
    exacts [sub (Subtype.prop _), ⟨le_rfl, le⟩]
  · obtain ⟨k, hk, lt⟩ := cover x hx
    have ne : {k : s | g.dist k x < R}.Nonempty := ⟨⟨k, hk⟩, lt.trans_le (by linarith)⟩
    change g.dist (dite _ _ _) x < ϱ
    rw [dif_pos ne]
    exact lt_of_lt_of_le ne.some_mem (by linarith)
  obtain large | small := le_or_gt (ϱ / 4) r
  · refine (measure_mono fun _ => And.left).trans (volume_strip.trans_le (ENNReal.ofReal_le_ofReal ?_))
    have : 1 / 4 ≤ r / ϱ := by rw [le_div_iff₀ pos]; linarith
    have _ : 0 ≤ b - a := by linarith
    grw [← this, ← hM]; linarith
  let ring := {y | |R - g.len y| ≤ r} ∩ g.ball 1 ϱ
  have vol : volume.real (g.ball 1 ϱ) ≤ M * (M * volume.real (g.ball 1 (ϱ / 4))) := by
    grw [← h _ (by positivity) (by linarith), ← h _ (by positivity) (by linarith)]
    ring_nf; rfl
  have thin := thin r hr
  rw [measureReal_restrict_apply_univ, measureReal_restrict_apply' (g.isOpen_ball ..).measurableSet] at thin
  calc _ ≤ volume (⋃ k ∈ s, (k⁻¹ * ·) ⁻¹' ring) := measure_mono ?_
    _ ≤ ∑ k ∈ s, volume ((k⁻¹ * ·) ⁻¹' ring) := measure_biUnion_finset_le _ _
    _ = .ofReal (s.card * volume.real ring) := by
      rw [ENNReal.ofReal_mul (by positivity), ofReal_measureReal (measure_ne_top_of_subset inter_subset_right volume_ball_ne_top')]
      simp only [measure_preimage_mul]; simp [ring]
    _ ≤ _ := ENNReal.ofReal_le_ofReal ?_
  · rintro x ⟨-, y, near, ne⟩
    obtain ⟨k, hk⟩ : ∃ k : s, ¬(g.dist k y < R ↔ g.dist k x < R) := not_forall.1 fun e => ne (congrArg pick (Set.ext e))
    have := lipschitz_dist (g := g) k x y
    have key : |R - g.dist k x| ≤ r := by clear * - hk this near; grind
    refine mem_biUnion k.2 ⟨key, ?_⟩
    have : g.dist k x < ϱ := by linarith [(abs_le.1 key).1]
    simpa [ball, Gauge.dist] using this
  · have card : s.card * volume.real (g.ball 1 (ϱ / 4)) ≤ b - a + 1 := by linarith
    grw [← card, thin, vol]
    field_simp; norm_num; linarith

variable (g) in
def lipschitzCutoff (B : Set (Pt K)) (r : ℝ) (x : Pt K) : ℝ := ⨅ y, (B.indicator 1 y + r⁻¹ * g.dist x y)

theorem lipschitzCutoff_term_nonneg (hr : 0 < r) (y : Pt K) : 0 ≤ B.indicator 1 y + r⁻¹ * g.dist x y :=
  add_nonneg (indicator_nonneg (fun _ _ => zero_le_one) y) (mul_nonneg (inv_pos.2 hr).le (g.dist_nonneg x y))

theorem lipschitzCutoff_le_add (hr : 0 < r) (y : Pt K) : g.lipschitzCutoff B r x ≤ B.indicator 1 y + r⁻¹ * g.dist x y :=
  ciInf_le ⟨0, forall_mem_range.2 (lipschitzCutoff_term_nonneg hr)⟩ y

theorem lipschitzCutoff_nonneg (hr : 0 < r) : 0 ≤ g.lipschitzCutoff B r x := le_ciInf (lipschitzCutoff_term_nonneg hr)

theorem lipschitzCutoff_le (hr : 0 < r) : g.lipschitzCutoff B r x ≤ B.indicator 1 x := (lipschitzCutoff_le_add hr x).trans (by simp)

theorem lipschitzCutoff_le_one (hr : 0 < r) : g.lipschitzCutoff B r x ≤ 1 :=
  (lipschitzCutoff_le hr).trans (indicator_le_self' (fun _ _ => zero_le_one) x)

theorem mem_of_lipschitzCutoff_ne (hr : 0 < r) (h : g.lipschitzCutoff B r x ≠ 0) : x ∈ B :=
  by_contra fun out => h (((lipschitzCutoff_le hr).trans (by simp [out])).antisymm (lipschitzCutoff_nonneg hr))

theorem lipschitzCutoff_eq_one (hr : 0 < r) (h : ∀ y, g.dist x y ≤ r → y ∈ B) : g.lipschitzCutoff B r x = 1 := (lipschitzCutoff_le_one hr).antisymm <| le_ciInf fun y => by
  by_cases m : y ∈ B
  · simpa [m, hr] using g.dist_nonneg x y
  · simpa [m, one_le_inv_mul₀ hr] using (not_le.1 (mt (h y) m)).le

theorem lipschitz_lipschitzCutoff (hr : 0 < r) : g.Lipschitz r⁻¹ (g.lipschitzCutoff B r) := by
  have key x y : g.lipschitzCutoff B r x - r⁻¹ * g.dist x y ≤ g.lipschitzCutoff B r y := le_ciInf fun w => by
    grw [lipschitzCutoff_le_add hr w, g.dist_triangle x y w]; linarith
  intro x y
  have := key y x
  rw [g.dist_comm] at this
  exact abs_le.2 ⟨by linarith, by linarith [key x y]⟩

theorem isDivisor_lipschitzCutoff (hr : 0 < r) (sub : B ⊆ strip a b) : g.IsDivisor (g.lipschitzCutoff B r) :=
  ⟨fun _ => lipschitzCutoff_nonneg hr, .intro (isCompact_u_mem a b) fun _ h => by_contra fun ne => h (sub (mem_of_lipschitzCutoff_ne hr ne)),
    _, lipschitz_lipschitzCutoff hr⟩

variable (g) in
structure Cells (a b ϱ ω A : ℝ) where
  Cell : Type
  [fintype : Fintype Cell]
  divisor : Cell → Pt K → ℝ
  centre : Cell → Pt K
  isDivisor : ∀ i, g.IsDivisor (divisor i)
  le_one : ∀ i x, divisor i x ≤ 1
  lipschitz : ∀ i, g.Lipschitz A (divisor i)
  disjoint : ∀ {i j}, i ≠ j → ∀ x, divisor i x = 0 ∨ divisor j x = 0
  centre_mem : ∀ i, centre i ∈ strip a b
  mem : ∀ {i x}, divisor i x ≠ 0 → x ∈ strip a b
  near : ∀ {i x}, divisor i x ≠ 0 → g.dist (centre i) x ≤ ϱ
  volume_le : volume {x ∈ strip a b | ∀ i, divisor i x ≠ 1} ≤ .ofReal (ω * (b - a + 1))
  le_sum : b - a - ω * (b - a + 1) ≤ ∑ i, ∫ x, divisor i x

attribute [instance] Cells.fintype

theorem Doubling.nonempty_cells (h : g.Doubling M) (le : a ≤ b) (hϱ : ϱ ∈ Ioc (0 : ℝ) 1) (hω : 0 < ω) :
    Nonempty (g.Cells a b ϱ ω (34 * M ^ 2 / (ϱ * ω))) := by
  obtain ⟨c, mem, near, thin⟩ := h.exists_rounding le hϱ
  obtain ⟨pos, le_one⟩ := hϱ
  have hM := h.one_le
  have len : 0 ≤ b - a := by linarith
  obtain ⟨r, hr, rfl⟩ : ∃ r, 0 < r ∧ ω = 34 * M ^ 2 * (r / ϱ) := ⟨ϱ * ω / (34 * M ^ 2), by positivity, by field_simp⟩
  let χ (k : c.range) := g.lipschitzCutoff {x ∈ strip a b | c x = k} r
  have div k : g.IsDivisor (χ k) := isDivisor_lipschitzCutoff hr fun _ => And.left
  have supp {k x} (ne : χ k x ≠ 0) : x ∈ strip a b ∧ c x = k := mem_of_lipschitzCutoff_ne hr ne
  have vol : volume {x ∈ strip a b | ∀ k, χ k x ≠ 1} ≤ .ofReal (34 * M ^ 2 * (r / ϱ) * (b - a + 1)) := by
    have sub : {x ∈ strip a b | ∀ k, χ k x ≠ 1} ⊆
        {x ∈ strip a b | ∃ y, g.dist x y ≤ r ∧ c y ≠ c x} ∪ (strip a (a + r) ∪ strip (b - r) b) := by
      refine fun x ⟨hx, ne⟩ => by_contra fun out => ne ⟨c x, c.mem_range_self x⟩ (lipschitzCutoff_eq_one hr fun y hy => ?_)
      obtain ⟨h₁, h₂⟩ := u_mem_of_dist_le hy
      exact ⟨⟨not_lt.1 fun _ => out (.inr (.inl ⟨hx.1, by linarith⟩)), not_lt.1 fun _ => out (.inr (.inr ⟨by linarith, hx.2⟩))⟩,
        by_contra fun ne => out (.inl ⟨hx, y, hy, ne⟩)⟩
    grw [sub, measure_union_le, measure_union_le, thin r hr, volume_strip, volume_strip, add_sub_cancel_left, sub_sub_cancel,
      ← ENNReal.ofReal_add hr.le hr.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    have : 1 ^ 2 * (r / 1) * (0 + 1) ≤ M ^ 2 * (r / ϱ) * (b - a + 1) := by gcongr
    exact ENNReal.ofReal_le_ofReal (by linarith)
  refine ⟨c.range, χ, Subtype.val, div, fun _ _ => lipschitzCutoff_le_one hr,
    fun _ => (lipschitz_lipschitzCutoff hr).mono (le_of_eq (by field_simp)), fun ne x => ?_,
    fun k => (SimpleFunc.mem_range.1 k.2).elim fun x e => e ▸ mem x, fun ne => (supp ne).1,
    fun ne => (supp ne).2 ▸ (near _ (supp ne).1).le, vol, ?_⟩
  · by_contra! both
    exact ne (Subtype.ext ((supp both.1).2.symm.trans (supp both.2).2))
  have int : Integrable fun x => ∑ k, χ k x := integrable_finsetSum _ fun k _ => (div k).integrable
  have nonneg x : 0 ≤ ∑ k, χ k x := Finset.sum_nonneg fun k _ => (div k).nonneg x
  have full := int.measure_le_integral (.of_forall nonneg) (s := strip a b \ {x | ∀ k, χ k x ≠ 1}) fun x hx => by
    obtain ⟨k, e⟩ := not_forall_not.1 hx.2
    exact e.ge.trans (Finset.single_le_sum (f := (χ · x)) (fun k _ => (div k).nonneg x) (Finset.mem_univ k))
  have all := (measure_le_inter_add_sdiff volume (strip a b) {x | ∀ k, χ k x ≠ 1}).trans (add_le_add vol full)
  have : 0 ≤ ∫ x, ∑ k, χ k x := integral_nonneg nonneg
  rw [volume_strip, ← ENNReal.ofReal_add (by positivity) this, ENNReal.ofReal_le_ofReal_iff (by positivity),
    integral_finsetSum _ fun k _ => (div k).integrable] at all
  linarith

theorem Cells.admissible {A τ d : ℝ} (c : g.Cells a b ϱ ω A) (hϱ : 0 ≤ ϱ) (hτ : 0 ≤ τ) (lt : 2 * ϱ * τ < d) (i : c.Cell) :
    Admissible d (τ • c.divisor i) := by
  refine ⟨(Icc ((c.centre i).u - ϱ) ((c.centre i).u + ϱ)).indicator fun _ => τ,
    (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc, fun x => ?_, ?_⟩
  · by_cases e : c.divisor i x = 0
    · simpa [e, base] using indicator_nonneg (fun _ _ => hτ) _
    · rw [base, indicator_of_mem (u_mem_of_dist_le (c.near e))]
      exact mul_le_of_le_one_right hτ (c.le_one i x)
  · rw [Weil.deg, integral_indicator_const _ measurableSet_Icc, volume_real_Icc_of_le (by linarith), smul_eq_mul]
    linarith

end FontaineMazurTheory.Local.Gauge
