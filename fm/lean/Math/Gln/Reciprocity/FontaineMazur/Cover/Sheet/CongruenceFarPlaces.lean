import Gln.Reciprocity.FontaineMazur.Cover.Marks
import Gln.Reciprocity.FontaineMazur.Cover.FarFibre.Chart
import Gln.Reciprocity.FontaineMazur.Cover.WeakCurve.Fermat
import Gln.Reciprocity.FontaineMazur.Cover.Divisor.Basic

noncomputable section

open MeasureTheory Real Set Filter Topology MetricLattice

namespace FontaineMazurTheory.Cover.Sheet

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Places P law} {E W T : Bundle Λ}

namespace Congruence

variable {r ε h θ : ℝ} {N : Net K r} {n : ℕ} {M : ℝ → K → W.Sub} {κ : K}

theorem measurableSet_cell (N : Net K r) (κ : K) : MeasurableSet (N.cell κ) := N.measurable_round (.singleton κ)

theorem one_le_card (N : Net K r) : (1 : ℝ) ≤ N.points.card := mod_cast Finset.card_pos.2 ⟨_, N.round_mem 1⟩

theorem indicator_cell [DecidableEq K] (N : Net K r) (κ k : K) :
    (N.cell κ).indicator (1 : K → ℝ) k = if N.round k = κ then 1 else 0 := by
  by_cases h : N.round k = κ <;> simp [Net.cell, h]

theorem isDivisor_mul_indicator {c : ℝ → ℝ} (hc : BaseCurve.IsDivisor c) {Ω : Set K} (hΩ : MeasurableSet Ω) :
    IsDivisor fun y : Pt K => c y.u * Ω.indicator 1 y.sheet :=
  ⟨fun _ => mul_nonneg (hc.nonneg _) (indicator_nonneg (by simp) _),
    Pt.integrable_iff.2 (hc.integrable.mul_prod ((integrable_const (1 : ℝ)).indicator hΩ))⟩

theorem error_nonneg (hM : IsMarks V univ N ε n h M) : 0 ≤ ε := by
  simpa using hM.dist_le 0 trivial 0 trivial (by simpa using zero_le_one.trans hM.one_le) _ (N.round_mem 1)

theorem lengthMod_chart_le (hM : IsMarks V univ N ε n h M) {p : ℕ} (good : law.Good p) (large : h ≤ p) {u v a : ℝ}
    (near : |u - v| ≤ h⁻¹) (hκ : κ ∈ N.points) {f : K → ℝ} (hf : Integrable f (law.weighted p))
    (bound : ∀ g, f g ∈ Icc 0 a) (le : a ≤ exp v) {B : Finset K}
    (mem : ∀ g, f g ≠ 0 → ∀ κ' ∈ N.points, dist κ' (g * κ) ≤ 5 * r → κ' ∈ B) :
    lengthMod (V.chart p f) (M u κ) (B.sup (M (v + log p))) ≤ (N.points.card + 1) * ε * (a * log p) := by
  classical
  have ha : 0 ≤ a := (bound 1).1.trans (bound 1).2
  have hε := error_nonneg hM
  have hp := log_natCast_nonneg p
  have int (g) : Integrable ((N.cell g).indicator (1 : K → ℝ)) (law.weighted p) :=
    (integrable_const 1).indicator (measurableSet_cell N g)
  have f0 : 0 ≤ V.chart p f := (V.chart p).nonneg hf fun g => (bound g).1
  have hs : size (V.chart p f) ≤ a * log p := by
    simpa [V.chart_const good, P.size_eq good.1] using
      size_mono ((V.chart p).mono hf (integrable_const a) fun g => (bound g).2)
  let s := {g ∈ N.points | ∃ k, N.round k = g ∧ f k ≠ 0}
  have apart : Depth.Apart s fun g => V.above p (N.cell g) :=
    (V.chart p).apart (fun g _ => int g) (fun _ _ => indicator_nonneg (by simp)) fun i _ j _ ne k => by
      simp only [indicator_cell]; grind
  have cover : V.chart p f ≤ ∑ g ∈ s, a • V.above p (N.cell g) := by
    simp only [Places.above, ← (V.chart p).fun_const_mul a (int _)]
    rw [← (V.chart p).fun_sum fun g _ => (int g).const_mul a]
    refine (V.chart p).mono hf (integrable_finsetSum _ fun g _ => (int g).const_mul a) fun k => ?_
    simp only [indicator_cell, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
    split_ifs with m
    · exact (bound k).2
    · exact le_of_eq (by_contra fun ne => m (Finset.mem_filter.2 ⟨N.round_mem k, k, rfl, ne⟩))
  have each : ∀ g ∈ s, lengthMod (a • V.above p (N.cell g)) (M v κ) (B.sup (M (v + log p))) ≤ ε * (a * log p) := by
    intro g hg
    obtain ⟨mg, k, rfl, ne⟩ := Finset.mem_filter.1 hg
    have sub : {κ' ∈ N.points | dist κ' (N.round k * κ) ≤ 4 * r} ⊆ B := fun κ' m => by
      have m := Finset.mem_filter.1 m
      exact mem k ne κ' m.1 (by
        linarith [m.2, dist_triangle κ' (N.round k * κ) (k * κ), dist_mul_right (N.round k) k κ, N.dist_le k])
    have h₁ := (lengthMod_mono le_rfl le_rfl (Finset.sup_mono sub)).trans
      (hM.frobenius p good (.inr large) v trivial _ mg κ hκ)
    refine le_of_mul_le_mul_left ((mul_lengthMod_smul_le (apart.nonneg _ hg) ha le _ _).trans ?_) (exp_pos v)
    linarith [mul_le_mul_of_nonneg_left h₁ ha]
  have h₁ : lengthMod (V.chart p f) (M v κ) (B.sup (M (v + log p))) ≤ N.points.card * (ε * (a * log p)) := by
    refine (lengthMod_mono cover le_rfl le_rfl).trans ?_
    rw [lengthMod_sum (apart.smul fun _ _ => ha)]
    refine (Finset.sum_le_card_nsmul _ _ _ each).trans ?_
    rw [nsmul_eq_mul]
    gcongr
    exact Finset.filter_subset ..
  have h₂ : relVal (M u κ) (M v κ) ≤ ε := by
    linarith [hM.dist_le u trivial v trivial near κ hκ, dist_eq_relVal_add_relVal (M u κ) (M v κ), relVal_nonneg (M v κ) (M u κ)]
  linarith [lengthMod_triangle (V.chart p f) (M u κ) (M v κ) (B.sup (M (v + log p))), lengthMod_le f0 (M u κ) (M v κ),
    mul_le_mul hs h₂ (relVal_nonneg _ _) (by positivity)]

theorem depthAt_eq_sum (V : Places P law) {D : Pt K → ℝ} {a : ℝ} (low : ∀ y, D y ≠ 0 → a ≤ y.u) (x : ℝ) :
    V.depthAt D (.central x) =
      ∑ p ∈ Finset.Iic ⌊exp (x - a)⌋₊, V.chart p fun g => exp (x - log p) * D ⟨x - log p, g⁻¹⟩ := by
  have e (p : ℕ) (g : K) : (Pt.frob p g)⁻¹ * .central x = ⟨x - log p, g⁻¹⟩ := by ext <;> simp [neg_add_eq_sub]
  simp only [Places.depthAt, e, Pt.frequency_mk]
  refine finsum_eq_sum_of_support_subset _ fun p ne => Finset.mem_Iic.2 (Nat.le_floor (le_exp_of_log_le ?_))
  by_contra lt
  have zero (g : K) : D ⟨x - log p, g⟩ = 0 := by_contra fun ne => lt (by linarith [show a ≤ x - log p from low _ ne])
  simp [zero] at ne

variable (X : Scales ℕ) [X.IsFar] [law.Along X] {far : K → (X.farBundle W).Sub} {u : ℝ} {c : ℝ → ℝ}
  {Y : (X.farBundle W).Sub} (hM : IsMarks V univ N ε n h M) (hθ : 0 < θ) (hκ : κ ∈ N.points)
  (lim : ∀ κ ∈ N.points, (X.farLimit W).SubLim (fun i => M (log (X.factor i) + log θ) κ) (far κ))

include hM hθ hκ lim

theorem lengthMod_le_of_continuous (cont : Continuous c) (bound : ∀ v, c v ∈ Icc 0 θ) (near : ∀ v, c v ≠ 0 → |v - u| ≤ h⁻¹)
    {χ : K → ℝ} (hχ : Continuous χ) (unit : ∀ s, χ s ∈ Icc 0 1)
    (mem : ∀ s, χ s ≠ 0 → ∀ κ' ∈ N.points, dist (s * κ') κ ≤ 5 * r → far κ' ≤ Y) :
    lengthMod (X.farDepth V fun y => c y.u * χ y.sheet) (X.old (M (u + log θ) κ)) Y ≤
      (N.points.card + 1) * ε * Weil.deg c := by
  classical
  have hb : IsBump (base c : Pt K → ℝ) := isBump_base (fun v => (bound v).1) cont
    (.of_support_subset_isCompact (isCompact_closedBall u h⁻¹) near)
  let B := {κ' ∈ N.points | far κ' ≤ Y}
  refine (lengthMod_mono le_rfl le_rfl (Finset.sup_le (s := B) (f := far) fun _ m => (Finset.mem_filter.1 m).2)).trans ?_
  rw [← deg_base (K := K), ← X.size_farDepth V (hb.continuous.integrable_of_hasCompactSupport hb.hasCompactSupport)]
  refine le_of_tendsto_of_tendsto (((X.farLimit W).subLim_constLimit _).tendsto_lengthMod
    (.finset_sup B fun κ' m => lim κ' (Finset.mem_filter.1 m).1)
    (X.lim_farDepth V (by fun_prop) (hb.hasCompactSupport.mul_right (f' := fun y : Pt K => χ y.sheet))))
    ((X.lim_farDepth V hb.continuous hb.hasCompactSupport).tendsto_size.const_mul _) ?_
  filter_upwards [X.tendsto_log_factor.eventually_ge_atTop (u + h⁻¹ + h)] with i large
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (X.factor_pos i).le
  unfold Scales.point
  generalize log (X.factor i) = x at large
  have low (y : Pt K) (ne : base c y ≠ 0) : u - h⁻¹ ≤ y.u := by linarith [(abs_le.1 (near _ ne)).1]
  have int (p : ℕ) : Integrable (fun g : K => exp (x - log p) * (c (x - log p) * χ g⁻¹)) (law.weighted p) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
  have nonneg (v g) : 0 ≤ exp v * (c v * χ g) := mul_nonneg (exp_pos _).le (mul_nonneg (bound v).1 (unit g).1)
  rw [depthAt_eq_sum V low, depthAt_eq_sum V (D := fun y => c y.u * χ y.sheet) fun y ne => low y (left_ne_zero_of_mul ne),
    lengthMod_sum (V.apart_chart (fun p _ => int p) fun _ _ _ => nonneg _ _), size_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  by_cases good : law.Good p
  swap; · simp [V.chart_of_not_good good]
  by_cases zero : c (x - log p) = 0
  · simp [base, zero]
  have close := abs_le.1 (near _ zero)
  have := lengthMod_chart_le (u := u + log θ) (v := x - log p + log θ) (a := exp (x - log p) * c (x - log p)) (B := B) hM good
    (by linarith [close.2, log_le_self (Nat.cast_nonneg p)]) (abs_le.2 ⟨by linarith [close.2], by linarith [close.1]⟩) hκ (int p)
    (fun g => ⟨nonneg _ _, mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (bound _).1 (unit _).2) (exp_pos _).le⟩)
    (by rw [exp_add, exp_log hθ]; gcongr; exact (bound _).2)
    fun g ne κ' m le => Finset.mem_filter.2 ⟨m, mem g⁻¹ (right_ne_zero_of_mul (right_ne_zero_of_mul ne)) κ' m
      (by rwa [← dist_mul_left g, mul_inv_cancel_left])⟩
  rw [show x - log p + log θ + log p = x + log θ by ring] at this
  simpa only [base, V.chart_const good, size_smul, P.size_eq good.1] using this

theorem lengthMod_far_le [IsSpace W] (hr : 0 < r) (hc : BaseCurve.IsDivisor c) (le : ∀ v, c v ≤ θ)
    (near : ∀ v, c v ≠ 0 → |v - u| ≤ (2 * h)⁻¹) {Ω : Set K} (hΩ : MeasurableSet Ω)
    (mem : ∀ s ∈ Ω, ∀ κ' ∈ N.points, dist (s * κ') κ ≤ 8 * r → far κ' ≤ Y) :
    lengthMod (X.farDepth V fun y => c y.u * Ω.indicator 1 y.sheet) (X.old (M (u + log θ) κ)) Y ≤
      (N.points.card + 1) * ε * Weil.deg c := by
  have hh : 0 < h := one_pos.trans_le hM.one_le
  have hε := error_nonneg hM
  obtain ⟨χ, χ0, χ1, unit⟩ := exists_continuous_zero_one_of_isClosed (Metric.isOpen_thickening (δ := r) (E := Ω)).isClosed_compl
    isClosed_closure (disjoint_compl_left_iff.2 (Metric.closure_subset_thickening hr Ω))
  obtain ⟨ψ, ψ0, ψ1, unit'⟩ := exists_continuous_zero_one_of_isClosed (Metric.isOpen_ball (x := u) (ε := h⁻¹)).isClosed_compl
    Metric.isClosed_closedBall (disjoint_compl_left_iff.2 (Metric.closedBall_subset_ball (inv_strictAnti₀ hh (lt_two_mul_self hh))))
  refine le_of_forall_pos_le_add fun η pos => ?_
  obtain ⟨η', pos', small⟩ := exists_pos_mul_lt pos ((N.points.card + 1) * ε + relVal (X.old (M (u + log θ) κ)) Y)
  obtain ⟨g, -, close, cont, hg⟩ := hc.integrable.exists_hasCompactSupport_integral_sub_le pos'
  let c' (v) := max 0 (min (g v) (θ * ψ v))
  have cont' : Continuous c' := by fun_prop
  have near' (v) (ne : c' v ≠ 0) : |v - u| ≤ h⁻¹ := le_of_lt <| by_contra fun out => ne (by simp [c', ψ0 out])
  have hc' : BaseCurve.IsDivisor c' := ⟨fun _ => le_max_left .., cont'.integrable_of_hasCompactSupport
    (.of_support_subset_isCompact (isCompact_closedBall u h⁻¹) near')⟩
  have closer (v) : |c v - c' v| ≤ ‖c v - g v‖ := by
    have h0 : 0 ≤ c v := hc.nonneg v
    have : c v ≤ θ * ψ v := by
      by_cases zero : c v = 0
      · exact zero.trans_le (mul_nonneg hθ.le (unit' v).1)
      · simpa [ψ1 (near v zero)] using le v
    simp only [c', Real.norm_eq_abs]; grind
  have int : Integrable fun v => ‖c v - g v‖ := (hc.integrable.sub hg).norm
  have hD := isDivisor_mul_indicator hc hΩ
  have hD' := isDivisor_mul_indicator hc' hΩ
  have h₁ := lengthMod_le_of_continuous (Y := Y) X hM hθ hκ lim cont' (fun v => ⟨hc'.nonneg v,
      max_le hθ.le (min_le_of_right_le (mul_le_of_le_one_right hθ.le (unit' v).2))⟩) near' χ.continuous unit fun s ne κ' m le => by
    obtain ⟨s', m', lt⟩ := Metric.mem_thickening_iff.1 (by_contra fun out => ne (χ0 out))
    exact mem s' m' κ' m (by linarith [dist_triangle_left (s' * κ') κ (s * κ'), dist_mul_right s s' κ'])
  replace h₁ := (lengthMod_mono (X.farDepth_mono V hD'.integrable (F := fun y => c' y.u * χ y.sheet) (Pt.integrable_iff.2
    (hc'.integrable.mul_prod (χ.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)))) fun y =>
      mul_le_mul_of_nonneg_left (indicator_apply_le' (fun m => (χ1 (subset_closure m)).ge) fun _ => (unit _).1)
        (hc'.nonneg _)) le_rfl le_rfl).trans h₁
  have h₂ := (le_abs_self _).trans (abs_lengthMod_depth_sub_le (X.farDepth_nonneg V hD) (X.farDepth_nonneg V hD')
    (X.old (M (u + log θ) κ)) Y)
  rw [X.norm_farDepth_sub V hD.integrable hD'.integrable] at h₂
  have h₃ : ∫ y : Pt K, |c y.u * Ω.indicator 1 y.sheet - c' y.u * Ω.indicator 1 y.sheet| ≤ η' := by
    refine (integral_mono (hD.integrable.sub hD'.integrable).abs (integrable_base int) fun y => ?_).trans ((deg_base _).trans_le close)
    by_cases m : y.sheet ∈ Ω
    · simpa [m, base] using closer y.u
    · simp [m, base]
  have h₄ : Weil.deg c' ≤ Weil.deg c + η' := by
    have := integral_mono hc'.integrable (hc.integrable.add int) fun v =>
      show c' v ≤ c v + ‖c v - g v‖ by linarith [(abs_le.1 (closer v)).1]
    rw [integral_add' hc.integrable int] at this
    exact this.trans (add_le_add le_rfl close)
  linarith [mul_le_mul_of_nonneg_right h₃ (relVal_nonneg (X.old (M (u + log θ) κ)) Y),
    mul_le_mul_of_nonneg_left h₄ (show 0 ≤ (N.points.card + 1) * ε by positivity)]

end Congruence

end FontaineMazurTheory.Cover.Sheet
