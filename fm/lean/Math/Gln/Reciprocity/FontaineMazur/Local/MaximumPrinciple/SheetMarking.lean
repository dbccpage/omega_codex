import Gln.Reciprocity.FontaineMazur.Local.MaximumPrinciple.Orbits
import Gln.Reciprocity.FontaineMazur.Local.Fibres.SharpCells.Main

noncomputable section

open MeasureTheory Set Real Filter Topology
open scoped RealInnerProductSpace NNReal

namespace FontaineMazurTheory.Local.Principle

variable {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ} {g : Gauge K} (T : Sites K Λ)
  {f : SimpleFunc K (RealFiltration G.Sub)} {u₀ M R l : ℝ}

def sheetMarking (u₀ : ℝ) (f : SimpleFunc K (RealFiltration G.Sub)) : SimpleFunc (Pt K) (RealFiltration G.Sub) :=
  (f.comp Pt.sheet TowerGroup.continuous_sheet.measurable).restrict (strip (u₀ - 1) u₀)

theorem sheetMarking_apply (w : Pt K) : sheetMarking u₀ f w = if w.u ∈ Icc (u₀ - 1) u₀ then f w.sheet else 0 := by
  classical
  rw [sheetMarking, SimpleFunc.restrict_apply _ measurableSet_strip, indicator_apply]
  exact if_congr Iff.rfl rfl rfl

def sheetData (f : SimpleFunc K (RealFiltration G.Sub)) : SimpleFunc T.Place (RealFiltration G.Sub) :=
  f.comp (fun v => (T.sheet v)⁻¹) T.measurable_sheet.inv

def sheetBarycentre (u₀ : ℝ) (f : SimpleFunc K (RealFiltration G.Sub)) (l : ℝ) : RealFiltration G.Sub :=
  (exp l)⁻¹.toNNReal • T.simpleCentre (T.stripDepth (u₀ - 1) u₀ (.central l)) (sheetData T f)

theorem stripDepth_apply (a b l : ℝ) (v : T.Place) :
    T.stripDepth a b (.central l) v = if l - log (T.prime v) ∈ Icc a b then exp l / T.prime v else 0 := by
  simp only [Sites.stripDepth, Sites.weight, strip, indicator_apply, mem_setOf_eq, T.u_frob_inv_mul, Pt.central_u, Pt.frequency_central]
  split_ifs <;> simp [div_eq_mul_inv]

theorem isStepMarking_sheetMarking {N : Subgroup K} (gap : HasGap g N) (const : ∀ k, ∀ n ∈ N, f (k * n) = f k) (hM : 4 ≤ M)
    (value : ∀ k, IsMarkValue u₀ M (f k)) : IsStepMarking g u₀ M (sheetMarking u₀ f) where
  mem_strip {w} ne := by
    rw [sheetMarking_apply, ite_ne_right_iff] at ne
    exact ⟨by linarith [ne.1.1], ne.1.2⟩
  value w := by
    rw [sheetMarking_apply]
    split_ifs
    · exact value _
    refine ⟨RealFiltration.lovasz_zero _, fun R hR => ⟨0, by rw [dist_self]; positivity, ?_, htLE_zero.mono (by positivity)⟩⟩
    have : 0 ≤ M * R := by positivity
    exact ⟨RealFiltration.const_le_iff.2 fun a ha => zero_isBounded.top a (by linarith),
      RealFiltration.le_const_iff.2 fun a ha => zero_isBounded.bot a (by linarith)⟩
  thin r hr := by
    refine (measure_mono (t := strip (u₀ - 1 - r) (u₀ - 1 + r) ∪ strip (u₀ - r) (u₀ + r)) ?_).trans ((measure_union_le ..).trans ?_)
    · rintro w ⟨w', near, ne⟩
      have u := Gauge.u_mem_of_dist_le near
      have same (lt : r < 1) : f w'.sheet = f w.sheet := by simpa using const w.sheet _ (gap _ (near.trans_lt lt))
      simp only [sheetMarking_apply, strip, mem_union, mem_setOf_eq, mem_Icc] at ne u ⊢
      grind
    rw [volume_strip, volume_strip, ← ENNReal.ofReal_add (by linarith [hr.1]) (by linarith [hr.1])]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [hr.1])

theorem stepEta_sheetMarking {x : Pt K} {e : Embedding G.toBundle G.toBundle} (h : ∀ k, f (k * x.sheet) = e.filt (f k)) :
    T.stepEta (sheetMarking u₀ f) x = e.filt (sheetBarycentre T u₀ f x.u) := by
  have int := T.integrable_stripDepth (u₀ - 1) u₀ (.central x.u)
  have nonneg := T.stripDepth_nonneg (u₀ - 1) u₀ (.central x.u)
  rw [sheetBarycentre, e.filt_smul, Sites.simpleCentre, ← barycentre_filt (T.apart_fibres _ int nonneg)]
  refine T.stepEta_eq (fun a _ => int.indicator ((sheetData T f).measurableSet_fiber a)) (fun a _ => indicator_nonneg fun v _ => nonneg v)
    (fun a _ b _ ne v => ?_) (fun a _ v ne => ?_) fun v ne => ?_
  · by_contra! both
    have ha := mem_of_indicator_ne_zero both.1
    have hb := mem_of_indicator_ne_zero both.2
    exact ne (Eq.trans (Eq.symm ha) hb)
  · obtain ⟨rfl, (inside : T.stripDepth _ _ _ v ≠ 0)⟩ := indicator_apply_ne_zero.1 ne
    rw [stripDepth_apply, ite_ne_right_iff] at inside
    rw [sheetMarking_apply, T.u_frob_inv_mul, if_pos inside.1]
    exact h _
  · rw [sheetMarking_apply, T.u_frob_inv_mul, ite_ne_right_iff] at ne
    rw [Finset.sum_eq_single_of_mem _ ((sheetData T f).mem_range_self v) fun a _ ne => indicator_of_notMem (by simpa using ne.symm) _,
      indicator_of_mem (by simp), stripDepth_apply, if_pos ne.1, Pt.freq]

theorem dist_smul_self (t : ℝ≥0) (y : RealFiltration G.Sub) : dist (t • y) y = |(t : ℝ) - 1| * ‖y‖ := by
  refine (sq_eq_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) (show 0 ≤ ‖y‖ from dist_nonneg))).1 ?_
  rw [EuclideanCone.dist_sq_eq, EuclideanCone.norm_smul, EuclideanCone.inner_smul_left, EuclideanCone.inner_self, mul_pow |_|, sq_abs]
  ring

section

variable {w : T.Place → ℝ} {x : SimpleFunc T.Place (RealFiltration G.Sub)} (hw : Integrable w) (nonneg : 0 ≤ w) (le : ∀ v, ‖x v‖ ≤ R)
include hw nonneg le

theorem norm_simpleCentre_le : ‖T.simpleCentre w x‖ ≤ (∫ v, w v) * R :=
  (norm_barycentre_le (T.apart_fibres _ hw nonneg) id).trans (T.sum_size_fibres_le hw nonneg le)

theorem dist_simpleCentre_smul {t : ℝ} (pos : 0 < t) :
    dist (t⁻¹.toNNReal • T.simpleCentre (t • w) x) (T.simpleCentre w x) ≤ 2 * (|t - 1| * ((∫ v, w v) * R)) := by
  have apart := T.apart_fibres (x := x) hw nonneg
  rw [two_mul]
  refine (dist_triangle _ (T.simpleCentre (t • w) x) _).trans (add_le_add ?_ ?_)
  · grw [dist_smul_self, norm_simpleCentre_le T (hw.smul t) (smul_nonneg pos.le nonneg) le, Real.coe_toNNReal _ (by positivity),
      show t⁻¹ - 1 = (1 - t) / t by field_simp, abs_div, abs_of_pos pos, abs_sub_comm]
    simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul]
    apply le_of_eq; field_simp
  have e : T.simpleCentre (t • w) x = barycentre x.range (fun a => T.chart ((x ⁻¹' {a}).indicator w)) fun a => t.toNNReal • a := by
    rw [barycentre_smul apart.nonneg (fun a => a), Real.coe_toNNReal _ pos.le]
    refine congrArg (barycentre _ · _) (funext fun a => ?_)
    rw [← T.chart.fun_const_mul t (hw.indicator (x.measurableSet_fiber a))]
    exact congrArg _ (funext fun v => indicator_const_mul ..)
  grw [e, Sites.simpleCentre, dist_barycentre_le apart, ← T.sum_size_fibres_le hw nonneg le, Finset.mul_sum]
  simp only [id, dist_smul_self, Real.coe_toNNReal _ pos.le, mul_left_comm, le_rfl]

end

theorem integral_stripDepth (a b l : ℝ) :
    ∫ v, T.stripDepth a b (.central l) v = exp l * ∫ v, T.weight ((strip a b).indicator 1) (.central l) v := integral_const_mul ..

theorem norm_sheetBarycentre_le (le : ∀ k, ‖f k‖ ≤ R) (l : ℝ) : ‖sheetBarycentre T u₀ f l‖ ≤ 20 * R := by
  have R0 : 0 ≤ R := dist_nonneg.trans (le 1)
  grw [sheetBarycentre, EuclideanCone.norm_smul, Real.coe_toNNReal _ (by positivity),
    norm_simpleCentre_le T (x := sheetData T f) (T.integrable_stripDepth ..) (T.stripDepth_nonneg _ _ _) fun _ => le _, integral_stripDepth,
    T.integral_weight_strip_le _ (by linarith)]
  apply le_of_eq; field_simp; ring

theorem dist_sheetBarycentre_le {β u : ℝ} (le : ∀ k, ‖f k‖ ≤ R) (near : |u - l| ≤ β) (half : β ≤ 1 / 2)
    (primes : ∀ a b, a ≤ b → b ≤ u₀ + 1 → |(∫ v, T.weight ((strip a b).indicator 1) (.central l) v) - (b - a)| ≤ β) :
    dist (sheetBarycentre T u₀ f u) (sheetBarycentre T u₀ f l) ≤ 184 * β * R := by
  have R0 : 0 ≤ R := dist_nonneg.trans (le 1)
  have β0 := (abs_nonneg _).trans near
  have data v : ‖sheetData T f v‖ ≤ R := le _
  suffices ∀ s, |s| ≤ β → dist (sheetBarycentre T u₀ f (l + s))
      ((exp l)⁻¹.toNNReal • T.simpleCentre (T.stripDepth (u₀ - 1 - β) (u₀ + β) (.central l)) (sheetData T f)) ≤ 92 * β * R by
    have h := (dist_triangle_right ..).trans (add_le_add (this _ near) (this 0 (by simpa)))
    rw [add_sub_cancel, add_zero] at h
    linarith
  intro s hs
  obtain ⟨s₁, s₂⟩ := abs_le.1 hs
  have int a b := T.integrable_stripDepth a b (.central l)
  have pos (v : T.Place) : 0 ≤ exp l / T.prime v := by positivity
  have m a b : Measurable (T.stripDepth a b (.central l)) :=
    ((T.measurable_weight (isWeight_strip a b).measurable).of_uncurry_left).const_mul _
  have e : T.stripDepth (u₀ - 1) u₀ (.central (l + s)) = exp s • T.stripDepth (u₀ - 1 - s) (u₀ - s) (.central l) := funext fun v => by
    rw [Pi.smul_apply, stripDepth_apply, stripDepth_apply, smul_eq_mul, mul_ite, mul_zero, exp_add]
    exact if_congr (by rw [add_sub_right_comm, add_mem_Icc_iff_left]) (by ring) rfl
  have mono {a b a' b'} (ha : a' ≤ a) (hb : b ≤ b') : T.stripDepth a b (.central l) ≤ T.stripDepth a' b' (.central l) := fun v => by
    rw [stripDepth_apply, stripDepth_apply]
    split_ifs with h₁ h₂
    exacts [le_rfl, (h₂ (Icc_subset_Icc ha hb h₁)).elim, pos v, le_rfl]
  have edges := T.dist_simpleCentre_le (int (u₀ - 1 - β) (u₀ + β)) (int (u₀ - 1 - s) (u₀ - s))
    ((int (u₀ - 1 - β) (u₀ + β)).sub (int (u₀ - 1 + β) (u₀ - β))) (measurableSet_eq_fun (m _ _) (m _ _)).compl (T.stripDepth_nonneg _ _ _)
    (mono (by linarith) (by linarith)) (sub_nonneg.2 (mono (by linarith) (by linarith))) (fun v ne => by
      rw [Pi.sub_apply, stripDepth_apply T (u₀ - 1 + β), if_neg, sub_zero]
      rintro ⟨h₁, h₂⟩
      rw [stripDepth_apply, stripDepth_apply, if_pos, if_pos] at ne
      exacts [ne rfl, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩]) R0 data
  have unit := dist_simpleCentre_smul T (int (u₀ - 1 - s) (u₀ - s)) (T.stripDepth_nonneg _ _ _) data (exp_pos s)
  grw [integral_stripDepth, T.integral_weight_strip_le _ (by linarith), sub_sub_sub_cancel_right, sub_sub_cancel,
    abs_exp_sub_one_le (by linarith), hs] at unit
  grw [integral_sub' (int _ _) (int _ _), integral_stripDepth, integral_stripDepth,
    sub_le_iff_le_add.1 (abs_le.1 (primes (u₀ - 1 - β) (u₀ + β) (by linarith) (by linarith))).2,
    ← le_sub_iff_add_le.1 (abs_le.1 (primes (u₀ - 1 + β) (u₀ - β) (by linarith) (by linarith))).1] at edges
  rw [sheetBarycentre, e, exp_add, mul_inv, Real.toNNReal_mul (by positivity), mul_smul, EuclideanCone.dist_smul_smul,
    Real.coe_toNNReal _ (by positivity), inv_mul_le_iff₀ (exp_pos l)]
  exact (dist_triangle_right ..).trans ((add_le_add unit edges).trans_eq (by ring))

end FontaineMazurTheory.Local.Principle
