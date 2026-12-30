import Gln.Reciprocity.FontaineMazur.Local.Fibres.SharpCells.Defs

noncomputable section

open MeasureTheory Set Real Filter Topology MetricLattice RealFiltration
open scoped NNReal CatZeroCone RealInnerProductSpace

namespace FontaineMazurTheory.Local

open Cover

variable {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ} {g : Gauge K} (T : Sites K Λ)
  {w w' : T.Place → ℝ} {x : SimpleFunc T.Place (RealFiltration G.Sub)} {a y : RealFiltration G.Sub} {ι : Type*}
  {s : Finset ι} {f : ι → T.Place → ℝ} {z : SimpleFunc (Pt K) (RealFiltration G.Sub)} {X : Pt K} {u₀ M M' R : ℝ}

namespace Sites

def simplePairing (w : T.Place → ℝ) (x : SimpleFunc T.Place (RealFiltration G.Sub)) (y : RealFiltration G.Sub) : ℝ :=
  ∑ a ∈ x.range, pairing (T.chart ((x ⁻¹' {a}).indicator w)) y a

variable (x) in
theorem apart_fibres (hw : Integrable w) (nonneg : 0 ≤ w) :
    Depth.Apart x.range fun a => T.chart ((x ⁻¹' {a}).indicator w) :=
  T.chart.apart (fun a _ => hw.indicator (x.measurableSet_fiber a)) (fun _ _ => indicator_nonneg fun v _ => nonneg v)
    fun a _ b _ ne v => by by_cases h : x v = a <;> simp [h, ne]

theorem sum_size_fibres_le (hw : Integrable w) (nonneg : 0 ≤ w) (le : ∀ v, ‖x v‖ ≤ R) :
    ∑ a ∈ x.range, size (T.chart ((x ⁻¹' {a}).indicator w)) * ‖a‖ ≤ (∫ v, w v) * R := by
  classical
  have int a := hw.indicator (x.measurableSet_fiber a)
  have : ∑ a ∈ x.range, size (T.chart ((x ⁻¹' {a}).indicator w)) = ∫ v, w v := by
    simp only [T.chart.size_eq (int _)]
    rw [← integral_finsetSum _ fun a _ => int a]
    simp [indicator_apply]
  rw [← this, Finset.sum_mul]
  refine Finset.sum_le_sum (SimpleFunc.forall_mem_range.2 fun v => mul_le_mul_of_nonneg_left (le v) ?_)
  exact size_nonneg (T.chart.indicator_nonneg hw nonneg (x.measurableSet_fiber _))

variable (x) in
theorem isBarycentre_simpleCentre (hw : Integrable w) (nonneg : 0 ≤ w) :
    IsBarycentre (T.simplePairing w x) (T.simpleCentre w x) := isBarycentre_barycentre (T.apart_fibres x hw nonneg) id

theorem simplePairing_const (h : ∀ v, w v ≠ 0 → x v = a) : T.simplePairing w x y = pairing (T.chart w) y a := by
  have zero b (ne : ∀ v, w v ≠ 0 → x v ≠ b) : (x ⁻¹' {b}).indicator w = 0 :=
    funext fun v => indicator_apply_eq_zero.2 fun e => by_contra fun k => ne v k e
  rw [simplePairing, Finset.sum_eq_single a, (indicator_eq_self (s := x ⁻¹' {a})).2 h]
  · intro b _ ne; simp [zero b fun v k => h v k ▸ ne.symm]
  · intro ne; simp [zero a fun v _ e => ne (e ▸ x.mem_range_self v)]

theorem simplePairing_add (hw : Integrable w) (hw' : Integrable w') (disj : w ⊓ w' = 0) :
    T.simplePairing (w + w') x y = T.simplePairing w x y + T.simplePairing w' x y := by
  rw [simplePairing, simplePairing, simplePairing, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have m := x.measurableSet_fiber a
  rw [indicator_add', T.chart.map_add (hw.indicator m) (hw'.indicator m), pairing_add_depth]
  refine T.chart.inf_eq_zero (hw.indicator m) (hw'.indicator m) (funext fun v => ?_)
  by_cases h : x v = a
  · simpa [h] using congrFun disj v
  · simp [h]

theorem simplePairing_sum {x' : ι → RealFiltration G.Sub} (hf : ∀ i ∈ s, Integrable (f i)) (nonneg : ∀ i ∈ s, 0 ≤ f i)
    (disj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ v, f i v = 0 ∨ f j v = 0) (eq : ∀ i ∈ s, ∀ v, f i v ≠ 0 → x v = x' i) :
    T.simplePairing (∑ i ∈ s, f i) x y = ∑ i ∈ s, pairing (T.chart (f i)) y (x' i) := by
  induction s using Finset.cons_induction with
  | empty => simp [simplePairing]
  | cons i s hi ih =>
    simp only [Finset.forall_mem_cons] at hf nonneg eq disj
    rw [Finset.sum_cons, Finset.sum_cons, T.simplePairing_add hf.1 (integrable_finsetSum' _ hf.2),
      T.simplePairing_const eq.1, ih hf.2 nonneg.2 (fun j h => (disj.2 j h).2) eq.2]
    ext v
    simp only [Pi.inf_apply, Finset.sum_apply, Pi.zero_apply]
    by_cases h : f i v = 0
    · rw [h]; exact min_eq_left (Finset.sum_nonneg fun j h => nonneg.2 j h v)
    · rw [Finset.sum_eq_zero fun j k => (disj.1.2 j k (by rintro rfl; exact hi k) v).resolve_left h]
      exact min_eq_right (nonneg.1 v)

theorem abs_simplePairing_sub_le (hw : Integrable w) (nonneg : 0 ≤ w) (le : ∀ v, ‖x v‖ ≤ R) (y y' : RealFiltration G.Sub) :
    |T.simplePairing w x y - T.simplePairing w x y'| ≤ (∫ v, w v) * R * dist y y' := by
  grw [← T.sum_size_fibres_le hw nonneg le, simplePairing, simplePairing, ← Finset.sum_sub_distrib,
    Finset.abs_sum_le_sum_abs, Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  simpa using abs_pairing_sub_le (T.chart.indicator_nonneg hw nonneg (x.measurableSet_fiber a)) y y' a a

theorem dist_simpleCentre_le {e : T.Place → ℝ} (hw : Integrable w) (hw' : Integrable w') (he : Integrable e)
    (m : MeasurableSet {v | w' v ≠ w v}) (nonneg : 0 ≤ w') (le : w' ≤ w) (e0 : 0 ≤ e) (small : ∀ v, w' v ≠ w v → w v ≤ e v)
    (hR : 0 ≤ R) (norm : ∀ v, ‖x v‖ ≤ R) : dist (T.simpleCentre w x) (T.simpleCentre w' x) ≤ 2 * ((∫ v, e v) * R) := by
  set B := {v | w' v ≠ w v}
  have split {f} (hf : Integrable f) (h : 0 ≤ f) y :
      T.simplePairing f x y = T.simplePairing (B.indicator f) x y + T.simplePairing (Bᶜ.indicator f) x y := by
    rw [← T.simplePairing_add (hf.indicator m) (hf.indicator m.compl)
      (indicator_inf_indicator_eq_zero h h disjoint_compl_right), indicator_self_add_compl]
  have lip {f} (hf : Integrable f) (h : 0 ≤ f) (le : f ≤ w) y y' :
      |T.simplePairing (B.indicator f) x y - T.simplePairing (B.indicator f) x y'| ≤ (∫ v, e v) * R * dist y y' := by
    grw [T.abs_simplePairing_sub_le (hf.indicator m) (indicator_nonneg fun v _ => h v) norm,
      integral_mono (hf.indicator m) he (indicator_le' (fun v h => (le v).trans (small v h)) fun v _ => e0 v)]
  have := integral_nonneg (μ := volume) e0
  refine (T.isBarycentre_simpleCentre x hw (nonneg.trans le)).dist_le (T.isBarycentre_simpleCentre x hw' nonneg)
    (by positivity) ?_
  simp only [split hw (nonneg.trans le), split hw' nonneg,
    show Bᶜ.indicator w' = Bᶜ.indicator w from indicator_congr fun _ h => not_not.1 h]
  generalize T.simpleCentre w x = y, T.simpleCentre w' x = y'
  linarith [(abs_le.1 (lip hw (nonneg.trans le) le_rfl y y')).2, (abs_le.1 (lip hw' nonneg le y y')).1]

theorem stepEta_eq_simpleCentre (hw : Integrable w) (nonneg : 0 ≤ w)
    (eq : ∀ v, z ((T.frob v)⁻¹ * X) ≠ 0 → w v = X.freq / T.prime v) :
    T.stepEta z X = X.freq⁻¹.toNNReal • T.simpleCentre w (T.stepData z X) := by
  refine congrArg _ (barycentre_eq_barycentre fun y => Finset.sum_congr rfl fun a _ => ?_)
  obtain rfl | ne := eq_or_ne a 0
  · rw [id, pairing_zero_right (T.chart.indicator_nonneg hw nonneg (SimpleFunc.measurableSet_fiber ..)),
      ← pairing_zero_depth y 0, ← T.chart.map_zero]
    congr 2; ext v; simp +contextual
  · rw [indicator_congr (g := w)]
    rintro v rfl
    rw [indicator_of_mem (by exact ne), eq v ne]

theorem stepEta_eq {x : ι → RealFiltration G.Sub} (hf : ∀ i ∈ s, Integrable (f i)) (nonneg : ∀ i ∈ s, 0 ≤ f i)
    (disj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ v, f i v = 0 ∨ f j v = 0)
    (eq : ∀ i ∈ s, ∀ v, f i v ≠ 0 → z ((T.frob v)⁻¹ * X) = x i)
    (sum : ∀ v, z ((T.frob v)⁻¹ * X) ≠ 0 → ∑ i ∈ s, f i v = X.freq / T.prime v) :
    T.stepEta z X = X.freq⁻¹.toNNReal • barycentre s (fun i => T.chart (f i)) x := by
  rw [T.stepEta_eq_simpleCentre (integrable_finsetSum' _ hf) (Finset.sum_nonneg nonneg) (by simpa using sum)]
  exact congrArg _ (barycentre_eq_barycentre fun y => T.simplePairing_sum (x := T.stepData z X) hf nonneg disj eq)

def stripDepth (a b : ℝ) (X : Pt K) (v : T.Place) : ℝ := X.freq * T.weight ((strip a b).indicator 1) X v

theorem integrable_stripDepth (a b : ℝ) (X : Pt K) : Integrable (T.stripDepth a b X) :=
  ((isWeight_strip a b).integrable_weight T X).const_mul _

theorem stripDepth_nonneg (a b : ℝ) (X : Pt K) : 0 ≤ T.stripDepth a b X := fun v =>
  mul_nonneg X.frequency_pos₂.le (T.weight_nonneg X (indicator_nonneg fun _ _ => zero_le_one) v)

end Sites

theorem IsMarkValue.mono (h : IsMarkValue u₀ M y) (le : M ≤ M') : IsMarkValue u₀ M' y :=
  ⟨h.mean_eq, fun R hR => (h.approx R hR).imp fun _ k => ⟨k.1, k.2.1.mono (by gcongr), k.2.2.mono (by gcongr)⟩⟩

theorem Step.mass_eq : CompleteMetricLattice.mass G.Sub = 1 := G.dim_eq

theorem Step.norm_le (h : y.IsBounded R) (hR : 0 ≤ R) : ‖y‖ ≤ R := by
  simpa only [mass_eq, sqrt_one, mul_one] using h.norm_le hR

theorem Step.abs_norm_sub_le (a y : RealFiltration G.Sub) : |‖a‖ - ‖y‖| ≤ dist a y := by
  refine abs_le_of_sq_le_sq ?_ dist_nonneg
  rw [EuclideanCone.dist_sq_eq]
  linarith [EuclideanCone.inner_le_norm_mul_norm a y]

theorem Step.dist_translate (y : RealFiltration G.Sub) (c : ℝ) : dist y (y.translate c) = |c| := by
  simp only [y.dist_translate c, mass_eq, sqrt_one, mul_one]

theorem Step.mean_translate (y : RealFiltration G.Sub) (c : ℝ) : (y.translate c).mean = y.mean + c := by
  simp only [RealFiltration.mean_translate, mass_eq, mul_one]

theorem Step.coe_toNNReal_inv_frequency (X : Pt K) : (X.freq⁻¹.toNNReal : ℝ) = X.freq⁻¹ := Real.coe_toNNReal _ (by positivity)

theorem IsMarkValue.norm_le (h : IsMarkValue u₀ M y) (hM : 0 ≤ M) : ‖y‖ ≤ M + 1 := by
  obtain ⟨y', near, bounded, -⟩ := h.approx 1 le_rfl
  linarith [Step.norm_le bounded (by positivity), (abs_le.1 (Step.abs_norm_sub_le y y')).2]

namespace IsStepMarking

variable (h : IsStepMarking g u₀ M z) (X)
include h

theorem mono (le : M ≤ M') : IsStepMarking g u₀ M' z :=
  ⟨fun ne => ⟨by linarith [(h.mem_strip ne).1], (h.mem_strip ne).2⟩, fun w => (h.value w).mono le,
    fun r hr => (h.thin r hr).trans (by have := hr.1; gcongr)⟩

theorem stepEta_eq : T.stepEta z X = X.freq⁻¹.toNNReal • T.simpleCentre (T.stripDepth (u₀ - M) u₀ X) (T.stepData z X) :=
  T.stepEta_eq_simpleCentre (T.integrable_stripDepth ..) (T.stripDepth_nonneg _ _ _) fun v ne => by
    simp [Sites.stripDepth, Sites.weight, h.mem_strip ne, div_eq_mul_inv]

theorem sum_size_le (hM : 0 ≤ M) : ∑ a ∈ (T.stepData z X).range,
    size (T.chart ((T.stepData z X ⁻¹' {a}).indicator (T.stripDepth (u₀ - M) u₀ X))) * ‖id a‖ ≤
      X.freq * (10 * (M + 1) ^ 2) := by
  refine (T.sum_size_fibres_le (T.integrable_stripDepth ..) (T.stripDepth_nonneg _ _ _)
    fun v => (h.value _).norm_le hM).trans ?_
  simp only [Sites.stripDepth, integral_const_mul]
  grw [T.integral_weight_strip_le X (by linarith)]
  linarith

theorem norm_stepEta_le (hM : 0 ≤ M) : ‖T.stepEta z X‖ ≤ 10 * (M + 1) ^ 2 := by
  rw [h.stepEta_eq, EuclideanCone.norm_smul, Step.coe_toNNReal_inv_frequency, inv_mul_le_iff₀ X.frequency_pos₂]
  exact (norm_barycentre_le (T.apart_fibres _ (T.integrable_stripDepth ..) (T.stripDepth_nonneg _ _ _)) id).trans
    (h.sum_size_le T X hM)

theorem htLE_stepEta (hM : 0 ≤ M) : HtLE (T.stepEta z X) (25 * (M + 1) ^ 4 * X.freq) := by
  have apart := T.apart_fibres (T.stepData z X) (T.integrable_stripDepth (u₀ - M) u₀ X) (T.stripDepth_nonneg _ _ _)
  rw [h.stepEta_eq]
  refine ((htLE_barycentre apart id).smul _).mono ?_
  rw [Step.coe_toNNReal_inv_frequency, inv_mul_le_iff₀ X.frequency_pos₂]
  linarith [pow_le_pow_left₀ ((EuclideanCone.norm_nonneg _).trans (norm_barycentre_le apart id)) (h.sum_size_le T X hM) 2]

theorem mean_stepEta : (T.stepEta z X).mean = 0 := by
  rw [h.stepEta_eq, mean_smul, Sites.simpleCentre,
    mean_barycentre (T.apart_fibres _ (T.integrable_stripDepth ..) (T.stripDepth_nonneg _ _ _)), Finset.sum_eq_zero, mul_zero]
  exact SimpleFunc.forall_mem_range.2 fun v => by simp [(h.value _).mean_eq]

end IsStepMarking

end FontaineMazurTheory.Local
