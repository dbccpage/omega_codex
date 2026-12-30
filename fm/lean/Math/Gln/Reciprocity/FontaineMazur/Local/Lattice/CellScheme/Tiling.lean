import Gln.Reciprocity.FontaineMazur.Local.Lattice.CellScheme.SmallDefects
import Gln.Reciprocity.FontaineMazur.Local.Fibres.Cells
import Gln.Reciprocity.FontaineMazur.Local.Fibres.SharpCells.Barycentre

noncomputable section

open Real MeasureTheory Set CatZeroCone EuclideanCone
open scoped NNReal

namespace FontaineMazurTheory.Local.Lattice.Scheme

variable {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ} {ι : Type} {Q : Classes K ι} {g : Gauge K} {M : ℝ}

theorem dist_inv_inv (g : Gauge K) (x y : Pt K) : g.dist x⁻¹ y⁻¹ = g.dist x y := by
  rw [g.dist_comm x, Gauge.dist, Gauge.dist, inv_inv, g.len_comm]

variable (Q g M) in
structure Tiling where
  Cell : Type
  [fintype : Fintype Cell]
  pt : Cell → Pt K
  cls : Cell → ι × ι
  cell : SimpleFunc (Pt K) (Option Cell)
  abs_u_le : ∀ k, |(pt k).u| ≤ 2
  cls_mem : ∀ k, (Q.base (cls k))⁻¹ * (pt k).sheet ∈ Q.coarse
  near : ∀ {w k}, cell w = some k → g.dist (pt k) w⁻¹ < 1
  mem_iff : ∀ j w, (∃ k, cell w = some k ∧ cls k = j) ↔ w ∈ strip (-1) 0 ∧ (Q.base j)⁻¹ * w⁻¹.sheet ∈ Q.coarse
  thin : ∀ r > 0, volume {w | ∃ w', g.dist w w' ≤ r ∧ cell w' ≠ cell w} ≤ .ofReal (M * r)

attribute [instance] Tiling.fintype

theorem nonempty_tiling (h : g.Doubling M) (fine : ∀ x, g.len x < 1 → x.sheet ∈ Q.coarse)
    (distinct : ∀ j l, (Q.base j)⁻¹ * Q.base l ∈ Q.coarse → j = l) : Nonempty (Tiling Q g (64 * M ^ 2 + 4)) := by
  classical
  obtain ⟨c, mem, near, thin⟩ := h.exists_rounding (a := -1) (b := 0) (ϱ := 1) (by norm_num) (by norm_num)
  let s := c.range.filter fun k => ∃ j, (Q.base j)⁻¹ * k⁻¹.sheet ∈ Q.coarse
  choose cls spec using fun k : s => (Finset.mem_filter.1 k.2).2
  let cell : SimpleFunc (Pt K) (Option s) :=
    .piecewise (strip (-1) 0) measurableSet_strip (c.map fun k => if h : k ∈ s then some ⟨k, h⟩ else none) (.const _ none)
  have iff w (k : s) : cell w = some k ↔ w ∈ strip (-1) 0 ∧ c w = k := by
    simp only [cell, SimpleFunc.piecewise_apply, SimpleFunc.map_apply, SimpleFunc.const_apply]
    grind
  have same {w} (h : w ∈ strip (-1) 0) (b : K) : b * w⁻¹.sheet ∈ Q.coarse ↔ b * (c w)⁻¹.sheet ∈ Q.coarse := by
    rw [← Q.coarse.mul_mem_cancel_right (fine _ ((dist_inv_inv g _ _).trans_lt (near w h))) (y := b * (c w)⁻¹.sheet)]
    simp [mul_assoc]
  refine ⟨s, fun k => k.1⁻¹, cls, cell, fun k => ?_, spec, fun {w k} e => ?_, fun j w => ?_, fun r hr => ?_⟩
  · obtain ⟨w, e⟩ := c.mem_range.1 (Finset.mem_filter.1 k.2).1
    obtain ⟨a, b⟩ := e ▸ mem w
    simp [abs_le]; constructor <;> linarith
  · obtain ⟨a, b⟩ := (iff w k).1 e
    rw [dist_inv_inv, ← b]; exact near w a
  · simp only [iff]
    refine ⟨fun ⟨k, ⟨a, b⟩, e⟩ => ⟨a, by rw [same a, b, ← e]; exact spec k⟩, fun ⟨a, b⟩ => ?_⟩
    rw [same a] at b
    have m : c w ∈ s := Finset.mem_filter.2 ⟨c.mem_range_self w, j, b⟩
    exact ⟨⟨_, m⟩, ⟨a, rfl⟩, distinct _ _ (by simpa [mul_assoc] using mul_mem (spec ⟨_, m⟩) (inv_mem b))⟩
  · have sub : {w | ∃ w', g.dist w w' ≤ r ∧ cell w' ≠ cell w} ⊆
        {x ∈ strip (-1) 0 | ∃ y, g.dist x y ≤ r ∧ c y ≠ c x} ∪ (strip (-1 - r) (-1 + r) ∪ strip (-r) r) := by
      rintro w ⟨w', le, ne⟩
      have := Gauge.u_mem_of_dist_le le
      by_contra n
      refine ne (Option.ext fun k => ?_)
      simp only [iff, strip, mem_union, mem_setOf_eq, mem_Icc] at n this ⊢
      grind
    grw [measure_mono sub, measure_union_le, measure_union_le, thin r hr, volume_strip, volume_strip,
      ← ENNReal.ofReal_add (by linarith) (by linarith), ← ENNReal.ofReal_add (by norm_num; positivity) (by linarith)]
    exact ENNReal.ofReal_le_ofReal (by linarith)

namespace Tiling

variable (τ : Tiling Q g M) (T : Sites K Λ) (b : ℝ) (x y : Pt K) (k : τ.Cell)

theorem mem_strip {τ : Tiling Q g M} {w y : Pt K} {k} (h : τ.cell (y⁻¹ * w) = some k) : w ∈ strip (y.u - 1) y.u := by
  obtain ⟨a, b⟩ := ((τ.mem_iff _ _).1 ⟨k, h, rfl⟩).1
  simp at a b
  constructor <;> linarith

open Classical in
def weight (v : T.Place) : ℝ := (if τ.cell (y⁻¹ * ((T.frob v)⁻¹ * x)) = some k then 1 else 0) / T.prime v

theorem weight_nonneg (v) : 0 ≤ τ.weight T x y k v := by unfold weight; positivity

theorem weight_regular : Measurable (τ.weight T x y k) ∧ Integrable (τ.weight T x y k) := by
  have w : IsWeight ({w | τ.cell (y⁻¹ * w) = some k}.indicator 1) :=
    isWeight_indicator (measurable_const_mul y⁻¹ (τ.cell.measurableSet_fiber (some k))) fun _ => mem_strip
  have e : τ.weight T x y k = T.weight ({w | τ.cell (y⁻¹ * w) = some k}.indicator 1) x := by
    classical
    ext v; simp [weight, Sites.weight, indicator_apply]
  rw [e]
  exact ⟨(T.measurable_weight w.measurable).of_uncurry_left, w.integrable_weight T x⟩

variable {τ T x y k} in
theorem cell_eq {a : ℝ} {v} (h : a * τ.weight T x y k v ≠ 0) : τ.cell (y⁻¹ * ((T.frob v)⁻¹ * x)) = some k := by
  by_contra n; simp [weight, n] at h

variable {τ T x y k} in
theorem apart {a : ℝ} {l} (ne : k ≠ l) (v) : a * τ.weight T x y k v = 0 ∨ a * τ.weight T x y l v = 0 := by
  by_contra! n; exact ne (Option.some_inj.1 ((cell_eq n.1).symm.trans (cell_eq n.2)))

@[simps] def probe : Probe T τ.Cell :=
  have nonneg k v : 0 ≤ (if y.u + b < x.u then x.freq else 0) * τ.weight T x y k v := mul_nonneg (by positivity) (τ.weight_nonneg ..)
  { fn k v := (if y.u + b < x.u then x.freq else 0) * τ.weight T x y k v
    nonneg
    measurable k := (τ.weight_regular T x y k).1.const_mul _
    integrable k := (τ.weight_regular T x y k).2.const_mul _
    disjoint h h' := Option.some_inj.1 ((cell_eq h).symm.trans (cell_eq h'))
    apart := T.chart.apart (fun k _ => (τ.weight_regular T x y k).2.const_mul _) (fun k _ => nonneg k) fun _ _ _ _ => apart
    rep k := x * τ.pt k * y⁻¹ }

variable {b}

theorem fits {bad : Finset ℕ} (le : ∀ p ∈ bad, (p : ℝ) ≤ exp b) : (τ.probe T b x y).Fits bad g 1 y.u := by
  intro k v ne
  have e := cell_eq ne
  have far : y.u + b < x.u := by by_contra n; simp [n] at ne
  have hp := (T.prime_or v).resolve_left fun n => by simp [weight, n] at ne
  have top := (mem_strip e).2
  refine ⟨hp, fun m => ?_, ?_, ?_⟩
  · rw [T.u_frob_inv_mul] at top
    linarith [(log_le_iff_le_exp (Nat.cast_pos.2 hp.pos)).2 (le _ m)]
  · simp only [probe_fn, if_pos far, weight, if_pos e, mul_one_div, ← T.frequency_frob_inv_mul x hp.ne_zero]
    exact exp_le_exp.2 top
  · have := τ.near e
    rw [← g.dist_mul_left _ _ x, ← g.dist_mul_right _ _ y⁻¹] at this
    simpa only [probe_rep, pow_one, show x * (y⁻¹ * ((T.frob v)⁻¹ * x))⁻¹ * y⁻¹ = T.frob v by group] using this

variable {x y} in
theorem depth_eq (far : y.u + b < x.u) : (τ.probe T b x y).depth k = x.freq • T.chart (τ.weight T x y k) := by
  simp only [Probe.depth, probe, if_pos far, T.chart.fun_const_mul _ (τ.weight_regular T x y k).2]

def marking (z : τ.Cell → RealFiltration G.Sub) : SimpleFunc (Pt K) (RealFiltration G.Sub) :=
  (τ.cell.comp (y⁻¹ * ·) (measurable_const_mul _)).map (·.elim 0 z)

variable {z : τ.Cell → RealFiltration G.Sub}

theorem marking_apply (w) : τ.marking y z w = (τ.cell (y⁻¹ * w)).elim 0 z := rfl

theorem forall_marking {p : RealFiltration G.Sub → Prop} (zero : p 0) (h : ∀ k, p (z k)) (w) : p (τ.marking y z w) := by
  rw [marking_apply]; cases τ.cell _; exacts [zero, h _]

variable {τ y} in
theorem exists_cell {w} (h : τ.marking y z w ≠ 0) : ∃ k, τ.cell (y⁻¹ * w) = some k :=
  Option.ne_none_iff_exists'.1 fun e => h (by rw [marking_apply, e]; rfl)

theorem isStepMarking {M' : ℝ} (le : M ≤ M') (one : 1 ≤ M') (zero : IsMarkValue y.u M' (0 : RealFiltration G.Sub))
    (h : ∀ k, IsMarkValue y.u M' (z k)) : IsStepMarking g y.u M' (τ.marking y z) where
  mem_strip ne := let ⟨_, e⟩ := exists_cell ne; ⟨by linarith [(mem_strip e).1], (mem_strip e).2⟩
  value := τ.forall_marking y zero h
  thin r hr := by
    refine le_trans ?_ ((τ.thin r hr.1).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right le hr.1.le)))
    refine le_of_le_of_eq (measure_mono ?_) (measure_preimage_mul _ y⁻¹ _)
    exact fun w ⟨w', le, ne⟩ => ⟨y⁻¹ * w', by rwa [g.dist_mul_left], fun e => ne (by simp only [marking_apply, e])⟩

theorem stepEta_marking : T.stepEta (τ.marking y z) x =
    x.freq⁻¹.toNNReal • barycentre .univ (fun k => x.freq • T.chart (τ.weight T x y k)) z := by
  simp only [← T.chart.fun_const_mul _ (τ.weight_regular T x y _).2]
  refine T.stepEta_eq (fun k _ => (τ.weight_regular T x y k).2.const_mul _)
    (fun k _ v => mul_nonneg (by positivity) (τ.weight_nonneg ..)) (fun _ _ _ _ => apart)
    (fun k _ v ne => by rw [marking_apply, cell_eq ne]; rfl) fun v ne => ?_
  obtain ⟨k, e⟩ := exists_cell ne
  classical
  simp [weight, e, ite_div, div_eq_mul_inv]

open Registers in
theorem dist_stepEta [Registers G] {A : Type} [Finite A] [Nonempty A] (z : τ.Cell → Point G A) (t : ℝ) (far : y.u + b < x.u)
    (pos : 0 < totalSize (τ.probe T b x y).depth) :
    dist (Point.filt (bary (τ.probe T b x y).apart z))
      (T.stepEta (τ.marking (y * .central (-t)) fun k => ((exp t).toNNReal • z k).filt) (x * .central (-t))) =
      |exp t * totalSize (τ.probe T b x y).depth / x.freq - 1| * ‖bary (τ.probe T b x y).apart z‖ := by
  have w k : τ.weight T (x * .central (-t)) (y * .central (-t)) k = τ.weight T x y k := by
    ext v
    rw [weight, weight, show (y * .central (-t))⁻¹ * ((T.frob v)⁻¹ * (x * .central (-t))) = y⁻¹ * ((T.frob v)⁻¹ * x) by
      ext <;> simp; ring]
  have f : (x * .central (-t)).freq = x.freq / exp t := by simp [Pt.freq, exp_add, exp_neg, div_eq_mul_inv]
  have e : T.stepEta (τ.marking (y * .central (-t)) fun k => ((exp t).toNNReal • z k).filt) (x * .central (-t)) =
      (exp t * totalSize (τ.probe T b x y).depth / x.freq).toNNReal • Point.filt (bary (τ.probe T b x y).apart z) := by
    rw [stepEta_marking, filt_bary, smul_smul, ← Real.toNNReal_mul (by positivity), f]
    congr 1
    · congr 1
      change _ = _ * (totalSize (τ.probe T b x y).depth)⁻¹
      field_simp
    refine barycentre_eq_barycentre fun u => Finset.sum_congr rfl fun k _ => ?_
    rw [Point.filt_smul, w, pairing_smul_right (smul_nonneg (by positivity)
      (T.chart.nonneg (τ.weight_regular T x y k).2 (τ.weight_nonneg T x y k))), smul_smul, Real.coe_toNNReal _ (exp_pos t).le,
      mul_div_cancel₀ _ (exp_pos t).ne', ← τ.depth_eq T k far]
  rw [e, ← Point.norm_filt, ← sq_eq_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) (EuclideanCone.norm_nonneg _)), EuclideanCone.dist_sq_eq,
    EuclideanCone.norm_smul, EuclideanCone.inner_smul_right, EuclideanCone.inner_self, Real.coe_toNNReal _ (by positivity), mul_pow |_|, sq_abs]
  ring

end Tiling

end FontaineMazurTheory.Local.Lattice.Scheme
