import Gln.Reciprocity.FontaineMazur.Local.Fibres.SharpCells.Barycentre
import Gln.Reciprocity.FontaineMazur.Local.Fibres.LongMarking

noncomputable section

open MeasureTheory Set Real Filter Topology MetricLattice RealFiltration
open scoped NNReal CatZeroCone RealInnerProductSpace

namespace FontaineMazurTheory.Local

open Cover

variable {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ} {g : Gauge K}
  {z : SimpleFunc (Pt K) (RealFiltration G.Sub)} {a b A u₀ M R θ : ℝ}

namespace Step

variable (g z) in
structure Fitted (a b A : ℝ) where
  Cell : Type
  [fintype : Fintype Cell]
  divisor : Cell → Pt K → ℝ
  centre : Cell → Pt K
  le : a ≤ b
  nonneg : 0 ≤ A
  isDivisor : ∀ i, g.IsDivisor (divisor i)
  le_one : ∀ i x, divisor i x ≤ 1
  lipschitz : ∀ i, g.Lipschitz A (divisor i)
  disjoint : ∀ {i j}, i ≠ j → ∀ x, divisor i x = 0 ∨ divisor j x = 0
  mem : ∀ {i x}, divisor i x ≠ 0 → x ∈ strip a b ∧ g.dist (centre i) x ≤ 1 ∧ z x = z (centre i)

namespace Fitted

attribute [instance] fintype

variable (c : Fitted g z a b A) (T : Sites K Λ) (x X : Pt K)

def total : Pt K → ℝ := ∑ i, c.divisor i

def gap : Pt K → ℝ := (strip a b).indicator 1 - c.total

theorem isDivisor_total : g.IsDivisor c.total := .sum fun i _ => c.isDivisor i

theorem isWeight_gap : IsWeight c.gap := (isWeight_strip a b).sub c.isDivisor_total.isWeight

theorem total_eq {i x} (ne : c.divisor i x ≠ 0) : c.total x = c.divisor i x := by
  rw [total, Finset.sum_apply, Fintype.sum_eq_single i fun j h => (c.disjoint h x).resolve_right ne]

theorem total_le : c.total ≤ (strip a b).indicator 1 := fun x => by
  by_cases! h : ∀ i, c.divisor i x = 0
  · simpa [total, h] using indicator_nonneg (f := (1 : Pt K → ℝ)) (fun _ _ => zero_le_one) x
  · obtain ⟨i, h⟩ := h
    simp [c.total_eq h, (c.mem h).1, c.le_one]

theorem gap_nonneg : 0 ≤ c.gap := sub_nonneg.2 c.total_le

theorem integral_gap : ∫ x, c.gap x = b - a - ∫ x, c.total x := by
  rw [gap, integral_sub' (integrable_strip a b) c.isDivisor_total.integrable, integral_indicator_one measurableSet_strip,
    volume_real_strip c.le]

theorem integral_weight_gap :
    ∫ v, T.weight c.gap X v = (∫ v, T.weight ((strip a b).indicator 1) X v) - ∫ v, T.weight c.total X v := by
  rw [← integral_sub (T.integrable_weight_strip ..) (T.integrable_weight c.isDivisor_total X)]
  simp [Sites.weight, gap, sub_div]

theorem integral_total : ∫ x, c.total x = ∑ i, ∫ x, c.divisor i x := by
  simp only [total, Finset.sum_apply, integral_finsetSum _ fun i _ => (c.isDivisor i).integrable]

theorem sum_size : ∑ i, size (T.markDepth (c.divisor i) X) = X.freq * ∫ v, T.weight c.total X v := by
  rw [← T.size_markDepth X c.isDivisor_total.isWeight, total, T.markDepth_sum X fun i _ => (c.isDivisor i).isWeight, size_sum]

theorem apart : Depth.Apart Finset.univ fun i => T.markDepth (c.divisor i) X :=
  T.apart_markDepth X (fun i _ => (c.isDivisor i).isWeight) (fun i _ => (c.isDivisor i).nonneg) fun _ _ _ _ => c.disjoint

def steep : Fitted g z a b (2 * A) :=
  have A0 := mul_nonneg zero_le_two c.nonneg
  have lip i := ((c.lipschitz i).smul zero_le_two).inf (Gauge.lipschitz_const 1 A0)
  have zero {i x} (h : c.divisor i x = 0) : min (2 * c.divisor i x) 1 = 0 := by simp [h]
  { c with
    divisor i x := min (2 * c.divisor i x) 1
    nonneg := A0
    isDivisor i := ⟨fun x => le_min (mul_nonneg zero_le_two ((c.isDivisor i).nonneg x)) zero_le_one,
      (c.isDivisor i).hasCompactSupport.mono fun _ => mt zero, _, lip i⟩
    le_one _ _ := min_le_right ..
    lipschitz := lip
    disjoint h x := (c.disjoint h x).imp zero zero
    mem h := c.mem (mt zero h) }

theorem total_steep : c.steep.total x = min (2 * c.total x) 1 := by
  by_cases! h : ∀ i, c.divisor i x = 0
  · have k (i : c.steep.Cell) : c.steep.divisor i x = 0 := show min (2 * c.divisor i x) 1 = 0 by simp [h i]
    simp [total, h, k]
  · obtain ⟨i, h⟩ := h
    rw [c.total_eq h]
    exact c.steep.total_eq (i := i) (show min (2 * c.divisor i x) 1 ≠ 0 by grind)

theorem gap_steep : c.steep.gap x ≤ c.gap x ∧ (c.steep.gap x ≠ 0 → (strip a b).indicator 1 x ≤ 2 * c.gap x) := by
  have h := c.total_le x
  have k : 0 ≤ c.total x := c.isDivisor_total.nonneg x
  by_cases m : x ∈ strip a b <;> simp [gap, total_steep, m] at h ⊢ <;> grind

theorem dist_stepEta_le (c : Fitted g z (u₀ - M) u₀ A) (h : IsStepMarking g u₀ M z) {y : c.Cell → RealFiltration G.Sub}
    (near : ∀ i, dist (z (c.centre i)) (y i) ≤ θ) {e : Pt K → ℝ} (he : IsWeight e) (e0 : 0 ≤ e)
    (small : ∀ x, c.gap x ≠ 0 → (strip (u₀ - M) u₀).indicator 1 x ≤ 2 * e x) :
    dist (T.stepEta z X) (X.freq⁻¹.toNNReal • barycentre Finset.univ (fun i => T.markDepth (c.divisor i) X) y) ≤
      4 * (M + 1) * (∫ v, T.weight e X v) + θ * ∫ v, T.weight c.total X v := by
  have hM : 0 ≤ M := by linarith [c.le]
  have hX := X.frequency_pos₂.le
  have meas {D} (h : IsWeight D) : Measurable fun v => X.freq * T.weight D X v :=
    (T.measurable_weight h.measurable).of_uncurry_left.const_mul _
  have first := T.dist_simpleCentre_le (x := T.stepData z X) (T.integrable_stripDepth (u₀ - M) u₀ X)
    ((T.integrable_weight c.isDivisor_total X).const_mul X.freq) ((he.integrable_weight T X).const_mul (2 * X.freq))
    (measurableSet_eq_fun (meas c.isDivisor_total.isWeight) (meas (isWeight_strip ..))).compl
    (fun v => mul_nonneg hX (T.weight_nonneg X c.isDivisor_total.nonneg v))
    (fun v => mul_le_mul_of_nonneg_left (T.weight_mono X c.total_le v) hX)
    (fun v => mul_nonneg (by positivity) (T.weight_nonneg X e0 v)) (fun v ne => by
      simp only [Sites.stripDepth, Sites.weight] at ne ⊢
      grw [small _ fun k => ne (by rw [sub_eq_zero.1 k])]
      exact le_of_eq (by ring)) (by positivity) fun v => (h.value _).norm_le hM
  have eq : T.simpleCentre (fun v => X.freq * T.weight c.total X v) (T.stepData z X) =
      barycentre Finset.univ (fun i => T.markDepth (c.divisor i) X) fun i => z (c.centre i) := by
    refine barycentre_eq_barycentre fun y => ?_
    simp only [T.markDepth_eq_chart X (c.isDivisor _).isWeight]
    rw [← T.simplePairing_sum (x := T.stepData z X) (fun i _ => (T.integrable_weight (c.isDivisor i) X).const_mul _)
      (fun i _ v => mul_nonneg hX (T.weight_nonneg X (c.isDivisor i).nonneg v))]
    · exact congrArg (T.simplePairing · _ y) (funext fun v => by simp [total, T.weight_sum, Finset.mul_sum])
    · intro i _ j _ ne v
      obtain k | k := c.disjoint ne ((T.frob v)⁻¹ * X) <;> simp [Sites.weight, k]
    · exact fun i _ v ne => (c.mem fun k => ne (by simp [Sites.weight, k])).2.2
  have second := (dist_barycentre_le (c.apart T X) (fun i => z (c.centre i)) y).trans
    (Finset.sum_le_sum fun i m => mul_le_mul_of_nonneg_left (near i) (size_nonneg ((c.apart T X).nonneg i m)))
  rw [← Finset.sum_mul, sum_size, ← eq] at second
  rw [integral_const_mul] at first
  rw [h.stepEta_eq, EuclideanCone.dist_smul_smul, coe_toNNReal_inv_frequency, inv_mul_le_iff₀ X.frequency_pos₂]
  linarith [(dist_triangle ..).trans (add_le_add first second)]

theorem exists_marking {y : c.Cell → RealFiltration G.Sub} {H : ℝ} (hR : 1 ≤ R) (bounded : ∀ i, (y i).IsBounded R)
    (mean : ∀ i, (y i).mean = 0) (htLE : ∀ i, HtLE (y i) H) (large : 36 ≤ ∫ x, c.total x) :
    ∃ z' : Marking G g, z'.low = a ∧ z'.high = b ∧ 1 ≤ z'.room ∧ z'.HasOrder (3 * R) (3 * R * A) ∧
      (∀ i, HtLE (z'.value i) H) ∧ (∀ i x, c.total x = 0 → z'.divisor i x = 0) ∧ z'.mean = -(2 * R * ∫ x, c.total x) ∧
      ∀ X, z'.eta T X = (X.freq⁻¹.toNNReal • barycentre Finset.univ (fun i => T.markDepth (c.divisor i) X) y).translate
        (-(2 * R * ∫ v, T.weight c.total X v)) := by
  have pos : 0 < 3 * R := by positivity
  obtain ⟨k, hk⟩ : ∃ k : ℝ≥0, (k : ℝ) = (3 * R)⁻¹ := ⟨⟨_, by positivity⟩, rfl⟩
  have k0 : 0 < k := by rw [← NNReal.coe_pos, hk]; positivity
  have kR : k * (3 * R) = 1 := by rw [hk, inv_mul_cancel₀ pos.ne']
  have sum : ∑ i, ∫ x, ((3 * R) • c.divisor i) x = 3 * R * ∫ x, c.total x := by
    simp [integral_total, integral_const_mul, Finset.mul_sum]
  let z' : Marking G g :=
    { Cell := c.Cell, divisor i := (3 * R) • c.divisor i, value i := (k • y i).translate (-(2 / 3))
      isDivisor i := (c.isDivisor i).smul pos.le
      disjoint h x := by obtain k | k := c.disjoint h x <;> simp [k]
      low := a, high := b, low_le := c.le
      mem_range h := (c.mem (right_ne_zero_of_mul h)).1
      const_le i := Long.const_le_affine k0 (bounded i).1 (by linarith)
      le_const i := Long.affine_le_const k0 (bounded i).2 (by linarith)
      room := 9 * R
      room_pos := by positivity
      admissible i := by
        refine ⟨(Icc ((c.centre i).u - 1) ((c.centre i).u + 1)).indicator fun _ => 3 * R,
          (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc, fun x => ?_, ?_⟩
        · by_cases h : c.divisor i x = 0
          · exact (mul_eq_zero_of_right _ h).trans_le (indicator_nonneg (fun _ _ => pos.le) x.u)
          · rw [base, indicator_of_mem (Gauge.u_mem_of_dist_le (c.mem h).2.1)]
            exact mul_le_of_le_one_right pos.le (c.le_one i x)
        · rw [Weil.deg, integral_indicator_const _ measurableSet_Icc, volume_real_Icc_of_le (by linarith), smul_eq_mul]
          linarith
      room_le := by grw [sum, ← large]; linarith }
  refine ⟨z', rfl, rfl, show 1 ≤ 9 * R by linarith, ⟨pos.le, mul_nonneg pos.le c.nonneg,
    fun i x => mul_le_of_le_one_right pos.le (c.le_one i x), fun i => (c.lipschitz i).smul pos.le⟩,
    fun i => (((htLE i).smul k).translate _).mono (mul_le_of_le_one_left (htLE i).nonneg (by nlinarith)),
    fun i x h => mul_eq_zero_of_right _ (by_contra fun ne => ne ((c.total_eq ne).symm.trans h)), ?_, fun X => ?_⟩
  · change ∑ i : c.Cell, (∫ x, ((3 * R) • c.divisor i) x) * ((k • y i).translate (-(2 / 3))).mean = _
    simp only [mean_translate, mean_smul, mean, ← Finset.sum_mul, sum]
    ring
  have apart : Depth.Apart Finset.univ fun i : c.Cell => T.markDepth ((3 * R) • c.divisor i) X := z'.apart T X
  rw [Marking.eta, show (z'.lat T X).hn = _ from
    (harderNarasimhan_dataLat_eq_barycentre apart fun i _ => z'.isBounded_value i).trans (barycentre_translate apart (k • y ·) fun _ => -(2 / 3)),
    barycentre_smul apart.nonneg, smul_translate]
  simp only [T.markDepth_smul X (c.isDivisor _).isWeight, smul_smul, kR, one_smul, size_smul, ← Finset.sum_mul,
    ← Finset.mul_sum, sum_size, coe_toNNReal_inv_frequency]
  congr 1; field_simp

end Fitted

theorem exists_fitted {ϱ w : ℝ} (h : IsStepMarking g u₀ M z) (doubling : g.Doubling M) (pos : 0 < ϱ) (le : 2 * ϱ ≤ w)
    (le_one : w ≤ 1) (a : ℝ) : ∃ (c : Fitted g z (u₀ - M) u₀ (34 * M ^ 2 / (ϱ * ϱ))) (B : Pt K → ℝ),
      (∀ x, |x.u - a| ≤ 2 * w → c.total x = 0) ∧ IsWeight B ∧ 0 ≤ B ∧ ∫ x, B x ≤ 4 * (M * ϱ) ∧
      c.gap ≤ B + (strip (min a u₀ - 3 * w) (min a u₀ + 3 * w)).indicator 1 := by
  classical
  have hM := doubling.one_le
  obtain ⟨c⟩ := doubling.nonempty_cells (a := u₀ - M) (b := u₀) (by linarith) ⟨pos, by linarith⟩ pos
  let f : Fitted g z (u₀ - M) u₀ (34 * M ^ 2 / (ϱ * ϱ)) :=
    { Cell := {i // ∀ x, c.divisor i x ≠ 0 → z x = z (c.centre i) ∧ 2 * w < |x.u - a|}
      divisor i := c.divisor i, centre i := c.centre i, le := by linarith, nonneg := by positivity
      isDivisor i := c.isDivisor i, le_one i := c.le_one i, lipschitz i := c.lipschitz i
      disjoint h := c.disjoint (Subtype.coe_ne_coe.2 h)
      mem {i x} h := ⟨c.mem h, by linarith [c.near h], (i.2 x h).1⟩ }
  obtain ⟨B, sub, meas, vol⟩ := exists_measurable_superset volume
    ({x ∈ strip (u₀ - M) u₀ | ∀ i, c.divisor i x ≠ 1} ∪ {w | ∃ w', g.dist w w' ≤ 2 * ϱ ∧ z w' ≠ z w})
  have nonneg (B : Set (Pt K)) x : (0 : ℝ) ≤ B.indicator 1 x := indicator_nonneg (fun _ _ => zero_le_one) x
  have m := meas.inter (measurableSet_strip (a := u₀ - M) (b := u₀))
  refine ⟨f, _, fun x hx => ?_, isWeight_indicator m inter_subset_right, nonneg _, ?_, fun x => ?_⟩
  · rw [Fitted.total, Finset.sum_apply]
    exact Finset.sum_eq_zero fun i _ => by_contra fun ne => (i.2 x ne).2.not_ge hx
  · rw [integral_indicator_one m]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    grw [inter_subset_left, vol, measure_union_le, c.volume_le, h.thin _ ⟨by positivity, by linarith⟩, sub_sub_cancel,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  have t0 : 0 ≤ f.total x := f.isDivisor_total.nonneg x
  have n₁ := nonneg (B ∩ strip (u₀ - M) u₀) x
  have n₂ := nonneg (strip (min a u₀ - 3 * w) (min a u₀ + 3 * w)) x
  simp only [Fitted.gap, Pi.sub_apply, Pi.add_apply]
  by_cases hx : x ∈ strip (u₀ - M) u₀
  swap
  · rw [indicator_of_notMem hx]; linarith
  rw [indicator_of_mem hx, Pi.one_apply]
  by_cases hB : x ∈ B
  · rw [indicator_of_mem (mem_inter hB hx), Pi.one_apply]; linarith
  by_cases ha : x ∈ strip (min a u₀ - 3 * w) (min a u₀ + 3 * w)
  · rw [indicator_of_mem ha, Pi.one_apply]; linarith
  obtain ⟨i, one⟩ : ∃ i, c.divisor i x = 1 := by by_contra! k; exact hB (sub (.inl ⟨hx, k⟩))
  have same {y} (near : g.dist x y ≤ 2 * ϱ) : z y = z x := by_contra fun k => hB (sub (.inr ⟨y, near, k⟩))
  have ne := ne_zero_of_eq_one one
  have near := g.dist_comm .. ▸ c.near ne
  have : f.total x = 1 := (f.total_eq (i := ⟨i, fun y hy => by
    have k : g.dist x y ≤ 2 * ϱ := by linarith [g.dist_triangle x (c.centre i) y, c.near hy]
    refine ⟨(same k).trans (same (by linarith)).symm, ?_⟩
    have := Gauge.u_mem_of_dist_le k
    simp only [strip, mem_ofPred_eq, mem_Icc] at this hx ha
    clear * - this hx ha le pos
    grind⟩) ne).trans one
  linarith

end Step

end FontaineMazurTheory.Local
