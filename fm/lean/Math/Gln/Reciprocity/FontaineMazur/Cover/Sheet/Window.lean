import Gln.Reciprocity.FontaineMazur.Cover.Sheet.Defs
import Gln.Reciprocity.FontaineMazur.Cover.Divisor.Basic
import Gln.Reciprocity.FontaineMazur.BaseCurve.Basic
import Gln.Reciprocity.FontaineMazur.WeilPairing.StepFunctions

noncomputable section

open MeasureTheory Real Set Filter Topology MetricLattice

namespace FontaineMazurTheory.Cover.Sheet.Window

variable (w : Window) {q m m' : ℕ} {s s' v : ℝ}

@[simp] theorem point_zero (q : ℕ) : w.point q 0 = w.start := by simp [point]

theorem point_succ (q m : ℕ) : w.point q (m + 1) = w.point q m + w.width / q := by
  simp only [point]; push_cast; ring

theorem point_self (hq : 0 < q) : w.point q q = w.start + w.width := by
  simp only [point]; field_simp

theorem mesh_nonneg (q : ℕ) : 0 ≤ w.width / q := div_nonneg w.width_pos.le q.cast_nonneg

theorem point_mono (q : ℕ) : Monotone (w.point q) :=
  monotone_nat_of_le_succ fun m => by rw [point_succ]; linarith [w.mesh_nonneg q]

theorem start_le_point (q m : ℕ) : w.start ≤ w.point q m := by simpa using w.point_mono q m.zero_le

theorem point_le (le : m ≤ q) : w.point q m ≤ w.start + w.width := by
  rcases q.eq_zero_or_pos with rfl | hq
  · simpa [point] using w.width_pos.le
  · exact (w.point_mono q le).trans (w.point_self hq).le

@[simp] theorem point_move (u : ℝ) (q m : ℕ) : (w.move u).point q m = w.point q m + u := by
  simp only [point, move]; ring

theorem cap_apply (v : ℝ) : w.cap v = if w.start < v ∧ v ≤ w.start + w.width then w.order else 0 := by
  simp [cap, Weil.block_apply]

theorem cap_nonneg : 0 ≤ w.cap := smul_nonneg w.order_pos.le (Weil.block_nonneg _ _)

theorem cap_le (v : ℝ) : w.cap v ≤ w.order := by
  rw [cap_apply]; split_ifs; exacts [le_rfl, w.order_pos.le]

theorem isStep_cap : Weil.IsStep w.cap := (Weil.IsStep.block _ _).smul _

theorem regular_cap : Weil.Regular w.cap := w.isStep_cap.regular

theorem isDivisor_cap : BaseCurve.IsDivisor w.cap := .of_regular w.regular_cap w.cap_nonneg

@[simp] theorem deg_cap : Weil.deg w.cap = w.order * w.width := by
  rw [cap, Weil.deg_smul, Weil.deg_block (by linarith [w.width_pos])]; ring

theorem deg_cap_pos : 0 < Weil.deg w.cap := w.deg_cap ▸ mul_pos w.order_pos w.width_pos

theorem cap_move (u : ℝ) : (w.move u).cap = translate u w.cap := by
  simp only [cap, move, translate_smul_right, Weil.translate_block, add_right_comm]

theorem block_apply (q m : ℕ) (v : ℝ) :
    w.block q m v = if w.point q m < v ∧ v ≤ w.point q (m + 1) then 1 else 0 := Weil.block_apply ..

theorem block_ne_zero : w.block q m v ≠ 0 ↔ w.point q m < v ∧ v ≤ w.point q (m + 1) := by simp [block_apply]

theorem block_eq_one (h : w.block q m v ≠ 0) : w.block q m v = 1 := by
  rw [block_apply, if_pos (w.block_ne_zero.1 h)]

theorem block_nonneg (q m : ℕ) : 0 ≤ w.block q m := Weil.block_nonneg _ _

theorem block_le_one (q m : ℕ) (v : ℝ) : w.block q m v ≤ 1 := by rw [block_apply]; split_ifs <;> simp

theorem isStep_block (q m : ℕ) : Weil.IsStep (w.block q m) := .block _ _

theorem regular_block (q m : ℕ) : Weil.Regular (w.block q m) := .block _ _

@[fun_prop] theorem measurable_block (q m : ℕ) : Measurable (w.block q m) := measurable_const.indicator measurableSet_Ioc

@[fun_prop] theorem measurable_cap : Measurable w.cap := (measurable_const.indicator measurableSet_Ioc).const_smul w.order

theorem isDivisor_block (q m : ℕ) : BaseCurve.IsDivisor (w.block q m) :=
  .of_regular (w.regular_block q m) (w.block_nonneg q m)

@[simp] theorem deg_block (q m : ℕ) : Weil.deg (w.block q m) = w.width / q := by
  rw [block, Weil.deg_block (w.point_mono q m.le_succ), point_succ]; ring

theorem block_move (u : ℝ) (q m : ℕ) : (w.move u).block q m = translate u (w.block q m) := by
  simp only [block, point_move, Weil.translate_block]

theorem abs_sub_point_le (h : w.block q m v ≠ 0) : |v - w.point q m| ≤ w.width / q := by
  obtain ⟨a, b⟩ := w.block_ne_zero.1 h
  rw [point_succ] at b
  rw [abs_of_nonneg] <;> linarith

theorem eq_of_block_ne_zero (h : w.block q m v ≠ 0) (h' : w.block q m' v ≠ 0) : m = m' := by
  rw [block_ne_zero] at h h'
  have := (w.point_mono q).reflect_lt (h.1.trans_le h'.2)
  have := (w.point_mono q).reflect_lt (h'.1.trans_le h.2)
  omega

theorem cap_of_block_ne_zero (lt : m < q) (h : w.block q m v ≠ 0) : w.cap v = w.order := by
  rw [block_ne_zero] at h
  rw [cap_apply, if_pos ⟨(w.start_le_point q m).trans_lt h.1, h.2.trans (w.point_le lt)⟩]

theorem sum_block (hq : 0 < q) : ∑ m ∈ Finset.range q, w.block q m = Weil.block w.start (w.start + w.width) := by
  simpa only [block, point_zero, w.point_self hq] using Weil.sum_block (w.point_mono q) q

theorem cap_eq_sum (hq : 0 < q) : w.cap = ∑ m ∈ Finset.range q, w.order • w.block q m := by
  rw [← Finset.smul_sum, w.sum_block hq, cap]

theorem exists_block (hq : 0 < q) (h : w.cap v ≠ 0) : ∃ m < q, w.block q m v ≠ 0 := by
  rw [w.cap_eq_sum hq, Finset.sum_apply] at h
  obtain ⟨m, mem, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨m, Finset.mem_range.1 mem, right_ne_zero_of_mul ne⟩

theorem sum_mul_block (f : ℕ → ℝ) (I : Finset ℕ) (h : w.block q m v ≠ 0) :
    ∑ i ∈ I, f i * w.block q i v = if m ∈ I then f m else 0 := by
  rw [← Finset.sum_ite_eq I m f]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with e
  · rw [← e, w.block_eq_one h, mul_one]
  · rw [not_not.1 fun h' => e (w.eq_of_block_ne_zero h h'), mul_zero]

theorem smul_block_le_cap (lt : m < q) (le : s ≤ w.order) : s • w.block q m ≤ w.cap := fun v => by
  by_cases h : w.block q m v = 0
  · simpa [h] using w.cap_nonneg v
  · simpa [w.block_eq_one h, w.cap_of_block_ne_zero lt h]

theorem notch_of_block_eq_zero (h : w.block q m v = 0) : w.notch q m s v = w.cap v := by simp [notch, h]

theorem notch_of_block_ne_zero (lt : m < q) (h : w.block q m v ≠ 0) : w.notch q m s v = s := by
  simp [notch, w.block_eq_one h, w.cap_of_block_ne_zero lt h]

@[simp] theorem notch_order (q m : ℕ) : w.notch q m w.order = w.cap := by simp [notch]

theorem notch_mono (q m : ℕ) (le : s ≤ s') : w.notch q m s ≤ w.notch q m s' :=
  sub_le_sub_left (smul_le_smul_of_nonneg_right (by linarith) (w.block_nonneg q m)) _

theorem notch_le_cap (q m : ℕ) (le : s ≤ w.order) : w.notch q m s ≤ w.cap := by simpa using w.notch_mono q m le

theorem notch_nonneg (lt : m < q) (h : 0 ≤ s) : 0 ≤ w.notch q m s := sub_nonneg.2 (w.smul_block_le_cap lt (by linarith))

theorem regular_notch (q m : ℕ) (s : ℝ) : Weil.Regular (w.notch q m s) :=
  w.regular_cap.sub ((w.regular_block q m).smul _)

theorem isDivisor_notch (lt : m < q) (h : 0 ≤ s) : BaseCurve.IsDivisor (w.notch q m s) :=
  .of_regular (w.regular_notch q m s) (w.notch_nonneg lt h)

theorem deg_notch (q m : ℕ) (s : ℝ) : Weil.deg (w.notch q m s) = w.order * w.width - (w.order - s) * (w.width / q) := by
  rw [notch, Weil.deg_sub w.regular_cap ((w.regular_block q m).smul _), Weil.deg_smul, deg_cap, deg_block]

theorem notch_move (u : ℝ) (q m : ℕ) (s : ℝ) : (w.move u).notch q m s = translate u (w.notch q m s) := by
  simp only [notch, cap_move, block_move]; rfl

variable {K : Type} [Group K] [SheetGroup K] {w} {D D' : Pt K → ℝ}

theorem Holds.mem_Icc (h : w.Holds D) (x : Pt K) : D x ∈ Icc 0 w.order := ⟨h.nonneg x, h.le x⟩

theorem Holds.le_cap (h : w.Holds D) : D ≤ base w.cap := fun x => by
  by_cases zero : D x = 0
  · exact zero.trans_le (w.cap_nonneg _)
  · rw [base_apply, cap_apply, if_pos ⟨(h.mem x zero).1, (h.mem x zero).2.le⟩]; exact h.le x

theorem Holds.of_le (h : w.Holds D) (h' : IsBump D') (le : D' ≤ D) : w.Holds D' :=
  ⟨h', fun x => (le x).trans (h.le x), fun x ne => h.mem x (((h'.nonneg x).lt_of_ne' ne).trans_le (le x)).ne'⟩

theorem Holds.move (h : w.Holds D) (u : ℝ) : (w.move u).Holds (left (.central u) D) :=
  ⟨h.toIsBump.left _, fun _ => h.le _, fun x ne => by
    obtain ⟨a, b⟩ := h.mem _ ne
    simp only [Pt.mul_u, Pt.inv_u, Pt.central_u] at a b
    constructor <;> simp only [move_start, move_width] <;> linarith⟩

theorem Holds.right (h : w.Holds D) (γ : K) : w.Holds (right ⟨0, γ⟩ D) :=
  ⟨h.toIsBump.right _, fun x => by simpa using h.le _, fun x ne => by simpa using h.mem _ (right_ne_zero_of_mul ne)⟩

theorem exists_holds (h : IsBump D) {l : ℝ} (pos : 0 < l) : ∃ (w : Window) (k : ℕ), 0 < k ∧ w.width = k * l ∧ w.Holds D := by
  obtain ⟨R, hR, near⟩ := h.exists_livesNear
  obtain ⟨C, hC, le⟩ := h.exists_le
  obtain ⟨k, hk⟩ := exists_nat_gt (3 * R / l)
  have kpos : (0 : ℝ) < k := lt_trans (by positivity) hk
  rw [div_lt_iff₀ pos] at hk
  refine ⟨⟨-2 * R, k * l, C, by positivity, hC⟩, k, mod_cast kpos, rfl, h, le, fun x ne => ?_⟩
  obtain ⟨a, b⟩ := abs_le.1 (near x ne)
  constructor <;> dsimp only <;> linarith

end FontaineMazurTheory.Cover.Sheet.Window
