import Gln.GaussianModel.TensorProducts.Windows.Period.StandardFlag

noncomputable section
namespace GaussianTensorProducts.Window.Flagged
open Grand Grand.𝔸 Period Set MeasureTheory Real
open Matrix hiding vec diag trace

variable {n j k : ℕ} {c : Chain n} {v : Fin n → Euc (Fin n)} {a b r s D top l : ℝ} {i : Fin n} {u : Fin n → ℝ} (f : Flagged c v j s D)

def mat : GL (Fin n) ℝ := .mkOfDetNeZero (Matrix.of fun i l => v i l)ᵀ (by have := f.det; rw [det_transpose]; grind)

abbrev moved : Chain n := (joinGL f.mat 1)⁻¹ • c

theorem mat_mulVec : WithLp.toLp 2 (f.mat.1 *ᵥ u) = ∑ i, u i • v i := by ext; simp [mat, mulVec, dotProduct, mul_comm]

theorem mem_moved : u ∈ ball f.moved a ↔ ∑ i, u i • v i ∈ trace c a := by rw [mem_ball_real, mem_ball_iff, mat_mulVec]

theorem single_mem : Pi.single i 1 ∈ ball f.moved a ↔ v i ∈ trace c a := by simp [mem_moved, Pi.single_apply]

theorem entire_iff : Entire f.moved k i a ↔ Integral c v k i a := forall_congr' fun _ => by rw [mem_moved]; exact imp.swap

theorem green_moved : (f.moved.fwd.green a b).real (cube n k 1) = (c.fwd.green a b).real (cell v k) := by
  rw [Measure.real, Measure.real, ← green_inv (c := c) (joinGL f.mat 1)]
  congr 2; ext x
  have (u : Fin n → ℝ) : ∑ i, u i • v i = real ((joinGL f.mat 1).1 *ᵥ x) ↔ u = re x := by
    rw [← f.mat_mulVec, ← (mulVec_injective_of_isUnit f.mat.isUnit).eq_iff, ← re_join _ 1]; exact (WithLp.toLp_injective 2).eq_iff
  simp only [mem_preimage, cell, cube, mem_ofPred, this, joinGL_mulVec_mem_ints_iff, ← and_assoc, exists_eq_right]
  exact and_right_comm

theorem real_le : (c.fwd.green a b).real (cell v k) ≤ max (timeOfRadius f.moved b - timeOfRadius f.moved a) 0 := by
  obtain l | l := le_total b a
  · simp [c.fwd.eq_zero l]
  rw [← f.green_moved, timeOfRadius_sub l]
  exact le_max_of_le_left (measureReal_mono (fun _ h => ⟨h.1, low_top, h.2.2⟩) cube_ne_top)

theorem std (pos : 0 < D) : ∃ r, Period.Std f.moved j r s (10 * D) := by
  classical
  obtain ⟨r, lt, born⟩ := f.born
  replace born : Born f.moved j r := fun i l => f.single_mem.2 (born i l)
  have stretch {k} (le : j ≤ k) (o : k < n) : ∃ y, s < y ∧ Born f.moved (k + 1) y ∧ ∀ b, timeOfRadius f.moved b - timeOfRadius f.moved y < 10 * D → HasIntegralTailCovectors f.moved k b := by
    obtain ⟨y, d, sy, -, B, A, long⟩ := f.stretch ⟨k, o⟩ le
    have := (le_max_iff.1 (long.trans f.real_le)).resolve_right (by linarith)
    exact ⟨y, sy, fun i l => f.single_mem.2 (B i (Nat.le_of_lt_succ l)), fun b near i l => (f.entire_iff.2 (A i l)).mono (lt_of_clock_lt_clock (c := f.moved) (by linarith)).le⟩
  refine ⟨r, fun a => sharp_smul (f.sharp a) _, fun l => FormsAsCovers.Tube.atomic_smul.2 (f.atomic l), lt, by linarith, born, fun i l => f.entire_iff.2 (f.before i l), ?_,
    fun {b} near => (le_or_gt n j).elim (hasIntegralTailCovectors_of_le ·) fun o => ?_, fun {a b} le near => ?_⟩
  · obtain o | o := le_or_gt n j
    · exact ⟨r, born.mono le_rfl o⟩
    exact (stretch (k := n - 1) (by omega) (by omega)).imp fun _ h => h.2.1.mono le_rfl (by omega)
  · obtain ⟨y, sy, -, A⟩ := stretch le_rfl o
    exact A b (by linarith [timeOfRadius_mono f.moved sy.le])
  by_contra! no
  suffices ∀ k, Born f.moved (j + k) a from no _ (by simp) (this n) (hasIntegralTailCovectors_of_le (by simp))
  intro k
  induction k with
  | zero => exact born.mono le
  | succ k ih =>
    have no := no _ (by simp) ih
    obtain ⟨y, -, B, A⟩ := stretch (k := j + k) (by simp) (not_le.1 fun o => no (hasIntegralTailCovectors_of_le o))
    exact B.mono (not_lt.1 fun o => no (A b (by linarith [timeOfRadius_mono f.moved o.le])))

theorem long_iff (S : Period.Std f.moved j r s (10 * D)) (pos : 0 ≤ l) (deep : l < D) (h : i < j) : Long f.moved j i l ↔ Longer c v j i l := by
  refine ⟨fun long => ?_, fun ⟨a, b, A, B, lt⟩ => ⟨a, b, f.single_mem.2 A, f.entire_iff.2 B, (lt_max_iff.1 (lt.trans_le f.real_le)).resolve_right pos.not_gt⟩⟩
  obtain ⟨d, e⟩ := mem_range_of_exists_le_of_exists_ge (c := timeOfRadius f.moved r + D) (continuous_timeOfRadius (c := f.moved)) ⟨r, by linarith⟩
    (S.full.choose_spec.tendsto_clock_atTop.eventually_ge_atTop _).exists
  obtain ⟨a, b, x, y, A, B, lt⟩ := long.exists_le (d := d) (S.born i h) pos (by linarith)
  rw [((S.first (b := d) (by linarith [timeOfRadius_mono f.moved S.lt.le])).mono y).timeOfRadius_sub_of_sharp (S.sharp _) x, f.green_moved] at lt
  exact ⟨a, b, f.single_mem.1 A, f.entire_iff.1 B, lt⟩

theorem abs_position : |position (joinGL f.mat 1)| ≤ 1 / 8 := by
  obtain ⟨lo, hi⟩ := abs_le.1 (show |f.mat.1.det - 1| ≤ 1 / 16 by simpa [mat] using f.det)
  have pos : 0 < f.mat.1.det := by linarith
  rw [position, absDet_joinGL _ (one_mem _), abs_neg, log_abs, abs_le]
  have := inv_anti₀ (b := (8 / 9 : ℝ)) (a := f.mat.1.det) (by norm_num) (by linarith)
  constructor <;> linarith [log_le_sub_one_of_pos pos, one_sub_inv_le_log_of_pos pos]

theorem z_eq_zero_and_anomaly_eq_of_zp_pos {q} (h : 0 < c.zp q) : c.z = 0 ∧ c.anomaly q = c.zp q :=
  ⟨(mul_eq_zero.1 (c.z_mul_fibreWeight q)).resolve_right h.ne', by unfold Chain.zp at *; grind⟩

include f

theorem simple (o : Over c top) (pos : 0 < D) (r : ℝ) : c.Atomic r := by
  obtain ⟨q, -, -, pr, a, b, -⟩ := o.out
  have := Fact.mk pr
  obtain ⟨_, S⟩ := f.std pos
  refine FormsAsCovers.Tube.atomic_smul.1 (atomic_of_lt_next (S.lt_next (p := q) (by simpa using (z_eq_zero_and_anomaly_eq_of_zp_pos a).1) (lt_min (by simpa [(z_eq_zero_and_anomaly_eq_of_zp_pos a).2]) ?_)) r)
  rw [FormsAsCovers.Tube.mirror_anomaly _ (NeZero.ne _), (z_eq_zero_and_anomaly_eq_of_zp_pos b).2]; exact mul_pos (absDet_pos _) b

theorem le_window (o : Over c top) {i : Fin n} (h : i < j) (short : ¬Longer c v j i l)
    (long : ∀ k : Fin n, k < j → k ≠ i → Longer c v j k l) (deep : l < D) : top ≤ l := by
  obtain ⟨q, τ, σ, pr, a, b, prog, obeys, near, le⟩ := o.out
  have := Fact.mk pr
  have l0 : 0 ≤ l := not_lt.1 fun lt => let ⟨r, o, born⟩ := f.born; short ⟨r, r, born i h, f.before i o, lt.trans_le measureReal_nonneg⟩
  obtain ⟨r, S⟩ := f.std (l0.trans_lt deep)
  rw [← f.long_iff S l0 deep h] at short
  replace long (k x y) := (f.long_iff S l0 deep x).2 (long k x y)
  have z : f.moved.z = 0 := by simpa using (z_eq_zero_and_anomaly_eq_of_zp_pos a).1
  have small := f.abs_position
  set t := position (joinGL f.mat 1) with T
  have first : f.moved.anomaly q = c.zp q := by simpa using (z_eq_zero_and_anomaly_eq_of_zp_pos a).2
  have second : f.moved.mirror.anomaly q = exp (-t) * c.mirror.zp q := by
    rw [FormsAsCovers.Tube.mirror_anomaly _ (NeZero.ne _), (z_eq_zero_and_anomaly_eq_of_zp_pos b).2, T, position, neg_neg, exp_log (absDet_pos _)]
  replace obeys : Obeys f.moved fun σ => τ (t + σ) := obeys_inv obeys _
  obtain ⟨m, ne⟩ := S.exists_position z (S.lt_next (p := q) z (by rw [first, second]; positivity)) obeys
  refine le.trans (not_lt.1 fun lt => ?_)
  obtain rfl : t = σ := by
    obtain ⟨s, supp⟩ := prog.support
    obtain ⟨x, e⟩ := (supp _).1 ne
    obtain ⟨y, e'⟩ := (supp _).1 (l0.trans_lt lt).ne'
    have big := log_two_gt_d9.trans_le (log_le_log two_pos (mod_cast pr.two_le : (2 : ℝ) ≤ q))
    have e : σ - t = (y - x + m : ℤ) * log q := by push_cast; linarith
    rw [abs_le] at near small
    rw [Int.abs_lt_one_iff.1 (show |y - x + m| < 1 by rw [← Int.cast_lt (R := ℝ), Int.cast_abs, Int.cast_one, abs_lt]; constructor <;> nlinarith)] at e
    exact (sub_eq_zero.1 (by simpa using e)).symm
  obtain ⟨H, x, per⟩ := S.holds (p := q) h short long
  have least := (S.le_per z (fun k o => or_iff_not_imp_right.2 fun no => long k o fun e => no ⟨e, H⟩) (by linarith) per).trans per
  rw [first, second] at least
  have same := prog.eq (least.trans_lt lt)
  rw [same, min_self] at least
  exact lt.not_ge (by simpa using S.le_deep (p := q) z obeys (first ▸ a) (by rw [first, second, same]) (first ▸ least) (by linarith) h short long)

end GaussianTensorProducts.Window.Flagged
