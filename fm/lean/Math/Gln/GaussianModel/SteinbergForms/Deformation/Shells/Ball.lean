import Gln.GaussianModel.SteinbergForms.Deformation.Shells.SuccessiveMinima
import Gln.GaussianModel.SteinbergForms.Deformation.Shells.DualShells

noncomputable section

namespace SteinbergForms.Deform.Shell

open SteinbergRankThree.Half Filter IsUltrametricDist Matrix SteinbergForms.Lam
open scoped NNReal Matrix.Norms.Elementwise

variable [Datum] {z z' : Hs m} {D : ℝ≥0} {g g' h : GL (Fin n) ℚ_[ℓ]} {b b' : ℤ → ℝ} {t u : ℝ} {R : ℕ} {i : Fin 2} {Y Y' : Mat Cl}

theorem zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by omega

def hodge (i : Fin 2) (z : Hs m) : Mat Cl := if i = 0 then 1 - vecMulVec (Pi.single (.last m) 1) z.vec else vecMulVec z.vec (Pi.single (.last m) 1)

def rad (i : Fin 2) (b : ℤ → ℝ) (k j : ℤ) : ℝ := if i = 0 then 1 + (ℓ - 1 : ℝ)⁻¹ - (mean b k - b j) else mean b k - b j

def Box (i : Fin 2) (g : GL (Fin n) ℚ_[ℓ]) (b : ℤ → ℝ) (t : ℝ) (Y : Mat Cl) : Prop := ∀ k j : Fin n, ‖(Y * twist i g⁻¹) k j‖₊ ≤ lev (rad i b k j - t)

def InBall (i : Fin 2) (z : Hs m) (D : ℝ≥0) (Y : Mat Cl) : Prop := ∃ g b, Adapted z D g b ∧ Box i g b 0 Y

def Expands (i : Fin 2) (B : ℝ≥0) (Y : Mat Cl) : Prop :=
  ∀ a : Fin n → ℚ_[ℓ], ‖a‖₊ ≤ B → ∃ w, Expansion n (dim i) (stair i · + 4) (seq i (Y *ᵥ (algebraMap _ Cl ∘ a))) w

def room : ℝ := 1 / ℓ ^ n / 2

theorem room_pos : 0 < room := by have := pos; unfold room; positivity

theorem room_lt : room < 1 := by unfold room; linarith [div_le_self zero_le_one (one_le_pow₀ (n := n) one_lt.le)]

theorem Box.mono (B : Box i g b t Y) (l : t ≤ u) : Box i g b u Y := fun k j => (B k j).trans (lev_le.2 (by linarith))

theorem InBall.of_smul (B : InBall i (h • z) D Y) : InBall i z (D * ‖h.1.det‖₊) (Y * twist i h) := by
  obtain ⟨g, b, A, B⟩ := B
  obtain ⟨f, A⟩ := A.of_smul
  exact ⟨_, _, A, fun k j => by simpa only [mul_assoc, ← map_mul, _root_.mul_inv_rev, mul_inv_cancel_left, rad, mean_add, add_sub_add_right_eq_sub] using B k j⟩

theorem inBall_smul : InBall i (h • z) 1 Y ↔ InBall i z ‖h.1.det‖₊ (Y * twist i h) := by
  refine ⟨fun B => one_mul ‖h.1.det‖₊ ▸ B.of_smul, fun B => ?_⟩
  rw [← inv_smul_smul h z] at B
  simpa only [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one, ← nnnorm_mul, ← det_mul, Units.mul_inv, det_one, nnnorm_one] using B.of_smul

theorem inBall_zero : InBall i z 1 0 := by obtain ⟨g, b, A⟩ := exists_adapted z 1; exact ⟨g, b, by simpa using A, by simp [Box]⟩

namespace Adapted

variable (A : Adapted z D g b)
include A

theorem mean_add_mul (k t : ℤ) : mean b (k + n * t) = t + mean b k := by
  have := Function.Periodic.int_mul (f := fun k => mean b k - b k) (c := (n : ℤ)) (fun k => by simp only [A.mean_period, A.period]; ring) t k
  simp only [Int.cast_id, mul_comm t, A.add_mul] at this; linarith

theorem rad_mem (i) (k j : Fin n) : -3 ≤ rad i b k j ∧ rad i b k j ≤ 3 := by
  unfold rad; split_ifs <;> constructor <;> linarith [A.mem j, A.mem k, A.mean_le_two k, A.le_mean k, inv_pred_le, inv_pos.2 (sub_pos.2 one_lt)]

theorem box (A' : Adapted z' D g' b') (s : spread z z' ≤ lev (-u)) (B : Box i g b t Y) : Box i g' b' (t + 2 * u) Y := fun k j => by
  have s' := spread_comm z z' ▸ s
  rw [← inv_mul_cancel_left g g'⁻¹, map_mul, ← mul_assoc, Matrix.mul_apply]
  refine nnnorm_sum_le_of_forall_le fun l _ => ?_
  grw [nnnorm_mul, B k l]
  obtain rfl | rfl := zero_or_one i
  · grw [twist_zero, nnnorm_algebraMap', _root_.mul_inv_rev, inv_inv, A.entry_le A' s', ← lev_add, lev_le]
    simp only [rad, ite_true]; linarith [A'.mean_mono A.toRising (A.le_add A' s') k, A.mean_mono A'.toRising (A'.le_add A s) k]
  · grw [twist_one, nnnorm_algebraMap', A'.entry_le A s, ← lev_add, lev_le]
    simp only [rad, one_ne_zero, ite_false]; linarith [A'.mean_mono A.toRising (A.le_add A' s') k]

theorem inBall_iff : InBall i z D Y ↔ Box i g b 0 Y := ⟨fun ⟨_, _, A', B⟩ => by simpa using A'.box (u := 0) A (by simp) B, fun B => ⟨_, _, A, B⟩⟩

variable (r : z ∈ region (Hs m) R) (d : D ≤ ℓ ^ R ∧ D⁻¹ ≤ ℓ ^ R)
include r d

theorem le_of_box (B : Box i g b 1 Y) : ‖Y‖₊ ≤ lev (-(3 * R + 5)) := by
  have := nnnorm_mul_le (r := lev (-4)) (nnnorm_le_iff.2 fun k j => (B k j).trans (lev_le.2 (by linarith [A.rad_mem i k j]))) ((A.bounds r d).2 i).1
  rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one, ← lev_add] at this; exact this.trans (lev_le.2 (by linarith))

theorem entry_small (e : ‖Y‖₊ ≤ lev (3 * R + 5)) (i k j) : ‖(Y * twist i g⁻¹) k j‖₊ ≤ lev 4 :=
  (nnnorm_le_iff.1 (nnnorm_mul_le e ((A.bounds r d).2 i).2) k j).trans (by rw [← lev_add, lev_le]; linarith)

theorem box_congr (e : ‖Y - Y'‖₊ ≤ lev (3 * R + 5)) : Box i g b 0 Y ↔ Box i g b 0 Y' := forall₂_congr fun k j => le_congr <| by
  rw [← Matrix.sub_apply, ← sub_mul]; exact (A.entry_small r d e ..).trans (lev_le.2 (by linarith [A.rad_mem i k j]))

theorem jump (E : Expands i (lev (-(3 * R + 1))) Y) (e : ‖Y * hodge i z‖₊ ≤ lev (3 * R + 5)) (l : t < room) (B : Box i g b t Y) : Box i g b 0 Y := by
  replace E (j) : ∃ w, Expansion n (dim i) (stair i · + 4) (seq i ((Y * twist i g⁻¹) · j)) w :=
    E (flipMat i g⁻¹.1 · j) (pi_nnnorm_le_iff.2 fun k => (nnnorm_algebraMap' Cl _).ge.trans (nnnorm_le_iff.1 ((A.bounds r d).2 i).2 k j))
  have Z (j : Fin n) : seq (some 1) (fun j => z.form (g.1 j)) j = z.form (g.1 j) := by rw [seq, stair, coe_div]; simp
  have G (k) : mean b k + t < mean b (k + 1) := lt_of_lt_of_le (by gcongr; exact l) (A.mean_gap k)
  obtain rfl | rfl := zero_or_one i
  · have N (k j) : ‖z.form (g.1 j) * Y k (.last m) - (Y * twist 0 g⁻¹) k j‖₊ ≤ lev 4 := by
      rw [← nnnorm_neg, neg_sub]; convert A.entry_small r d e 0 k j using 2
      simp only [hodge, ite_true, mul_sub, mul_one, sub_mul, mul_vecMulVec, vecMulVec_mul, Matrix.sub_apply, vecMulVec_apply, mulVec_single_one]
      simp [vecMul, dotProduct, twist_zero, Hs.form_apply, Algebra.smul_def, mul_comm]
    intro k j
    refine (le_congr ((N k j).trans (lev_le.2 (by linarith [A.rad_mem 0 k j])))).1 ?_
    have := A.sorted.dual_jump (NeZero.pos m) (μ := seq (some 0) (Y · (.last m))) (fun k => by simpa [dim] using seq_add_mul (some 0) _ k 1) (fun j => ?_) (fun k => ?_) k
    · rw [nnnorm_seq, idx_coe, stair, coe_div, lev_mul_le] at this
      rw [nnnorm_mul, A.row, lev_mul_le]; exact this.trans (lev_le.2 (by simp [rad]; linarith))
    · have T (k : ℤ) : k + 3 - b k + b j ≤ stair (some 0) k + 4 := by
        obtain ⟨k, s, rfl⟩ := exists_index A.n_pos k
        rw [A.add_mul, stair_zero, Int.cast_sub]; linarith [A.mem j, A.mem k]
      refine (E j).imp fun w E => E.congr T fun k => le_trans ?_ (lev_le.2 (T k))
      rw [Z, seq, seq, mul_left_comm, ← mul_sub, nnnorm_mul, nnnorm_ell_zpow, lev_add]; gcongr; exact N ..
    · obtain ⟨j, s, e⟩ := exists_index A.n_pos k
      have x := (le_congr ((N j j).trans (lev_le.2 (by linarith [A.rad_mem 0 j j, le_max_right t 0])))).2 (B.mono (le_max_left t 0) j j)
      rw [nnnorm_mul, A.row, lev_mul_le] at x
      have y : mean b k + max t 0 < mean b (k + 1) := lt_of_lt_of_le (by gcongr; exact max_lt l room_pos) (A.mean_gap k)
      subst e
      rw [nnnorm_seq, idx_add_mul, idx_coe, stair_zero, lev_mul_lt, Int.cast_sub]; rw [A.mean_add_mul] at y
      exact x.trans_lt (lev_lt.2 (by simp only [rad, ite_true]; linarith))
  · intro k j
    suffices ‖seq (some 1) ((Y * twist 1 g⁻¹) · j) k‖₊ ≤ lev (mean b k - b j) by
      rw [seq, stair, coe_div, zpow_zero, one_mul, idx_coe] at this; simpa [rad] using this
    refine A.sorted.jump (by have := three_le_n; omega) (μ := fun j => seq (some 1) ((Y * twist 1 g⁻¹) · j))
      (fun j => (E j).imp fun w E => E.mono fun k => ?_) (fun k => ?_) (fun j k => ?_) j k
    rotate_right
    all_goals obtain ⟨k, s, rfl⟩ := exists_index A.n_pos k
    · rw [A.add_mul, stair_one]; linarith [A.mem j, A.mem k]
    · have : ∑ j, z.form (g.1 j) * (Y * twist 1 g⁻¹) k j = (Y * twist 1 g⁻¹ * (twist 1 g * hodge 1 z)) k (.last m) := by
        rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun j _ => (mul_comm ..).trans (congrArg _ ?_)
        simp [hodge, Matrix.mul_apply, vecMulVec_apply, twist_one, Hs.form_apply, Algebra.smul_def]
      rw [mul_assoc, ← mul_assoc (twist 1 g⁻¹), ← map_mul, inv_mul_cancel, map_one, one_mul] at this
      simp only [Z]; simp only [seq, mul_left_comm _ ((ℓ : Cl) ^ (_ : ℤ)), ← Finset.mul_sum, idx_add_mul, idx_coe, stair_one]
      rw [this, nnnorm_mul, nnnorm_ell_zpow, lev_mul_lt, A.add_mul]
      exact (nnnorm_le_iff.1 e ..).trans_lt (lev_lt.2 (by linarith [A.mem k, (A.bounds r d).1, R.cast_nonneg (α := ℝ)]))
    · have := G (k - 1)
      rw [nnnorm_seq, idx_add_mul, idx_coe, stair_one, lev_mul_lt, add_sub_right_comm, A.mean_add_mul]; rw [sub_add_cancel] at this
      exact (B k j).trans_lt (lev_lt.2 (by simp only [rad, one_ne_zero, ite_false]; linarith))

end Adapted

end SteinbergForms.Deform.Shell
