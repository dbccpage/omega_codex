import Gln.GaussianModel.TensorProducts.Crossing.Frame
import Gln.GaussianModel.TensorProducts.Crossing.SublatticeChain
import Gln.GaussianModel.TensorProducts.Crossing.Hecke

namespace GaussianTensorProducts.Cross
open Grand Grand.𝔸 Grand.Chain FormsAsCovers.Tube Real
open scoped Matrix

variable {n ℓ j : ℕ} {c : Chain n} {g : GL (Fin n) ℝ} {k : GL (Fin n) Zhat} {t σ B : ℝ}

theorem mem_older_join {w} : w ∈ older ((join g k)⁻¹ • c) (begins c (join g k) - t) ↔ act g.1 (ι w) ∈ points c t :=
  mem_points_inv.trans (by rw [begins, ← sub_add, sub_add_cancel_left, neg_add_cancel_comm]; rfl)

theorem position_frame (L : Frames n ℓ j) (x) : position (join g k * L.frame x) = position (join g k) - L.len x * log ℓ := by
  have : |(L.g x).1.det| = ℓ ^ L.len x := by rw [(L.isSub x).real, ← Int.cast_det, ← Int.cast_abs, ← Nat.cast_natAbs, L.det_mat, Nat.cast_pow]
  rw [join_mul_join, position_join, position_join, Units.val_mul, Matrix.det_mul, abs_mul, log_mul (abs_ne_zero.2 g.det_ne_zero) (abs_ne_zero.2 (L.g x).det_ne_zero), this, log_pow, neg_add']

variable (a : At c (join g k)) (l : Long ℓ ((join g k)⁻¹ • c)) (L : Frames n ℓ j)
include l

include a in
theorem at_sub {x} (z : lasts ((join g k)⁻¹ • c) (L.sub x) ≠ 0) : At c (join g k * L.frame x) ∧ position (join g k * L.frame x) = position (join g k) - L.len x * log ℓ ∧
    densityTime c (position (join g k * L.frame x)) = lasts ((join g k)⁻¹ • c) (L.sub x) ∧
    finish c (position (join g k * L.frame x)) = begins c (join g k) - subAge ((join g k)⁻¹ • c) (L.sub x) + lasts ((join g k)⁻¹ • c) (L.sub x) := by
  have e := (L.isSub x).real
  have pos : 0 < c.zp ℓ := by simpa using l.pos
  have s := stays_sub (u := L.u x) l.stays e (L.sub_eq x ▸ z)
  have d := duration_sub l.stays e (let ⟨_, p, o⟩ := exists_of_lasts z; L.sub_eq x ▸ o ▸ mt (older_eq_top l.stays).1 p.not_ge) s
  have acc {N} (m : N ∈ away c) := (l.stays.accurate_iff s (a.accurate m) m.1 ((away_smul.ge m).2.trans_lt l.stays.duration_pos) e).2 ((L.isSub x).finite (by
    rintro ⟨M, rfl⟩; linarith [zParameter_mul (c := c) (by simpa using l.stays.sharp) m.1, m.2, c.fibreWeight_nonneg M]))
  rw [← mul_smul, ← mul_inv_rev, join_mul_join] at s d acc
  have b : At c (join (g * L.g x) (k * L.u x)) := ⟨⟨1, ⟨one_ne_zero, by simp⟩, fun i j => by
    rw [Nat.cast_one, one_mul, one_mul, join_inv]; exact ⟨((k * L.u x).1 i j).2, ((k * L.u x)⁻¹.1 i j).2⟩⟩, s, acc⟩
  rw [join_mul_join, b.dwell_eq pos, b.finish_join pos, d, ← L.sub_eq, add_left_inj]
  refine ⟨b, join_mul_join ▸ position_frame L x, rfl, eq_of_forall_ge_iff fun t => ?_⟩
  rw [← sub_nonpos, ← older_eq_top s, sub_le_comm, l.le_subAge, Submodule.eq_top_iff', L.sub_eq]
  simp only [SetLike.le_def, LinearMap.mem_range, forall_exists_index, forall_apply_eq_imp_iff, mem_older_join, Matrix.mulVecLin_apply, ← mulVec_ι e, act_eq,
    Units.val_mul, Matrix.mulVec_mulVec]

theorem exists_lasts (r : Reaches B c σ) (z : j ≠ 0) (near : |position (join g k) - σ - j * log ℓ| < log ℓ) :
    ∃ x, L.len x = j ∧ lasts ((join g k)⁻¹ • c) (L.sub x) ≠ 0 ∧ position (join g k) - σ = j * log ℓ := by
  obtain ⟨g', -, s, rfl⟩ := r
  obtain ⟨g', rfl⟩ := mul_left_surjective g g'
  rw [← mul_inv_cancel k, ← join_mul_join, mul_inv_rev, mul_smul] at s
  rw [position_join, position_join, Units.val_mul, Matrix.det_mul, abs_mul, log_mul (abs_ne_zero.2 g.det_ne_zero) (abs_ne_zero.2 g'.det_ne_zero), neg_sub_neg, add_sub_cancel_left] at near ⊢
  have pos := (abs_nonneg _).trans_lt near
  obtain ⟨A, b, e, d⟩ := l.exists_index s ((log_nonneg_iff (abs_pos.2 g'.det_ne_zero)).1 (by nlinarith [abs_lt.1 near, Nat.one_le_cast_iff_ne_zero (α := ℝ).2 z]))
  rw [e, ← Int.cast_det, ← Int.cast_abs, ← Nat.cast_natAbs, d, Nat.cast_pow, log_pow] at near ⊢
  rw [← sub_mul, abs_mul, abs_of_pos pos, mul_lt_iff_lt_one_left pos] at near
  obtain rfl : b = j := by have : |(b - j : ℤ)| < 1 := mod_cast near
                           grind
  obtain ⟨x, len, sub⟩ := L.all (A := A) (Int.natAbs_eq_iff_associated.1 (by simpa))
  refine ⟨x, len, ?_, rfl⟩
  rw [sub, ← duration_sub l.stays e (sub ▸ L.sub_ne_top (len.trans_ne z)) s]; exact s.duration_pos.ne'

end GaussianTensorProducts.Cross
