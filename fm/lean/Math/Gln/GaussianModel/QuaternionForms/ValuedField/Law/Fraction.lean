import Gln.GaussianModel.QuaternionForms.ValuedField.Law.Length
import Gln.GaussianModel.QuaternionForms.ValuedField.Residue.Results

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory Valued.LengthLaw
open scoped ENNReal

variable {E E' R : Type} [VField E] [VField E'] [NRing R] {a b e f : E} {a' : E'} {s s' r ε : ℝ} {n : ℕ} {ι : Type*}

namespace Valued.LengthLaw

theorem pole_add_int (h : 0 ≤ v b) (a : E) : pole (a + b) = pole a :=
  have e r (l : r < 0) := rks_add_of_rks_eq_zero (rks_eq_zero_of_le (r := 0) h l) a
  le_antisymm (poleAt_le_of_rks fun r l => (e r l).le) (poleAt_le_of_rks fun r l => (e r l).ge)

theorem pole_int_mul (h : 0 ≤ v a) (b : E) : pole (a * b) ≤ pole b := poleAt_le_of_rks fun r _ => rks_int_mul_le h r b
theorem pole_mul_int (h : 0 ≤ v b) (a : E) : pole (a * b) ≤ pole a := poleAt_le_of_rks fun r _ => rks_mul_int_le h r a

theorem exists_denom_corner (i : e * e = e) (h : 0 ≤ v e) (l : e * a = a) (r : a * e = a) :
    ∃ b d, 0 ≤ v b ∧ 0 ≤ v d ∧ (a + e * b * e) * (e * d * e) = e := by
  obtain ⟨c, p⟩ := exists_splits 0 a
  have l' x : x * e * a = x * a := by rw [mul_assoc, l]
  have r' x : x * a * e = x * a := by rw [mul_assoc, r]
  have i' x : x * e * e = x * e := by rw [mul_assoc, i]
  have q := p.quasi
  have q' x : x * c * a * c = x * c := by simpa only [mul_assoc] using congrArg (x * ·) q
  have rank {f : E} (j : f * f = f) (x : e * f = f) (y : f * e = f) : (e - f) * (e - f) = e - f ∧ ‖e - f‖ = ‖e‖ - ‖f‖ :=
    ⟨by simp [mul_sub, sub_mul, i, j, x, y], by simpa [sub_mul, y] using rank_one_sub_mul j x⟩
  obtain ⟨A, A'⟩ := rank (f := a * c * e) (by simp [← mul_assoc, l', q']) (by simp [← mul_assoc, l]) (i' _)
  obtain ⟨B, B'⟩ := rank (f := e * (c * a)) (by simp [← mul_assoc, r', q']) (by simp [← mul_assoc, i]) (by simp [← mul_assoc, r'])
  have vA := le_v_sub h (v_mul_nonneg p.left h)
  have vB := le_v_sub h (v_mul_nonneg h p.right)
  obtain ⟨x, y, vx, vy, w⟩ := exists_factor_int (a := e - e * (c * a)) A vA (by
    have := rank_mul_le_left (a * c * e) a
    rw [l', p.rank_first] at this
    linarith [rks_idem B le_rfl, rank_mul_le_right e (c * a), p.rank_right])
  refine ⟨x * (e - e * (c * a)) - (a - a * c * a), c + (e - e * (c * a)) * y, le_v_sub (v_mul_nonneg vx vB) p.rest,
    le_v_add (by simpa using p.inv) (v_mul_nonneg vB vy), ?_⟩
  replace w := congrArg (e * · * e) w
  simp only [mul_sub, sub_mul, mul_add, add_mul, ← mul_assoc, l, r, i, l', r', i', q'] at w ⊢
  linear_combination (norm := abel) w

theorem exists_inverse_int (a : E) : ∃ b d, 0 ≤ v b ∧ 0 ≤ v d ∧ (a + b) * d = 1 := by
  simpa only [one_mul, mul_one] using exists_denom_corner (mul_one 1) v_one.ge (one_mul a) (mul_one a)

theorem exists_denom (a : E) : ∃ d, 0 ≤ v d ∧ len d = pole a ∧ 0 ≤ v (d * a) ∧ 0 ≤ v (a * d) := by
  obtain ⟨b, d, h, k, i⟩ := exists_inverse_int a
  have j := mul_eq_one_symm i
  refine ⟨d, k, (len_eq_pole j).trans (pole_add_int h a), ?_, ?_⟩
  · exact eq_sub_of_add_eq (mul_add d a b ▸ j) ▸ le_v_sub v_one.ge (v_mul_nonneg k h)
  · exact eq_sub_of_add_eq (add_mul a b d ▸ i) ▸ le_v_sub v_one.ge (v_mul_nonneg h k)

theorem lenTo_add_of_le_v (h : s ≤ v b) (a : E) : lenTo s (a + b) = lenTo s a :=
  have e r (l : r < s) := rks_add_of_rks_eq_zero (rks_eq_zero_of_le h l) a
  le_antisymm (lenTo_le_of_rks fun r _ l => (e r l).ge) (lenTo_le_of_rks fun r _ l => (e r l).le)

theorem exists_len_le (a : E) (s : ℝ) (p : 0 < ε) : ∃ b, s ≤ v b ∧ len (a + b) ≤ .ofReal (lenTo s a + ε) := by
  obtain ⟨t, w⟩ := exists_within E (lt_add_of_pos_right s p)
  obtain ⟨b, d, h, k, i⟩ := exists_inverse_int (Ring.inverse t * a)
  have l := w.le.trans (v_le_mul_right h t)
  have j : (a + t * b) * (d * Ring.inverse t) = 1 := by
    rw [← Ring.mul_inverse_cancel_left t a w.unit, ← mul_add, mul_assoc, ← mul_assoc _ d, i, one_mul, Ring.mul_inverse_cancel t w.unit]
  refine ⟨t * b, l, ?_⟩
  have o : rks (s + ε) (a + t * b) = 1 :=
    rks_eq_one_iff.2 ⟨.of_mul_eq_one _ j, Ring.inverse_unit (.mkOfMulEqOne _ _ j) ▸ w.inv.trans (v_le_mul_left k _)⟩
  grw [len_eq_lenTo o, lenTo_le_add _ (le_add_of_nonneg_right p.le), lenTo_add_of_le_v l, add_sub_cancel_left]

theorem poleAt_le_mul_left (w : Within r (r + ε) e) (s : ℝ) (a : E) : poleAt s a ≤ poleAt (s + r) (e * a) + .ofReal ε := by
  have p : 0 ≤ ε := by linarith [w.le_bound]
  grw [poleAt_le_shift (r := -(r + ε)) (b := e * a) fun x => le_trans (by rw [sub_neg_eq_add, add_sub_cancel_right]) (w.le_rks_mul_left _ a),
    poleAt_le_add (s + r), show s - -(r + ε) - (s + r) = ε by ring, rks_le_one, mul_one]

theorem le_of_forall_ofReal {x y : ℝ≥0∞} (h : ∀ ε : ℝ, 0 < ε → x ≤ y + .ofReal ε + .ofReal ε) : x ≤ y :=
  ENNReal.le_of_forall_pos_le_add fun ε p _ => by
    simpa [add_assoc, ← ENNReal.ofReal_add (half_pos (NNReal.coe_pos.2 p)).le (half_pos (NNReal.coe_pos.2 p)).le] using h (ε / 2) (half_pos p)

end Valued.LengthLaw

end QuaternionForms
