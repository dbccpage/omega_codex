import Gln.GaussianModel.QuaternionForms.ValuedField.Law.Additivity

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory Valued.LengthLaw
open scoped ENNReal

variable {E E' R : Type} [VField E] [VField E'] [NRing R] {a b e f : E} {a' : E'} {s s' r ε : ℝ} {n : ℕ} {ι : Type*}

theorem rks_triangular (i : e * e = e) (h : 0 ≤ v e) (t : (1 - e) * a * e = 0) (k : 0 ≤ v a) : rks 0 (a * e) + rks 0 ((1 - e) * a) ≤ rks 0 a := by
  lift e to 𝒪 E using h
  lift a to 𝒪 E using k
  have := rank_frobenius (red (1 - e)) (red a) (red e)
  simp only [← map_mul, rank_red] at this
  simpa [t, add_comm] using this

namespace Valued.LengthLaw

theorem pole_blocks (h : 0 ≤ v e) (k : 0 ≤ v f) (i : e * e = e) (j : f * f = f) (p : e * f = 0) (q : f * e = 0) (o : e + f = 1) (a : E) :
    pole (e * a * e) + pole (f * a * f) ≤ pole (e * a * e + f * a * f + e * a * f) := by
  refine (eq_or_ne (pole (e * a * e + f * a * f + e * a * f)) ∞).elim (· ▸ le_top) fun fin => ?_
  have m {x y z : E} (h : x * y = z) w : w * x * y = w * z := by rw [mul_assoc, h]
  obtain ⟨b, c, vb, vc, x⟩ := exists_denom_corner (a := e * a * e) i h (by simp [← mul_assoc, i]) (m i _)
  obtain ⟨b', c', vb', vc', y⟩ := exists_denom_corner (a := f * a * f) j k (by simp [← mul_assoc, j]) (m j _)
  have int {x y : E} (p : 0 ≤ v x) (q : 0 ≤ v y) : 0 ≤ v (e * x * e + f * y * f) := by apply_rules [le_v_add, v_mul_nonneg]
  have A : (e * a * e + f * a * f + (e * b * e + f * b' * f)) * (e * c * e + f * c' * f) = 1 := by
    simp only [mul_add, add_mul, ← mul_assoc, m p, m q, mul_zero, zero_mul] at x y ⊢
    linear_combination (norm := abel) x + y + o
  set u := e * a * e + f * a * f + e * a * f + (e * b * e + f * b' * f)
  set d := e * c * e + f * c' * f
  have B : u * d = e * a * f * d + 1 := by rw [← A, ← add_mul, add_comm (e * a * f), add_right_comm]
  have C : len (u * d) = pole (u * d) := by
    rw [B, len_eq_pole (b := -(e * a * f * d) + 1) (by simp [d, mul_add, add_mul, ← mul_assoc, m q]), pole_add_int v_one.ge,
      pole_add_int v_one.ge, pole_neg]
  have D : len d = pole (e * a * e) + pole (f * a * f) := by
    rw [len_eq_pole (mul_eq_one_symm A), pole_add_int (int vb vb'), pole, pole, pole, ← lintegral_add_left (by fun_prop)]
    refine lintegral_congr fun s => ?_
    rw [rks_add_of_blocks h h (by simp [← mul_assoc, i]) (by simp [← mul_assoc, p]) (m i _) (by simp [m q]), ENNReal.ofReal_add] <;> simp
  rw [← pole_add_int (int vb vb') (_ + _)] at fin ⊢
  have F := len_mul_add_pole u d
  rw [C, pole_eq_zero.2 (int vc vc'), add_zero, add_assoc, ENNReal.add_right_inj (ne_top_of_le_ne_top fin (pole_mul_int (int vc vc') u))] at F
  exact D ▸ le_add_self.trans F.ge

theorem pole_triangular (i : e * e = e) (h : 0 ≤ v e) (t : (1 - e) * a * e = 0) : pole (a * e) + pole ((1 - e) * a) ≤ pole a := by
  convert pole_blocks h (le_v_sub v_one.ge h) i (IsIdempotentElem.one_sub i) (by simp [mul_sub, i]) (by simp [sub_mul, i]) (by simp) a using 2
  · congr 1; linear_combination (norm := noncomm_ring) t
  · congr 1; linear_combination (norm := noncomm_ring) t
  · linear_combination (norm := noncomm_ring) t

end Valued.LengthLaw

theorem poleAt_triangular (i : e * e = e) (h : 0 ≤ v e) (t : (1 - e) * a * e = 0) (s : ℝ) :
    poleAt s (a * e) + poleAt s ((1 - e) * a) ≤ poleAt s a := le_of_forall_ofReal fun ε p => by
  obtain ⟨u, w, k⟩ := exists_within_apart E (lt_add_of_pos_right (-s) p) (1 - e)
  have l := pole_triangular (a := u * a) i h (by rw [← k.comm.left_comm, mul_assoc, t, mul_zero])
  have m : pole (u * a) ≤ poleAt s a := by simpa [pole_eq_poleAt] using poleAt_mul_le_of_left w.le 0 a
  grw [poleAt_le_mul_left w s (a * e), poleAt_le_mul_left w s (_ * a), add_neg_cancel, ← m, ← l, mul_assoc, ← k.comm.left_comm]
  exact le_of_eq (by simp only [pole_eq_poleAt]; abel)

theorem len_triangular (i : e * e = e) (h : 0 ≤ v e) (t : (1 - e) * a * e = 0) (k : 0 ≤ v a) :
    len a = len (a * e + (1 - e)) + len ((1 - e) * a + e) := by
  have o := le_v_sub v_one.ge h
  have i' x : x * e * e = x * e := by rw [mul_assoc, i]
  replace t : e * a * e = a * e := by linear_combination (norm := noncomm_ring) -t
  have t' x : x * e * a * e = x * a * e := by simpa only [mul_assoc] using congrArg (x * ·) t
  have u {x} (p : e * x * e = x * e) : e * x * a * e = x * a * e := by rw [← t', p, t']
  have u' := u (x := a * a) (by rw [← mul_assoc, u t])
  rw [← mul_assoc] at u'
  have m := v_mul_nonneg (v_mul_nonneg h k) o
  have w : Within 0 0 (1 + e * a * (1 - e)) := within_of_mul_eq_one (b := 1 - e * a * (1 - e))
    (by simp only [mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, ← mul_assoc, i', t, t', u t]; abel) (le_v_add v_one.ge m)
    (by simpa using le_v_sub v_one.ge m)
  have p := le_v_add (v_mul_nonneg o k) h
  have := len_mul (v_mul_nonneg p w.le) (le_v_add (v_mul_nonneg k h) o)
  rw [len_mul p w.le, len_eq_zero_iff.2 (w.rks_eq_one le_rfl), add_zero, add_comm (len _)] at this
  convert this
  simp only [mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, ← mul_assoc, i, i', t, t', u t, u']
  abel

end QuaternionForms
