import Mathlib

namespace SteinbergForms.Abelian
open Filter Topology

variable {R J : Type*}

structure Inner (R : Type*) [AddCommGroup R] where
  form : R →+ R →+ ℝ
  comm (x y : R) : form x y = form y x
  nonneg (x : R) : 0 ≤ form x x

theorem Inner.sq_le [AddCommGroup R] (B : Inner R) (x y) : B.form x y ^ 2 ≤ B.form x x * B.form y y := by
  have := discrim_le_zero (a := B.form x x) (b := 2 * B.form x y) (c := B.form y y) fun t => Rat.denseRange_cast.induction_on t (isClosed_le continuous_const (by fun_prop)) fun q => by
    have := B.nonneg (q.num • x + q.den • y)
    simp [B.comm y x] at this
    rw [Rat.cast_def]; field_simp; linarith
  rw [discrim] at this; linarith

variable [Ring R] (B : J → Inner R)

def Inner.Bounds (α : R) (r : ℝ) : Prop := 0 < r ∧ ∀ j x, (B j).form (α * x) (α * x) ≤ r * (B j).form x x

theorem Inner.nonneg_of (b : Inner R) (adj : ∀ α, ∃ α', (∀ x y, b.form (α * x) y = b.form x (α' * y)) ∧ ∀ j x y, (B j).form (α * x) y = (B j).form x (α' * y))
    {C : ℝ} (bound : ∀ α r, Bounds B α r → b.form α α ≤ C * r) {S r} (s : Bounds B S r) (pos : ∀ j x, 0 ≤ (B j).form x (S * x)) : 0 ≤ b.form 1 S := by
  have one := b.nonneg 1
  have step (k : ℕ) (α r) (h : Bounds B α r) : b.form α α ≤ (b.form 1 1 + |C| * 2⁻¹ ^ k) * r := by
    induction k generalizing α r with
    | zero => exact (bound α r h).trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) h.1.le)
    | succ k ih =>
      obtain ⟨α', u, v⟩ := adj α
      have z := h.1
      have := ih (α' * α) (r * r) ⟨by positivity, fun j x => by
        have l (x) : (B j).form (α' * x) (α' * x) ≤ r * (B j).form x x := by
          have := ((B j).sq_le (α * (α' * x)) x).trans (mul_le_mul_of_nonneg_right (h.2 j _) ((B j).nonneg x))
          rw [v] at this
          nlinarith [mul_nonneg z.le ((B j).nonneg x)]
        rw [mul_assoc, mul_assoc]; exact (l _).trans (mul_le_mul_of_nonneg_left (h.2 j x) z.le)⟩
      have := (b.sq_le 1 (α' * α)).trans (mul_le_mul_of_nonneg_left this one)
      rw [← u, mul_one] at this
      exact le_of_sq_le_sq (by rw [pow_succ _ k]; nlinarith [sq_nonneg (|C| * 2⁻¹ ^ k * r)]) (by positivity)
  by_contra! n
  obtain ⟨N, l⟩ := exists_lt_nsmul (neg_pos.2 n) (b.form 1 1 * r)
  have := ge_of_tendsto' ((((tendsto_pow_atTop_nhds_zero_of_lt_one (by simp) two_inv_lt_one).const_mul _).const_add _).mul_const _) fun k =>
    step k (N • 1 - S) (N ^ 2 + r) ⟨by positivity [s.1], fun j x => by
      simp only [sub_mul, smul_one_mul, map_sub, map_nsmul, AddMonoidHom.sub_apply, AddMonoidHom.nsmul_apply, (B j).comm _ x]
      simp only [nsmul_eq_mul]; linarith [s.2 j x, mul_nonneg N.cast_nonneg (pos j x)]⟩
  simp only [map_sub, map_nsmul, AddMonoidHom.sub_apply, AddMonoidHom.nsmul_apply, b.comm S 1] at this
  simp only [nsmul_eq_mul] at this l
  linarith [b.nonneg S, mul_nonneg one s.1.le]

end SteinbergForms.Abelian
