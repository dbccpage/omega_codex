import Mathlib

namespace Maass.Automorphic.Gap
open scoped RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {B : E →L[ℝ] E} {ρ : ℝ}

theorem le_of_geometric {a t C : ℝ} (p : 0 < ρ) (q : 0 < a) (h : ∀ n : ℕ, t ^ n * a ≤ C * ρ ^ n) : t ≤ ρ := by
  by_contra! l
  obtain ⟨n, k⟩ := pow_unbounded_of_one_lt (C / a) ((one_lt_div p).2 l)
  rw [div_pow, div_lt_div_iff₀ q (pow_pos p n)] at k
  exact (h n).not_gt k

theorem norm_le_of_pow (s : IsSelfAdjoint B) (p : 0 < ρ) {v C} (h : ∀ n : ℕ, ‖(B ^ n) v‖ ≤ C * ρ ^ n) : ‖B v‖ ≤ ρ * ‖v‖ := by
  obtain rfl | z := eq_or_ne v 0
  · simp
  replace z := norm_pos_iff.2 z
  have k (n : ℕ) : ‖B v‖ / ‖v‖ * ‖(B ^ n) v‖ ≤ ‖(B ^ (n + 1)) v‖ := by
    induction n with
    | zero => simp [z.ne']
    | succ n i =>
      simp only [pow_succ', mul_apply_eq_comp] at i ⊢
      generalize (B ^ n) v = w at *
      obtain e | e := (norm_nonneg (B w)).eq_or_lt'
      · simp [e]
      have c : ‖B w‖ * ‖B w‖ ≤ ‖w‖ * ‖B (B w)‖ :=
        ((real_inner_self_eq_norm_mul_norm _).symm.trans (s.isSymmetric w (B w))).trans_le (real_inner_le_norm _ _)
      apply le_of_mul_le_mul_right _ e
      grw [mul_assoc, c, ← mul_assoc, i, mul_comm]
  exact (div_le_iff₀ z).1 (le_of_geometric p z fun n => (geom_le (u := fun n => ‖(B ^ n) v‖) (by positivity) n fun n _ => k n).trans (h n))

theorem norm_le_of_total (s : IsSelfAdjoint B) (p : 0 < ρ) (l : ρ < 1) {e} (f : B e = e)
    (h : ∀ w ≠ 0, ⟪e, w⟫ = 0 → (∀ u, B u = 0 → ⟪u, w⟫ = 0) → ∃ q C, ⟪q, w⟫ ≠ 0 ∧ ∀ n : ℕ, ⟪q, (B ^ n) q⟫ ≤ C * ρ ^ n)
    {v} (o : ⟪e, v⟫ = 0) : ‖B v‖ ≤ ρ * ‖v‖ := by
  let D : Submodule ℝ E :=
    { carrier := {v | ∃ C, ∀ n : ℕ, ‖(B ^ n) v‖ ≤ C * ρ ^ n}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun ⟨C, a⟩ ⟨D, b⟩ => ⟨C + D, fun n => by grw [map_add, norm_add_le, a, b, add_mul]⟩
      smul_mem' := fun c _ ⟨C, a⟩ => ⟨‖c‖ * C, fun n => by grw [map_smul, norm_smul, a, mul_assoc]⟩ }
  have t (n : ℕ) u w : ⟪(B ^ n) u, w⟫ = ⟪u, (B ^ n) w⟫ := (s.pow n).isSymmetric u w
  have a : e ∈ Dᗮ := fun u ⟨C, b⟩ => by_contra fun z => l.not_ge <| le_of_geometric (C := C * ‖e‖) p (abs_pos.2 z) fun n => by
    have : (B ^ n) e = e := by induction n <;> simp [pow_succ, *, -t]
    grw [mul_right_comm, ← b, ← abs_real_inner_le_norm, t, this, one_pow, one_mul]
  obtain ⟨u, m, w, k, rfl⟩ := Dᗮᗮ.exists_add_mem_mem_orthogonal v
  rw [D.triorthogonal_eq_orthogonal] at k
  obtain rfl : w = 0 := by_contra fun z => by
    obtain ⟨q, C, n, b⟩ := h w z (by simpa [inner_add_right, m e a] using o) fun u z =>
      k u ⟨‖u‖, by rintro (_ | n) <;> simp [pow_succ, z]; positivity⟩
    refine n (k q ⟨√C, fun n => ?_⟩)
    rw [← Real.sqrt_sq (pow_pos p n).le, ← Real.sqrt_mul' _ (sq_nonneg _), norm_eq_sqrt_real_inner, t, ← mul_apply_eq_comp, sq, ← pow_add, ← pow_add]
    exact Real.sqrt_le_sqrt (b _)
  rw [D.orthogonal_orthogonal_eq_closure] at m
  rw [add_zero]
  exact le_on_closure (s := D) (f := (‖B ·‖)) (g := (ρ * ‖·‖)) (fun _ ⟨_, b⟩ => norm_le_of_pow s p b) (by fun_prop) (by fun_prop) m

end Maass.Automorphic.Gap
