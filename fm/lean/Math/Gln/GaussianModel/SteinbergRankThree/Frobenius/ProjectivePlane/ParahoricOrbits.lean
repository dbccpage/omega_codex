import Gln.GaussianModel.SteinbergRankThree.Frobenius.ProjectivePlane.Basic

namespace SteinbergRankThree.Frobenius.Unif
open Finset Matrix IsUltrametricDist
noncomputable section

variable {p : ℕ} [Fact p.Prime] {ϖ : Unif p} {w : ϖ.group → ℝ} {g : ϖ.group} {x y z : ℚ_[p]}

variable (ϖ) in
def point (y z : ℚ_[p]) : ϖ.group := ϖ.special !![1, y, z; 0, 1, 0; 0, 0, 1]

variable (ϖ) in
def farPoint : ϖ.group := ϖ.special !![0, 1, 0; -1, 0, 0; 0, 0, 1]

theorem farPoint_mem : ϖ.farPoint ∈ ϖ.K := by simp [farPoint, special_mem, Fin.forall_fin_succ]

abbrev InBall (g : ϖ.group) : Prop := ‖g.1.1 0 1‖ < ‖g.1.1 0 0‖ ∧ ‖g.1.1 0 2‖ < ‖g.1.1 0 0‖

theorem of_not_inBall (h : ¬ InBall g) : g.1.1 0 1 ≠ 0 ∧ ‖g.1.1 0 0‖ ≤ ‖g.1.1 0 1‖ ∧ ‖g.1.1 0 2‖ ≤ ‖g.1.1 0 1‖ ∨
    g.1.1 0 2 ≠ 0 ∧ ‖g.1.1 0 0‖ ≤ ‖g.1.1 0 2‖ ∧ ‖g.1.1 0 1‖ ≤ ‖g.1.1 0 2‖ := by
  have : ¬ (‖g.1.1 0 0‖ ≤ 0 ∧ ‖g.1.1 0 1‖ ≤ 0 ∧ ‖g.1.1 0 2‖ ≤ 0) := fun k => g.1.det.ne_zero <| by
    simp only [norm_le_zero_iff] at k; simp [det_fin_three, k]
  simp only [← norm_pos_iff]
  unfold InBall at h
  grind

theorem sum_line (n : y ≠ 0) (a : ‖x‖ ≤ ‖y‖) (b : ‖z‖ ≤ ‖y‖) (α β : ℝ) :
    ∑ j : Fin p, ∑ i : Fin p, (if ‖y‖ < p * ‖x + j.1 * z + i.1 * y‖ ∧ ‖z‖ < p * ‖x + j.1 * z + i.1 * y‖ then α else β) = p * (p * α + (β - α)) := by
  refine (sum_congr rfl (g := fun _ => p * α + (β - α)) fun j _ => ?_).trans (by simp [mul_add, mul_sub])
  obtain ⟨c, e⟩ := exists_digit n ((norm_add_le_max x (j.1 * z)).trans (max_le a ((norm_nat_mul_le _ _).trans b)))
  refine (sum_congr rfl (g := fun i => α + if i = c then β - α else 0) fun i _ => ?_).trans (by simp [sum_add_distrib])
  simp only [and_iff_left_of_imp b.trans_lt]
  simp only [← not_le (b := ‖y‖), mul_norm_le n, e]
  by_cases i = c <;> simp [*]

theorem inBall_mul (a) : InBall (g * (ϖ.n a * ϖ.S)) ↔ ‖g.1.1 0 1‖ < p * ‖g.1.1 0 0 + a.1.1 * g.1.1 0 1 + a.2.1 * g.1.1 0 2‖ ∧
    ‖g.1.1 0 2‖ < p * ‖g.1.1 0 0 + a.1.1 * g.1.1 0 1 + a.2.1 * g.1.1 0 2‖ := by
  simp [InBall, ← mul_assoc, val_S, n_eq, Matrix.mul_apply (M := g.1.1), Fin.sum_univ_three, ϖ.norm_val, mul_comm]

namespace IsWeight
variable (h : IsWeight w)
include h

theorem of_row {k : ϖ.group} (s : ϖ.scale k = 1) (c) (e : ∀ j, g.1.1 0 j = c * k.1.1 0 j) : w g = ϖ.scale g * w k := by
  have r j : (g * k⁻¹).1.1 0 j = c * (1 : Matrix (Fin 3) (Fin 3) ℚ_[p]) 0 j := by
    rw [← k.1.mul_inv]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul, Matrix.mul_apply, e, mul_sum, mul_assoc]
  simpa [s] using h.left (g * k⁻¹) k ((r 1).trans (by simp)) ((r 2).trans (by simp))

theorem chart (n : g.1.1 0 0 ≠ 0) : w g = ϖ.scale g * w (ϖ.point (g.1.1 0 1 / g.1.1 0 0) (g.1.1 0 2 / g.1.1 0 0)) :=
  h.of_row (scale_special _ _) (g.1.1 0 0) (by simp [point, Fin.forall_fin_succ, mul_div_cancel₀ _ n])

theorem near (n : InBall g) : ∃ b ∈ ϖ.B, w g = ϖ.scale g * w b := by
  have o := (norm_nonneg _).trans_lt n.1
  refine ⟨_, ?_, h.chart (norm_pos_iff.1 o)⟩
  simp [mem_B, point, special_mem, Fin.forall_fin_succ, div_le_one o, div_lt_one o, n.1, n.2, n.1.le, n.2.le]

theorem far (n : ¬ InBall g) : ∃ b ∈ ϖ.B, w g = ϖ.scale g * w (ϖ.farPoint * b) := by
  obtain ⟨o, a, b⟩ | ⟨o, a, b⟩ := of_not_inBall n
  · refine ⟨ϖ.special !![1, 0, 0; g.1.1 0 0 / g.1.1 0 1, 1, g.1.1 0 2 / g.1.1 0 1; 0, 0, 1], ?_, h.of_row (by simp [farPoint]) (g.1.1 0 1) ?_⟩
    · simp [mem_B, special_mem, Fin.forall_fin_succ, div_le_one (norm_pos_iff.2 o), a, b]
    · simp [farPoint, Fin.forall_fin_succ, mul_div_cancel₀ _ o]
  · refine ⟨ϖ.special !![1, 0, 0; g.1.1 0 0 / g.1.1 0 2, g.1.1 0 1 / g.1.1 0 2, 1; 0, -1, 0], ?_, h.of_row (by simp [farPoint]) (g.1.1 0 2) ?_⟩
    · simp [mem_B, special_mem, Fin.forall_fin_succ, div_le_one (norm_pos_iff.2 o), a, b]
    · simp [farPoint, Fin.forall_fin_succ, mul_div_cancel₀ _ o]

theorem eq_of_const (c : ∀ k ∈ ϖ.K, w k = w 1) (g) : w g = ϖ.scale g * w 1 := by
  by_cases n : InBall g
  · obtain ⟨b, m, e⟩ := h.near n; rw [e, c b m.1]
  · obtain ⟨b, m, e⟩ := h.far n; rw [e, c _ (mul_mem farPoint_mem m.1)]

theorem eq_ite (f : Fixes ϖ.B w) (g) : w g = ϖ.scale g * if InBall g then w 1 else w ϖ.farPoint := by
  split_ifs with n
  · obtain ⟨b, m, e⟩ := h.near n; rw [e, ← f 1 b m, one_mul]
  · obtain ⟨b, m, e⟩ := h.far n; rw [e, f _ b m]

theorem eq_far (f : Fixes ϖ.B w) (k : g ∈ ϖ.K) (n : g ∉ ϖ.B) : w g = w ϖ.farPoint := by
  have a := (mem_K.1 k).1 0 0
  have : ¬ InBall g := fun i => n (mem_B.2 ⟨k, i.1.trans_le a, i.2.trans_le a⟩)
  simp only [h.eq_ite f g, this, ↓reduceIte, scale_of_mem k, one_mul]

theorem U_sub (b : Fixes ϖ.B w) : ∃ c, ∀ g, U w g = p ^ 2 * w g + ϖ.scale g * c := by
  refine ⟨(p ^ 3 - p ^ 2) * w 1, fun g => ?_⟩
  simp only [U, h.eq_ite b (g * _), h.eq_ite b g, map_mul, scale_of_mem (n_mem _).1, scale_S, ← mul_sum, inBall_mul]
  by_cases n : InBall g
  · have l := le_mul_of_one_le_left (norm_nonneg (g.1.1 0 0)) (one_lt_prime (p := p)).le
    have k {x y : ℚ_[p]} (a : ℕ) (l : ‖y‖ < ‖x‖) : ‖x + a * y‖ = ‖x‖ := by
      have := (norm_nat_mul_le a y).trans_lt l
      rw [norm_add_eq_max_of_norm_ne_norm this.ne', max_eq_left this.le]
    have e (a b : ℕ) := (k b (n.2.trans_eq (k a n.1).symm)).trans (k a n.1)
    simp [e, n.1.trans_le l, n.2.trans_le l, InBall, n]; ring
  simp only [n, ↓reduceIte]
  obtain ⟨o, a, b⟩ | ⟨o, a, b⟩ := of_not_inBall n
  · simp only [Fintype.sum_prod_type_right, add_right_comm _ (_ * g.1.1 0 1), sum_line o a b]; ring
  · simp only [Fintype.sum_prod_type, and_comm (a := ‖g.1.1 0 1‖ < _), sum_line o a b]; ring

end IsWeight
end
end SteinbergRankThree.Frobenius.Unif
