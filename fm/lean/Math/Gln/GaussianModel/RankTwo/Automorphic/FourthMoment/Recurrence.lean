import Gln.GaussianModel.RankTwo.Automorphic.FourthMoment.Defs

namespace Automorphic.Fourth
open Finset

def step (r : ℝ) (T : ℕ → ℂ) (k : ℕ) : ℂ := T (k + 1) - r * T k

def Stable (P : (ℕ → ℂ) → ℕ → ℂ) (n : ℕ) : Prop := ∃ C ≥ (1 : ℝ), ∀ (T : ℕ → ℂ) (d : ℕ), ∀ E ≥ 0, ∀ e ≥ 0, (∀ i ≤ n, ‖T i‖ ≤ E) →
  (∀ k, ‖P T k‖ ≤ e) → ‖T d‖ ≤ C * (E + d * e)

theorem stable_one : Stable (step 1) 0 := ⟨1, le_rfl, fun T d E _ e _ h k => by
  induction d with
  | zero => simpa using h 0 le_rfl
  | succ d ih =>
    have := k d
    simp only [step, Complex.ofReal_one, one_mul] at this
    push_cast; linarith [norm_le_insert' (T (d + 1)) (T d)]⟩

theorem Stable.step {P n} (h : Stable P n) {r : ℝ} (m : r ∈ Set.Ioo 0 1) : Stable (fun T => P (step r T)) (n + 1) := by
  obtain ⟨C, one, h⟩ := h
  obtain ⟨p, l⟩ := m
  obtain ⟨D, eq⟩ : ∃ D, D * (1 - r) = 2 * C := ⟨_, div_mul_cancel₀ _ (by linarith)⟩
  have o : 1 ≤ D := by nlinarith
  refine ⟨D, o, fun T d E z e z' b k => ?_⟩
  have nr (x : ℂ) : ‖r * x‖ = r * ‖x‖ := by simp [abs_of_pos p]
  induction d with
  | zero => push_cast; nlinarith [b 0 (by simp)]
  | succ d ih =>
    have := h (Fourth.step r T) d (2 * E) (by positivity) e z' (fun i li => by
      grw [Fourth.step, norm_sub_le, nr, b i (by omega), b (i + 1) (by omega), l]; linarith) k
    grw [norm_le_insert' (T (d + 1)) (r * T d), nr, ih, show ‖T (d + 1) - r * T d‖ ≤ _ from this]
    have : 0 ≤ C * (d * e) + D * e := by positivity
    push_cast; linear_combination this - (E + d * e) * eq

theorem exists_kills : ∃ l, Kills l ∧ Stable (fun T k => ∑ i, l i * T (k + i)) 5 := by
  obtain ⟨r, e⟩ : ∃ r, r = Real.exp (-1 / 2) := ⟨_, rfl⟩
  have m : r ∈ Set.Ioo 0 1 := e ▸ ⟨Real.exp_pos _, by norm_num⟩
  have s : r ^ 2 ∈ Set.Ioo 0 1 := ⟨pow_pos m.1 2, pow_lt_one₀ m.1.le m.2 two_ne_zero⟩
  refine ⟨![r ^ 8, -(r ^ 8 + 2 * r ^ 7 + 3 * r ^ 6), 2 * r ^ 7 + 4 * r ^ 6 + 6 * r ^ 5 + 3 * r ^ 4, -(r ^ 6 + 6 * r ^ 5 + 6 * r ^ 4 + 6 * r ^ 3 + r ^ 2),
    3 * r ^ 4 + 6 * r ^ 3 + 4 * r ^ 2 + 2 * r, -(3 * r ^ 2 + 2 * r + 1), 1], fun y p lp q lq => ?_, ?_⟩
  · have (i : ℕ) : Real.exp (-(y + i) / 2) = Real.exp (-y / 2) * r ^ i := by rw [e, ← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
    simp only [this, Fin.sum_univ_seven]
    interval_cases p <;> interval_cases q <;> simp <;> ring
  · convert ((((stable_one.step m).step m).step s).step s).step s using 1
    ext T k; simp [Fin.sum_univ_seven, step, add_assoc]; ring

end Automorphic.Fourth
