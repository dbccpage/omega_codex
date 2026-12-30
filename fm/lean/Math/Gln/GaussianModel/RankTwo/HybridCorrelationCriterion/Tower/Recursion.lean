import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.Mul

namespace RankTwoForms.Hybrid.Recursion
open Finset

variable {ρ : ℝ}

theorem step {w c x π Y : ℝ} {j : ℕ} (r : ρ ∈ Set.Ioo 0 1) (w0 : 0 < w) (c0 : 0 < c) (y : 0 < Y) (e : ρ * x + π * c = w) (p : j ≠ 0 → π = 1 - ρ)
    (h : (ρ * Y + π) * c ^ (2 * j + 1) ≤ w ^ (2 * j + 1)) : Y * c ^ (2 * j + 1) ≤ x ^ (2 * j + 1) := by
  have ⟨r0, r1⟩ := r
  refine le_of_mul_le_mul_left ?_ r0
  obtain rfl | n := eq_or_ne j 0
  · simp at h ⊢; linarith
  obtain rfl := p n
  have s : 0 < 1 - ρ := by linarith
  obtain l | l := le_total 0 x
  · have := (convexOn_pow (2 * j + 1)).2 l c0.le r0.le s.le (by ring)
    simp only [smul_eq_mul, e] at this; linarith
  have : w ^ (2 * j + 1) ≤ (1 - ρ) * c ^ (2 * j + 1) := calc
    _ ≤ ((1 - ρ) * c) ^ (2 * j + 1) := by gcongr; nlinarith
    _ ≤ _ := by rw [mul_pow]; gcongr; exact pow_le_of_le_one s.le (by linarith) (by simp)
  have : 0 < ρ * Y * c ^ (2 * j + 1) := by positivity
  linarith

theorem exists_scales {R π Y : ℕ → ℝ} (r : ρ ∈ Set.Ioo 0 1) (R0 : ∀ j, 0 < R j) (y : ∀ j, Y j ∈ Set.Ioc 0 1) (p : ∀ j ≠ 0, π j = 1 - ρ)
    (h : ∀ j, ρ * Y (j + 1) + π j ≤ Y j * R j) : ∃ w c : ℕ → ℝ, w 0 = 1 ∧ ∀ j, 0 < w j ∧ 0 < c j ∧
      ρ * w (j + 1) + π j * c j = w j ∧ c j ^ (2 * j + 1) = ∏ i ∈ range (j + 1), w i ^ 2 / R i ∧ Y (j + 1) * c j ≤ w (j + 1) := by
  obtain ⟨w, P, w0, P0, Ps, ws⟩ : ∃ w P : ℕ → ℝ, w 0 = 1 ∧ P 0 = 1 ∧ (∀ j, P (j + 1) = P j * (w j ^ 2 / R j)) ∧
      ∀ j, w (j + 1) = (w j - π j * P (j + 1) ^ ((2 * j + 1 : ℕ) : ℝ)⁻¹) / ρ :=
    let s (j : ℕ) : ℝ × ℝ := j.rec (1, 1) fun j s => ((s.1 - π j * (s.2 * (s.1 ^ 2 / R j)) ^ ((2 * j + 1 : ℕ) : ℝ)⁻¹) / ρ, s.2 * (s.1 ^ 2 / R j))
    ⟨fun j => (s j).1, fun j => (s j).2, rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  have prod (j) : P j = ∏ i ∈ range j, w i ^ 2 / R i := (prod_range_induction _ P P0 j fun _ _ => Ps _).symm
  let c (j : ℕ) := P (j + 1) ^ ((2 * j + 1 : ℕ) : ℝ)⁻¹
  have e (j) : ρ * w (j + 1) + π j * c j = w j := by rw [ws, mul_div_cancel₀ _ r.1.ne']; ring
  let Good (j) := 0 < w j ∧ 0 < P j ∧ Y j * P j * w j ≤ w j ^ (2 * j)
  have next {j} (g : Good j) : 0 < c j ∧ c j ^ (2 * j + 1) = P (j + 1) ∧ Y (j + 1) * c j ≤ w (j + 1) ∧ Good (j + 1) := by
    obtain ⟨a, b, g⟩ := g
    have := R0 j
    have ⟨y0, y1⟩ := y (j + 1)
    have q : 0 < P (j + 1) := by rw [Ps]; positivity
    have c0 : 0 < c j := by positivity
    have k : c j ^ (2 * j + 1) = P (j + 1) := Real.rpow_inv_natCast_pow q.le (by simp)
    have s := step r a c0 y0 (e j) (p j) <| calc
      _ ≤ Y j * R j * c j ^ (2 * j + 1) := by gcongr; exact h j
      _ = Y j * P j * w j * w j := by rw [k, Ps]; field_simp
      _ ≤ _ := by rw [pow_succ]; gcongr
    have t : Y (j + 1) * c j ≤ w (j + 1) := (odd_two_mul_add_one j).pow_le_pow.1 <| le_trans
      (by rw [mul_pow]; gcongr; exact pow_le_of_le_one y0.le y1 (by simp)) s
    have z : 0 < w (j + 1) := lt_of_lt_of_le (by positivity) t
    exact ⟨c0, k, t, z, q, k ▸ mul_le_mul_of_nonneg_right s z.le⟩
  have good (j) : Good j := by
    induction j with
    | zero => simpa [Good, w0, P0] using (y 0).2
    | succ j h => exact (next h).2.2.2
  exact ⟨w, c, w0, fun j => have g := good j; have ⟨a, b, t, _⟩ := next g; ⟨g.1, a, e j, b.trans (prod _), t⟩⟩

end RankTwoForms.Hybrid.Recursion
