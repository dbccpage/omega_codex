import Mathlib.Tactic
import Mathlib.Topology.Order.LeftRightNhds

namespace RankTwoForms.Heights.Complete.Near
open Set
variable {h G : ℝ → ℝ} {η : ℝ}

def Slopes (h G : ℝ → ℝ) (η : ℝ) : Prop := ∀ u > 0, ∃ s ∈ Icc (0 : ℝ) 1,
  (∀ v ∈ Ioc 0 u, h v + (u - v) * s ≤ h u + η * u) ∧ ∀ r ∈ Ioc 0 u⁻¹, G r + (u⁻¹ - r) * (1 - s) ≤ G u⁻¹ + η * u⁻¹

theorem Slopes.symm (H : Slopes h G η) : Slopes G h η := fun u p =>
  let ⟨s, m, a, b⟩ := H _ (inv_pos.2 p)
  ⟨1 - s, ⟨by linarith [m.2], by linarith [m.1]⟩, by simpa only [inv_inv] using b, by simpa only [sub_sub_cancel] using a⟩

theorem Slopes.sum (H : Slopes h G η) {x y c : ℝ} {n : ℕ} (e : 0 ≤ η) (n0 : 0 < n) (small : η ≤ (n : ℝ)⁻¹ ^ 3) (lo : (n : ℝ)⁻¹ ≤ x) (l : x ≤ y) (c0 : 0 ≤ c)
    (hi : c * y ^ 2 ≤ 1) : c * (y - x) * (1 - (n : ℝ)⁻¹) ≤ c * (h y - h x) + (G x⁻¹ - G y⁻¹) + 2 * (n : ℝ)⁻¹ := by
  have x0 : 0 < x := lt_of_lt_of_le (by positivity) lo
  choose! s mem a b using H
  obtain ⟨m, m0, rfl⟩ : ∃ m ≥ 0, y = x + n * m := ⟨(y - x) / n, div_nonneg (sub_nonneg.2 l) n.cast_nonneg, by field_simp; ring⟩
  have main : ∀ i ≤ n, c * m * (i + s (x + i * m) - 1) ≤ c * (h (x + i * m) - h x) + (G x⁻¹ - G (x + i * m)⁻¹) + i * (2 * (n : ℝ)⁻¹ ^ 2) := by
    intro i k
    induction i with
    | zero => simpa using mul_nonpos_of_nonneg_of_nonpos (mul_nonneg c0 m0) (sub_nonpos.2 (mem x x0).2)
    | succ i ih =>
      specialize ih (by omega)
      have top : c * (x + (i + 1 : ℕ) * m) ^ 2 ≤ 1 := le_trans (by gcongr) hi
      have bot : (n : ℝ)⁻¹ ≤ x + i * m := le_add_of_le_of_nonneg lo (by positivity)
      have u0 : 0 < x + i * m := by positivity
      rw [show x + (i + 1 : ℕ) * m = x + i * m + m by push_cast; ring] at top ⊢
      generalize x + i * m = u at *
      have p := a (u + m) (by positivity) u ⟨u0, by linarith⟩
      have q := b u u0 (u + m)⁻¹ ⟨by positivity, by gcongr; linarith⟩
      have prod : c * (u + m) * u ≤ 1 := by nlinarith [mul_nonneg (mul_nonneg c0 (add_nonneg u0.le m0)) m0]
      have gap : c * m ≤ u⁻¹ - (u + m)⁻¹ := by field_simp; nlinarith
      have big : c * (u + m) ≤ u⁻¹ := by field_simp; linarith
      have err : η * u⁻¹ ≤ (n : ℝ)⁻¹ ^ 2 := by grw [small, ← bot]; field_simp; rfl
      push_cast
      linear_combination ih + c * p + q + mul_le_mul_of_nonneg_right gap (sub_nonneg.2 (mem u u0).2) + η * big + 2 * err
  have := main n le_rfl
  have i : n * (n : ℝ)⁻¹ = 1 := by field_simp
  linear_combination this + c * m * (mem (x + n * m) (by positivity)).1 + (2 * (n : ℝ)⁻¹ - c * m) * i

theorem exists_slopes {ε : ℝ} (p : 0 < ε) : ∃ η > 0, ∀ {h G : ℝ → ℝ}, Slopes h G η → (∀ u ∈ Ioc 0 η⁻¹, h u ∈ Icc 0 (1 + η) ∧ G u ∈ Icc 0 (1 + η)) → 1 - ε ≤ h 1 := by
  obtain ⟨δ, d0, d1, de⟩ : ∃ δ > 0, δ ≤ 1 / 2 ∧ δ ≤ ε / 3 := ⟨_, by positivity, min_le_left .., min_le_right ..⟩
  obtain ⟨n, n0, small⟩ := Real.exists_nat_pos_inv_lt (show 0 < δ ^ 2 / 10 by positivity)
  refine ⟨(n : ℝ)⁻¹ ^ 3, by positivity, fun {h G} H k => ?_⟩
  have e0 : 0 < (n : ℝ)⁻¹ := by positivity
  have ed : (n : ℝ)⁻¹ ≤ δ := by nlinarith
  have t0 : 0 < 1 - δ := by linarith
  obtain ⟨c, c0, hc⟩ : ∃ c > 0, c * (1 - δ) ^ 2 = 1 := ⟨_, by positivity, inv_mul_cancel₀ (by positivity)⟩
  have A := H.sum (by positivity) n0 le_rfl le_rfl (by linarith) c0.le hc.le
  have B := H.sum (x := 1 - δ) (y := 1) (by positivity) n0 le_rfl (by linarith) (by linarith) zero_le_one (by simp)
  have C := H.symm.sum (y := 1) (by positivity) n0 le_rfl le_rfl (by linarith) zero_le_one (by simp)
  generalize (n : ℝ)⁻¹ = e at *
  have cube : e ^ 3 ≤ e := pow_le_of_le_one e0.le (by linarith) (by simp)
  have top : e⁻¹ ≤ (e ^ 3)⁻¹ := by gcongr
  obtain ⟨⟨a, -⟩, b, -⟩ := k e ⟨e0, by linarith [(one_le_inv₀ e0).2 (by linarith)]⟩
  obtain ⟨⟨-, a'⟩, -, b'⟩ := k e⁻¹ ⟨by positivity, top⟩
  obtain ⟨s, ⟨s0, -⟩, last, -⟩ := H 1 one_pos
  have c4 : c ≤ 4 := by nlinarith [show 1 / 4 ≤ (1 - δ) ^ 2 by nlinarith]
  have c1 : 2 * δ ≤ c - 1 := le_of_mul_le_mul_right (by nlinarith [sq_nonneg δ]) (pow_pos t0 2)
  rw [inv_one] at B C
  have main : (c - 1) * (1 - δ - h (1 - δ)) ≤ 19 * e := by
    have : 0 ≤ c * h e + c * e * δ + c * e ^ 2 + e ^ 2 + (1 - δ) * e := by positivity
    linear_combination A + B + C + b + a' + b' + 2 * cube + 2 * e * c4 + this
  have : 1 - δ - h (1 - δ) ≤ δ := by by_contra! n; nlinarith [mul_le_mul c1 n.le d0.le (by linarith)]
  linarith [last (1 - δ) ⟨t0, by linarith⟩, mul_nonneg d0.le s0]

end RankTwoForms.Heights.Complete.Near
