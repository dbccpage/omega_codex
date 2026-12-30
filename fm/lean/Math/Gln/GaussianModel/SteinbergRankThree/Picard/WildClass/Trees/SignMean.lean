import Gln.GaussianModel.SteinbergRankThree.Picard.WildClass.Defs

noncomputable section

namespace SteinbergRankThree.Picard.Wild

open Finset Filter Topology

variable {ι : Type} [Fintype ι] {a b : ℤˣ → ℝ} {t L P Q E ε : ℝ}

theorem sum_signs (f : ℤˣ → ℝ) : ∑ s, f s = f 1 + f (-1) := by simp

theorem abs_sum_le_card {f : ι → ℝ} (h : ∀ i, |f i| ≤ E) : |∑ i, f i| ≤ Fintype.card ι * E := by grw [abs_sum_le_sum_abs, h]; simp

theorem mean_near (s : ι → ℤˣ) {x : ι → ℤˣ → ℝ} {z : ι → ι → ℤˣ → ℤˣ → ℝ} {k : ι → ι → ℝ} (a0 : ∀ s, 0 ≤ a s) (lo : ∀ s, t - L ≤ a s)
    (hi : ∀ s, a s ≤ t) (b0 : ∀ s, 0 ≤ b s) (b1 : ∀ s, b s ≤ L) (x0 : ∀ i s, 0 ≤ x i s) (z0 : ∀ i j s s', 0 ≤ z i j s s')
    (one : ∀ i, |∑ s, x i s - P| ≤ E) (two : ∀ i j, ∑ s, ∑ s', z i j s s' = Q)
    (signed : ∀ i j, |∑ s : ℤˣ, ∑ s' : ℤˣ, (s : ℤ) * (s' : ℤ) * z i j s s' + 2 * k i j| ≤ 2 * ε) : letI m : ℝ := Fintype.card ι
    |∑ e, (∑ i, a (e * s i) * x i (e * s i) - (∑ i, ∑ j, a (e * s i) * a (e * s j) * z i j (e * s i) (e * s j) -
        ∑ i, a (e * s i) * b (e * s i) * z i i (e * s i) (e * s i)) / 2) -
      (m * t * P - t ^ 2 * (m ^ 2 * Q / 2 - ∑ i, ∑ j, (s i : ℤ) * (s j : ℤ) * k i j) / 2)| ≤
        m * (t * E + L * (P + E) + t * L * Q / 2) + m ^ 2 * (L * t * Q + t ^ 2 * ε / 2) := by
  have t0 := (a0 1).trans (hi 1); have L0 := (b0 1).trans (b1 1)
  have A (i) : |∑ e, a (e * s i) * x i (e * s i) - t * P| ≤ t * E + L * (P + E) := by
    have l (s) := mul_le_mul_of_nonneg_right (lo s) (x0 i s); have h (s) := mul_le_mul_of_nonneg_right (hi s) (x0 i s)
    obtain ⟨p, q⟩ := abs_le.1 (sum_signs _ ▸ one i)
    have := mul_le_mul_of_nonneg_left p t0; have := mul_le_mul_of_nonneg_left q t0; have := mul_le_mul_of_nonneg_left q L0
    rw [show ∑ e, a (e * s i) * x i (e * s i) = _ from Equiv.sum_comp (.mulRight (s i)) fun e => a e * x i e, sum_signs, abs_le]
    constructor <;> linarith [l 1, l (-1), h 1, h (-1)]
  have B (i j) : |∑ e, a (e * s i) * a (e * s j) * z i j (e * s i) (e * s j) - t ^ 2 * (Q / 2 - (s i : ℤ) * (s j : ℤ) * k i j)| ≤ 2 * L * t * Q + t ^ 2 * ε := by
    have l (s s') : (t ^ 2 - 2 * L * t) * z i j s s' ≤ a s * a s' * z i j s s' := mul_le_mul_of_nonneg_right (by nlinarith [lo s, lo s', hi s, hi s']) (z0 ..)
    have h (s s') := mul_le_mul_of_nonneg_right (mul_le_mul (hi s) (hi s') (a0 _) t0) (z0 i j s s')
    obtain ⟨p, q⟩ := abs_le.1 (signed i j)
    replace p := mul_le_mul_of_nonneg_left p (sq_nonneg t); replace q := mul_le_mul_of_nonneg_left q (sq_nonneg t)
    rcases Int.units_eq_one_or (s i) with e | e <;> rcases Int.units_eq_one_or (s j) with f | f <;>
      simp only [sum_signs, ← two i j, abs_le, e, f, mul_one, mul_neg, neg_neg] at p q ⊢ <;> push_cast at p q ⊢ <;> constructor <;>
      linarith only [p, q, l 1 1, l 1 (-1), l (-1) 1, l (-1) (-1), h 1 1, h 1 (-1), h (-1) 1, h (-1) (-1)]
  have C (i) : |∑ e, a (e * s i) * b (e * s i) * z i i (e * s i) (e * s i)| ≤ t * L * Q := by
    rw [abs_of_nonneg (sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (a0 _) (b0 _)) (z0 ..)), ← two i i, ← Equiv.sum_comp (.mulRight (s i)) (∑ s, z i i · s), mul_sum]
    exact sum_le_sum fun e _ => mul_le_mul (mul_le_mul (hi _) (b1 _) (b0 _) t0) (single_le_sum (fun a _ => z0 i i (e * s i) a) (mem_univ _))
      (z0 ..) (mul_nonneg t0 L0)
  replace A := abs_sum_le_card A; replace B := abs_sum_le_card fun i => abs_sum_le_card (B i); replace C := abs_sum_le_card C
  simp only [sum_signs, sum_sub_distrib, sum_add_distrib, ← mul_sum _ _ (t ^ 2), sum_const, card_univ, nsmul_eq_mul, abs_le] at A B C ⊢
  constructor <;> linarith only [A, B, C]

def loss (d μ m t W k : ℝ) : ℝ := m * t * d * W * μ - t ^ 2 * ((m * d * μ) ^ 2 - k) / 4

def error (d μ m t W E L ε : ℝ) : ℝ :=
  (m * (t * E * μ + L * (2 * d * W + E) * μ + t * L * (d * μ) ^ 2) + m ^ 2 * (2 * L * t * (d * μ) ^ 2 + t ^ 2 * ε * μ ^ 2)) / 2

theorem exists_thickness {b w : ℝ} (b0 : 0 < b) (w0 : 0 < w) (ε0 : 0 < ε) (C d μ E L : ℝ) : ∃ δ > 0, δ ≤ 1 ∧ b * δ ≤ 1 ∧ b * δ ≤ w ∧
    ∀ m ≥ 0, ∀ r > m, ∀ᶠ t in atTop, C * (1 + m * (t * δ + 1)) ≤ t * r ∧ letI W := t * r + m * (t * w); letI p := t * (b * δ * m)
      ∀ x y k, |x - W ^ 2| ≤ 2 * W * p + p ^ 2 → |x - y - loss d μ m t W k| ≤ error d μ m t W (E * (1 + m * (t * δ + 1))) L δ →
        |y / t ^ 2 - ((r + m * (w - d * μ / 2)) ^ 2 - k / 4)| ≤ ε * r ^ 2 := by
  have tiny (f : ℝ → ℝ) {a} (p : 0 < a) (c : Continuous f := by fun_prop) (z : f 0 = 0 := by simp) : ∀ᶠ δ in 𝓝[>] 0, f δ < a :=
    nhdsWithin_le_nhds ((c.tendsto' _ _ z).eventually_lt_const p)
  obtain ⟨δ, δ0 : 0 < δ, δ₁, δ₂, δ₃, δ₄, δ₅⟩ := (eventually_mem_nhdsWithin.and <| (tiny id one_pos).and <| (tiny (C * ·) one_half_pos).and <|
    (tiny (b * ·) one_pos).and <| (tiny (b * ·) w0).and <| tiny (fun δ => 2 * (1 + w) * (b * δ) + (b * δ) ^ 2 + δ * |E * μ + μ ^ 2| / 2) ε0).exists
  refine ⟨δ, δ0, δ₁.le, δ₃.le, δ₄.le, fun m m0 r (lt : m < r) => ?_⟩
  have r0 := lt.trans_le' m0
  let err (y : ℝ) := 2 * (r + m * w) * (b * δ * m) + (b * δ * m) ^ 2 + error d μ m 1 (r + m * w) (E * (y + m * (δ + y))) (L * y) δ
  have lim : err 0 < ε * r ^ 2 :=
    calc _ = 2 * (r + m * w) * (b * δ * m) + (b * δ * m) ^ 2 + m ^ 2 * δ * (E * μ + μ ^ 2) / 2 := by simp only [err, error]; ring
      _ ≤ 2 * (r + r * w) * (b * δ * r) + (b * δ * r) ^ 2 + r ^ 2 * δ * |E * μ + μ ^ 2| / 2 := by grw [le_abs_self (E * μ + μ ^ 2)]; gcongr
      _ < _ := by linarith only [mul_lt_mul_of_pos_right δ₅ (pow_pos r0 2)]
  filter_upwards [(((show Continuous err by simp only [err, error]; fun_prop).tendsto 0).comp tendsto_inv_atTop_zero).eventually_le_const lim,
    eventually_gt_atTop 0, eventually_ge_atTop (2 * C * (1 + m) / r)] with t lim t0 big
  refine ⟨by linarith only [(div_le_iff₀ r0).1 big, mul_le_mul_of_nonneg_left δ₂.le (mul_nonneg t0.le m0), mul_lt_mul_of_pos_left lt t0], fun x y k p q => ?_⟩
  refine lim.trans' (le_of_mul_le_mul_left ?_ (abs_pos.2 (pow_pos t0 2).ne'))
  rw [← abs_mul]
  convert (abs_sub _ _).trans (add_le_add p q) using 1
  · congr 1; simp only [loss]; field
  · simp only [Function.comp, err, error, abs_sq]; field

end SteinbergRankThree.Picard.Wild
