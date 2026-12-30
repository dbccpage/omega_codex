import Mathlib

namespace SteinbergRankThree.Picard.Modules.Numbers

def Deep (d a b : ℕ) : Prop := d * a ≤ (d + 1) * b ∧ d * b ≤ (d + 1) * a

noncomputable def square (q a b : ℝ) : ℝ := ((a + b) / 2) ^ 2 + (a - b) ^ 2 * q

def IsCount (d : ℕ) (q : ℝ) (F : ℕ → ℕ → ℝ) : Prop := ∃ c₀ c₁ c₂ σ : ℝ, ∀ a b, Deep d a b → F a b = c₀ + c₁ * a + c₂ * b + σ * square q a b

variable {d a b : ℕ} {q : ℝ} {F : ℕ → ℕ → ℝ}

theorem Deep.symm (h : Deep d a b) : Deep d b a := And.symm h

theorem deep_self (d k) : Deep d k k := by constructor <;> nlinarith

theorem deep_far (d s) : Deep d (s * (d + 1)) (s * d) := by constructor <;> nlinarith [Nat.zero_le (s * d)]

theorem deep_near (d) : Deep d (d + 1) d := by simpa using deep_far d 1

theorem IsCount.odd (h : IsCount d q F) (s : ℕ) : F (s * (d + 1)) (s * d) - F (s * d) (s * (d + 1)) = s * (F (d + 1) d - F d (d + 1)) := by
  obtain ⟨_, _, _, _, h⟩ := h
  rw [h _ _ (deep_far d s), h _ _ (deep_far d s).symm, h _ _ (deep_near d), h _ _ (deep_near d).symm]
  unfold square; push_cast; ring

theorem IsCount.even (h : IsCount d q F) (m : ℕ) : letI D (j) := F (j * (m * (2 * d + 1))) (j * (m * (2 * d + 1)))
    F (2 * m * (d + 1)) (2 * m * d) + F (2 * m * d) (2 * m * (d + 1)) = 2 * D 1 + 4 * q / (2 * d + 1) ^ 2 * (D 1 - 2 * D 2 + D 3) := by
  obtain ⟨_, _, _, _, h⟩ := h
  simp only [h _ _ (deep_far d _), h _ _ (deep_far d _).symm, h _ _ (deep_self d _), square]
  push_cast; field_simp; ring

theorem abs_even_le {x y z ρ e : ℝ} (a : |x| ≤ e) (b : |y| ≤ e) (c : |z| ≤ e) : |2 * x + ρ * (x - 2 * y + z)| ≤ (2 + 4 * |ρ|) * e := by
  have : |x - 2 * y + z| ≤ 4 * e := by rw [abs_le] at *; constructor <;> linarith
  grw [abs_add_le, abs_mul, abs_mul, a, this, abs_two]; linarith

theorem exists_range (d : ℕ) (p : 0 < d) (q q' W : ℝ) {ε : ℝ} (e : 0 < ε) : ∃ M : ℕ, ∀ (A B : ℝ) (Φ : ℕ → ℕ → ℕ → ℕ → ℝ), 0 ≤ A →
    (∀ a b, Deep d a b → IsCount d q' (Φ a b) ∧ IsCount d q (Φ · · a b)) →
    (∀ a ∈ Set.Icc 2 M, ∀ b ∈ Set.Icc 2 M, ∀ a' ≤ M, ∀ b' ≤ M, Deep d a b → Deep d a' b' →
      A * (((a + b + a' + b') / 2 - 2) ^ 2 + (a - b) ^ 2 * q + (a' - b') ^ 2 * q' - 1) + 2 * (a - b) * (a' - b') * B ≤ Φ a b a' b') →
    (∀ k ≤ M, ∀ k' ≤ M, Φ k k k' k' ≤ A * (k + k' + W) ^ 2) →
      |Φ (d + 1) d (d + 1) d - Φ (d + 1) d d (d + 1) - Φ d (d + 1) (d + 1) d + Φ d (d + 1) d (d + 1) - 8 * B| ≤ ε * A := by
  obtain ⟨ρ, r⟩ : ∃ ρ, ρ = 4 * q / (2 * d + 1) ^ 2 := ⟨_, rfl⟩
  obtain ⟨ρ', r'⟩ : ∃ ρ, ρ = 4 * q' / (2 * d + 1) ^ 2 := ⟨_, rfl⟩
  obtain ⟨C, c⟩ : ∃ C, C = 24 + 12 * |W| + W ^ 2 := ⟨_, rfl⟩
  obtain ⟨m, big⟩ := exists_nat_gt (((2 + 4 * |ρ|) * (2 + 4 * |ρ'|) + 4) * C * (2 * d + 1) / (4 * ε))
  have m0 : 0 < m := Nat.cast_pos.1 (big.trans_le' (by rw [c]; positivity))
  obtain ⟨K, k⟩ : ∃ K, K = m * (2 * d + 1) := ⟨_, rfl⟩
  have k3 : 3 ≤ K := by nlinarith
  have kr : (3 : ℝ) ≤ K := mod_cast k3
  refine ⟨3 * K, fun A B Φ z count lo hi => ?_⟩
  have c0 : 24 ≤ C := by nlinarith [abs_nonneg W]
  have diag (i j : ℕ) (x : 1 ≤ i ∧ i ≤ 3 ∧ 1 ≤ j ∧ j ≤ 3) : |Φ (i * K) (i * K) (j * K) (j * K) - A * (((i + j : ℕ) : ℝ) * K) ^ 2| ≤ A * (C * K) := by
    have u : i * K ∈ Set.Icc 2 (3 * K) := by constructor <;> nlinarith only [x, k3]
    have w : j * K ≤ 3 * K := by nlinarith only [x, k3]
    have l := lo _ u _ u _ w _ w (deep_self ..) (deep_self ..)
    have h := hi _ u.2 _ w
    obtain ⟨n, s⟩ : ∃ n : ℝ, n = (i + j) * K := ⟨_, rfl⟩
    have n0 : 0 ≤ n := by rw [s]; positivity
    have n1 : n ≤ 6 * K := by rw [s]; gcongr; norm_cast; omega
    have a : A * (n ^ 2 - C * K) ≤ A * ((n - 2) ^ 2 - 1) := by gcongr A * ?_; nlinarith only [n1, c0, kr]
    have b : A * (n + W) ^ 2 ≤ A * (n ^ 2 + C * K) := by
      gcongr A * ?_; rw [c]; nlinarith only [n0, n1, kr, le_abs_self W, abs_nonneg W, sq_nonneg W]
    subst s; push_cast at l h ⊢
    exact abs_le.2 ⟨by linarith only [a, l], by linarith only [b, h]⟩
  have row (i : ℕ) (x : 1 ≤ i ∧ i ≤ 3) := abs_even_le (ρ := ρ') (diag i 1 (by omega)) (diag i 2 (by omega)) (diag i 3 (by omega))
  have all := (le_abs_self _).trans (abs_even_le (ρ := ρ) (row 1 (by simp)) (row 2 (by simp)) (row 3 (by simp)))
  have f := deep_far d (2 * m)
  have x : 2 * m * (d + 1) ∈ Set.Icc 2 (3 * K) := by constructor <;> nlinarith only [k, m0, p]
  have y : 2 * m * d ∈ Set.Icc 2 (3 * K) := by constructor <;> nlinarith only [k, m0, p]
  have l₁ := lo _ x _ y _ x.2 _ y.2 f f; have l₂ := lo _ x _ y _ y.2 _ x.2 f f.symm
  have l₃ := lo _ y _ x _ x.2 _ y.2 f.symm f; have l₄ := lo _ y _ x _ y.2 _ x.2 f.symm f.symm
  have e₁ := (count _ _ f).1.even m; have e₂ := (count _ _ f.symm).1.even m
  have e₃ (j) := (count _ _ (deep_self d (j * K))).2.even m
  simp only [← k, ← r, ← r'] at e₁ e₂ e₃
  have o₁ := (count _ _ f).1.odd (2 * m); have o₂ := (count _ _ f.symm).1.odd (2 * m)
  have o₃ := (count _ _ (deep_near d)).2.odd (2 * m); have o₄ := (count _ _ (deep_near d).symm).2.odd (2 * m)
  generalize Φ (2 * m * (d + 1)) (2 * m * d) (2 * m * (d + 1)) (2 * m * d) = f₁, Φ (2 * m * (d + 1)) (2 * m * d) (2 * m * d) (2 * m * (d + 1)) = f₂,
    Φ (2 * m * d) (2 * m * (d + 1)) (2 * m * (d + 1)) (2 * m * d) = f₃, Φ (2 * m * d) (2 * m * (d + 1)) (2 * m * d) (2 * m * (d + 1)) = f₄
    at l₁ l₂ l₃ l₄ e₁ e₂ o₁ o₂
  push_cast at l₁ l₂ l₃ l₄ o₁ o₂ o₃ o₄ all
  have sum : f₁ + f₂ + f₃ + f₄ ≤ 4 * A * K ^ 2 * (4 + ρ + ρ') + (2 + 4 * |ρ|) * ((2 + 4 * |ρ'|) * (A * (C * K))) := by
    linear_combination all + e₁ + e₂ + (2 + ρ') * e₃ 1 - 2 * ρ' * e₃ 2 + ρ' * e₃ 3
  obtain ⟨X, s⟩ : ∃ X, X = Φ (d + 1) d (d + 1) d - Φ (d + 1) d d (d + 1) - Φ d (d + 1) (d + 1) d + Φ d (d + 1) d (d + 1) := ⟨_, rfl⟩
  have odd : f₁ - f₂ - f₃ + f₄ = 4 * m ^ 2 * X := by rw [s]; linear_combination o₁ - o₂ + 2 * m * o₃ - 2 * m * o₄
  rw [div_lt_iff₀ (by positivity)] at big
  replace big := mul_le_mul_of_nonneg_left big.le (show 0 ≤ A * m by positivity)
  have slack : A * (8 * K - 3) ≤ A * (C * K) := by gcongr A * ?_; nlinarith only [c0, kr]
  obtain rfl : q = ρ * (2 * d + 1) ^ 2 / 4 := by rw [r]; field_simp
  obtain rfl : q' = ρ' * (2 * d + 1) ^ 2 / 4 := by rw [r']; field_simp
  subst k; push_cast at sum slack
  rw [← s, abs_le]
  constructor <;> refine le_of_mul_le_mul_left (a := 4 * (m : ℝ) ^ 2) ?_ (by positivity) <;> linarith only [l₁, l₂, l₃, l₄, sum, odd, big, slack]

end SteinbergRankThree.Picard.Modules.Numbers
