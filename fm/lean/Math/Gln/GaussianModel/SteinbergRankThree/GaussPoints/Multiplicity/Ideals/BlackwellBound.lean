import Mathlib.Analysis.SpecificLimits.Basic

namespace SteinbergRankThree.Gauss
open Filter Topology Set

structure Greedy (Q : ℕ → ℕ → ℝ → ℝ) (g : ℝ → ℝ) : Prop where
  le_one (j t) : Q 0 j t ≤ 1
  le_one' (n t) : Q n 0 t ≤ 1
  zero (n) {t} : 0 ≤ t → Q n 0 t ≤ 0
  mono : Monotone g
  step {n j t u κ θ} : Q n (j + 1) t ≤ u → (∀ s ∈ Icc 0 θ, Q n j (t - s) ≤ u - κ * (θ - s)) → Q (n + 1) (j + 1) t ≤ u - κ * g θ

namespace Greedy
variable {Q : ℕ → ℕ → ℝ → ℝ} {g : ℝ → ℝ} {r r' c c' H D : ℝ}

theorem le (h : Greedy Q g) (c0 : 0 ≤ c) (H0 : 0 < H) (D0 : 0 < D) (low : ∀ θ ∈ Icc 0 H, θ * r - c ≤ g θ) (top : H * r ≤ g H) (n j : ℕ) {t α β : ℝ}
    (a : j - n * r + D ≤ α) (b : n * c - t + D ≤ β) : Q n j t ≤ (α ^ 2 + β ^ 2 + n * (r ^ 2 + (r - 1) ^ 2 + c ^ 2 + H ^ 2)) / D ^ 2 := by
  set C := r ^ 2 + (r - 1) ^ 2 + c ^ 2 + H ^ 2 with hC
  induction n generalizing j t α β with
  | zero =>
    have : D ≤ α := by push_cast at a; linarith [j.cast_nonneg (α := ℝ)]
    refine (h.le_one ..).trans ((one_le_div (by positivity)).2 ?_); push_cast; nlinarith [sq_nonneg β]
  | succ n ih =>
    obtain _ | j := j
    · obtain p | p := le_total 0 t
      · exact (h.zero _ p).trans (by positivity)
      have : D ≤ β := by linarith [mul_nonneg (n + 1).cast_nonneg c0]
      refine (h.le_one' ..).trans ((one_le_div (by positivity)).2 ?_)
      nlinarith [sq_nonneg α, show 0 ≤ (n + 1 : ℕ) * C by positivity]
    wlog p : 0 ≤ α ∧ 0 ≤ β generalizing α β
    · have sq (x : ℝ) : max x 0 ^ 2 ≤ x ^ 2 := by obtain p | p := le_total 0 x <;> simp [p, sq_nonneg]
      refine (this (α := max α 0) (β := max β 0) (le_max_of_le_left ‹_›) (le_max_of_le_left ‹_›) (by simp)).trans ?_
      grw [sq α, sq β]
    obtain ⟨α0, β0⟩ := p
    push_cast at a b ⊢
    obtain ⟨κ, θ, l, gain, price⟩ : ∃ κ θ, θ ≤ H ∧ α * r - β * c ≤ κ * g θ ∧ ∀ s ≥ 0, κ * (θ - s) ≤ α - β * s := by
      obtain p | p := lt_or_ge α (β * H)
      · have : 0 < β := by nlinarith
        obtain ⟨θ, rfl⟩ : ∃ θ, α = β * θ := ⟨α / β, by field_simp⟩
        have l : θ ≤ H := by nlinarith
        exact ⟨β, θ, l, by nlinarith [low θ ⟨by nlinarith, l⟩], fun s _ => by linarith⟩
      · obtain ⟨κ, rfl⟩ : ∃ κ, α = κ * H := ⟨α / H, by field_simp⟩
        have l : β ≤ κ := by nlinarith
        exact ⟨κ, H, le_rfl, by nlinarith [mul_le_mul_of_nonneg_left top (β0.trans l)], fun s _ => by nlinarith⟩
    refine (h.step (u := (α ^ 2 + β ^ 2 + 2 * (α * r - β * c) + (n + 1) * C) / D ^ 2) (κ := 2 * κ / D ^ 2) (θ := θ) ?_ fun s m => ?_).trans ?_
    · refine (ih _ (α := α + r) (β := β - c) (by push_cast; linarith) (by linarith)).trans ?_
      gcongr ?_ / _; linarith [sq_nonneg (r - 1), sq_nonneg H]
    · refine (ih _ (α := α + r - 1) (β := β - c + s) (by linarith) (by linarith)).trans ?_
      rw [div_mul_eq_mul_div, ← sub_div]; gcongr ?_ / _
      linarith [sq_nonneg r, price s m.1, mul_nonneg c0 m.1, pow_le_pow_left₀ m.1 (m.2.trans l) 2]
    · rw [div_mul_eq_mul_div, ← sub_div]; gcongr ?_ / _; linarith

variable {ι : Type*} {𝓕 : Filter ι} {Q : ι → ℕ → ℕ → ℝ → ℝ} {g : ι → ℝ → ℝ} {ρ ε : ℝ}

theorem eventually_low (m : ∀ i, Monotone (g i)) (r0 : 0 < r) (lt : c < c') (h : ∀ θ ≥ 0, ∀ᶠ i in 𝓕, θ * r - c ≤ g i θ) (H) :
    ∀ᶠ i in 𝓕, ∀ θ ∈ Icc 0 H, θ * r - c' ≤ g i θ := by
  obtain ⟨δ, δ0, e⟩ := exists_pos_mul_lt (sub_pos.2 lt) r
  filter_upwards [(Finset.Iic ⌊H / δ⌋₊).eventually_all.2 fun k _ => h (k * δ) (by positivity)] with i h θ ⟨p, q⟩
  have a := (le_div_iff₀ δ0).1 (Nat.floor_le (div_nonneg p δ0.le))
  have b := (div_lt_iff₀ δ0).1 (Nat.lt_floor_add_one (θ / δ))
  nlinarith [m i a, h ⌊θ / δ⌋₊ (Finset.mem_Iic.2 (by gcongr))]

theorem eventually_lt (h : ∀ i, Greedy (Q i) (g i)) (ρ0 : 0 < ρ) (c0 : 0 ≤ c') (hr : r < ρ * r') (hc : ρ * c' < c)
    (low : ∀ θ ≥ 0, ∀ᶠ i in 𝓕, θ * r' - c' ≤ g i θ) (e : 0 < ε) : ∀ᶠ p : ℝ × ι in atTop ×ˢ 𝓕, Q p.2 ⌊p.1 * ρ⌋₊ ⌈p.1 * r⌉₊ (p.1 * c) < ε := by
  obtain r0 | r0 := le_or_gt r 0
  · filter_upwards [(eventually_ge_atTop 0).prod_inl _] with p z
    rw [Nat.ceil_eq_zero.2 (by nlinarith)]; exact ((h _).zero _ (mul_nonneg z (by nlinarith))).trans_lt e
  obtain ⟨r₁, a, a'⟩ := exists_between ((div_lt_iff₀' ρ0).2 hr)
  obtain ⟨c₁, b', b⟩ := exists_between ((lt_div_iff₀' ρ0).2 hc)
  have r1 : 0 < r₁ := (div_pos r0 ρ0).trans a
  have c1 := c0.trans b'.le
  rw [div_lt_iff₀' ρ0] at a; rw [lt_div_iff₀' ρ0] at b
  obtain ⟨H, big, H0⟩ := ((tendsto_id.atTop_mul_const (sub_pos.2 a')).eventually_ge_atTop c' |>.and (eventually_gt_atTop 0)).exists
  obtain ⟨δ, δ0, d⟩ := exists_between (lt_min (sub_pos.2 a) (sub_pos.2 b))
  obtain ⟨d, d'⟩ := lt_min_iff.1 d
  filter_upwards [(eventually_gt_atTop 0).prod_inl _, ((tendsto_id.atTop_mul_const (sub_pos.2 d)).eventually_ge_atTop (1 + r₁)).prod_inl _,
    ((tendsto_id.const_div_atTop (ρ * (r₁ ^ 2 + (r₁ - 1) ^ 2 + c₁ ^ 2 + H ^ 2) / δ ^ 2)).eventually_lt_const e).prod_inl _,
    (eventually_low (fun i => (h i).mono) (r1.trans a') b' low H).prod_inr _, (low H H0.le).prod_inr _] with ⟨s, i⟩ s0 large small low top
  dsimp only [id] at *
  have f := Nat.floor_le (mul_pos s0 ρ0).le
  refine ((h i).le (r := r₁) (α := 0) (β := 0) c1 H0 (mul_pos s0 δ0) (fun θ m => by nlinarith [low θ m, m.1]) (by linarith) _ _ ?_ ?_).trans_lt
    (lt_of_le_of_lt ?_ small)
  · linarith [Nat.ceil_lt_add_one (mul_pos s0 r0).le, mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (s * ρ)) r1]
  · linarith [mul_le_mul_of_nonneg_right f c1, mul_lt_mul_of_pos_left d' s0]
  · grw [f]; apply le_of_eq; field_simp; ring

end Greedy
end SteinbergRankThree.Gauss
