import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.SharpLowerBound

namespace SteinbergRankThree.Picard.Modules.Numbers

open Filter Topology

variable {d : ℕ} {q W δ ε : ℝ} {F : ℕ → ℕ → ℝ}

theorem Single.nonneg_lead {a b c : ℝ} (h : ∀ s : ℕ, 0 ≤ a * s ^ 2 + b * s + c) : 0 ≤ a := by
  refine ge_of_tendsto ((Continuous.tendsto' (f := fun t => a + b * t + c * t ^ 2) (by fun_prop) 0 a (by simp)).comp tendsto_inv_atTop_nhds_zero_nat) ?_
  filter_upwards [eventually_gt_atTop 0] with s p
  exact (div_nonneg (h s) (sq_nonneg (s : ℝ))).trans_eq (by dsimp; field)

theorem Single.nonneg_slope {a b : ℝ} (h : ∀ s : ℕ, 0 ≤ a * s + b) : 0 ≤ a :=
  nonneg_lead (b := b) (c := 0) fun s => by linear_combination (s : ℝ) * h s

structure IsNearMinkowskiBound (d : ℕ) (q W δ : ℝ) (F : ℕ → ℕ → ℝ) : Prop where
  count : IsCount d q F
  upper (k) : F k k ≤ (k + W + δ) ^ 2
  lower {a b : ℕ} {r} : Deep d (a + 1) (b + 1) → 0 ≤ r → r ^ 2 ≤ square q a b → (r + 1 + W - δ) ^ 2 ≤ F (a + 1) (b + 1)

theorem square_comm (q a b) : square q a b = square q b a := by unfold square; ring

theorem IsNearMinkowskiBound.symm (h : IsNearMinkowskiBound d q W δ F) : IsNearMinkowskiBound d q W δ fun a b => F b a :=
  let ⟨c₀, c₁, c₂, σ, f⟩ := h.count
  ⟨⟨c₀, c₂, c₁, σ, fun a b m => by rw [square_comm]; linarith [f b a m.symm]⟩, h.upper, fun m z l => h.lower m.symm z (square_comm .. ▸ l)⟩

theorem IsNearMinkowskiBound.sub_le (h : IsNearMinkowskiBound d q W δ F) {m : ℕ} (l : 2 * d ≤ m) {r : ℝ} (z : 0 ≤ r) (e : r ^ 2 = (m + 1) ^ 2 + 4 * q) :
    F d (d + 1) - F (d + 1) d ≤ 2 * (m + 1 - r) * (W + 1) + 2 * (m + 1 + r) * δ ∧
      F d (d + 1) + F (d + 1) d ≤ 2 * ((d + 1 / 2 + W + δ) ^ 2 + q) := by
  obtain ⟨c₀, c₁, c₂, σ, f⟩ := h.count
  have hi (k) := (f k k (deep_self ..)).ge.trans (h.upper k)
  have lo (k : ℕ) := (h.lower (deep_self d (k + 1)) k.cast_nonneg (by simp [square])).trans (f _ _ (deep_self ..)).le
  have deep (s) : Deep d (s * (m + 2) + 1) (s * m + 1) := by constructor <;> nlinarith
  have far (s : ℕ) := (h.lower (deep s) (mul_nonneg s.cast_nonneg z)
    (by unfold square; push_cast; linear_combination (s : ℝ) ^ 2 * e)).trans (f _ _ (deep s)).le
  rw [f _ _ (deep_near d), f _ _ (deep_near d).symm]
  push_cast [square] at hi lo far ⊢
  obtain rfl : σ = 1 := le_antisymm
    (sub_nonneg.1 (Single.nonneg_lead (b := 2 * (W + δ) - c₁ - c₂) (c := (W + δ) ^ 2 - c₀) fun k => by linarith [hi k]))
    (sub_nonneg.1 (Single.nonneg_lead (b := c₁ + c₂ + 2 * σ - 2 * (1 + W - δ)) (c := c₀ + c₁ + c₂ + σ - (1 + W - δ) ^ 2) fun k => by linarith [lo k]))
  have a := Single.nonneg_slope (a := 2 * (W + δ) - c₁ - c₂) (b := (W + δ) ^ 2 - c₀) fun k => by linarith [hi k]
  have b := Single.nonneg_slope (a := c₁ * (m + 2) + c₂ * m + 2 * (m + 1) - 2 * r * (1 + W - δ)) (b := c₀ + c₁ + c₂ + 1 - (1 + W - δ) ^ 2)
    fun s => by linear_combination far s - (s : ℝ) ^ 2 * e
  exact ⟨by linear_combination b + (m + 1 : ℝ) * a, by linarith [hi d]⟩

theorem eventually_pinched (d q W) (e : 0 < ε) : ∀ᶠ δ in 𝓝 0, ∀ F, IsNearMinkowskiBound d q W δ F →
    |F (d + 1) d - F d (d + 1)| ≤ ε ∧ F (d + 1) d ≤ (d + 1 / 2 + W) ^ 2 + q + ε := by
  obtain ⟨θ, θ0, small⟩ := exists_pos_mul_lt e (2 * |W + 1|)
  have top := tendsto_natCast_atTop_atTop (R := ℝ)
  obtain ⟨m, l, big, huge⟩ := ((eventually_ge_atTop (2 * d)).and ((top.eventually_ge_atTop (-(4 * q))).and
    ((top.const_mul_atTop θ0).eventually_ge_atTop |4 * q|))).exists
  have m0 := m.cast_nonneg (α := ℝ)
  obtain ⟨r, z, eq⟩ : ∃ r ≥ (0 : ℝ), r ^ 2 = (m + 1) ^ 2 + 4 * q := ⟨_, Real.sqrt_nonneg _, Real.sq_sqrt (by nlinarith)⟩
  have near : |m + 1 - r| ≤ θ := le_of_mul_le_mul_right (a := m + 1 + r) (by
    have : |m + 1 - r| * |m + 1 + r| = |4 * q| := by rw [← abs_mul, ← abs_neg]; congr 1; linarith
    rw [abs_of_nonneg (a := m + 1 + r) (by positivity)] at this
    linarith [mul_nonneg θ0.le z]) (by positivity)
  have lt : 2 * (m + 1 - r) * (W + 1) < ε := by
    have := le_abs_self ((m + 1 - r) * (W + 1))
    grw [abs_mul, near] at this; linarith
  filter_upwards [(Continuous.tendsto (f := fun δ => 2 * (m + 1 - r) * (W + 1) + 2 * (m + 1 + r) * δ) (by fun_prop) 0).eventually_le_const (u := ε) (by simpa),
    (Continuous.tendsto' (f := fun δ => (d + 1 / 2 + W + δ) ^ 2) (by fun_prop) 0 _ (by rw [add_zero])).eventually_le_const
      (lt_add_of_pos_right _ (half_pos e))] with δ a b F h
  have ⟨x, y⟩ := h.sub_le l z eq
  have := (h.symm.sub_le l z eq).1
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩

end SteinbergRankThree.Picard.Modules.Numbers
