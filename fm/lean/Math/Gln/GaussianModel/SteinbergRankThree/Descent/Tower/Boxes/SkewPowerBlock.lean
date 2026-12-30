import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Boxes.BlockCriterion
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Boxes.ManyFunctions

namespace SteinbergRankThree.Descent.Tower.Boxes
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties Maass.Cut Filter Topology
variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)} {ε : ℝ}

variable (𝓕) in
structure Seed (a : Fin 2) (δ τ b M : ℝ) (m : ℕ) (G H : ∀ n, Sys (Ω n)) : Prop where
  rational : 𝓕.Rational G
  quot : ∀ᶠ n in 𝓕.𝒰, IsQuot (H n) (G n) ∧ (G n).rank ≤ (1 + δ / m) * (H n).rank
  upper : 𝓕.UpperLe H b
  size : ∃ C : ℝ, ∀ᶠ n in 𝓕.𝒰, (H n).size ≤ C * (H n).rank
  deg (i) : 𝓕.deg H i ≤ (Pi.single a 1 : Fin 2 → ℝ) i + δ
  tilt : 1 - δ ≤ 𝓕.tilt H a τ
  count (F y) : 𝓕.Box F y → (∀ i, δ * m ≤ y i) → M ≤ y a →
    ∀ᶠ T : 𝓕.Pad in 𝓕.late .univ, ∀ Λ, 0 ≤ Λ → 𝓕.hullIn (T.sys * F * G ^ m) T.κ Λ ≤ (1 + δ) * (y 0 * y 1)

theorem exists_isBlock (e : 0 < ε) : ∃ δ ∈ Set.Ioc (0 : ℝ) 1, ∀ τ ≥ 0, ∃ c > (0 : ℝ), ∀ b ≥ 1, ∃ m : ℕ, 0 < m ∧ m ≤ c * b ^ 2 ∧ ∀ M, ∃ C > 0,
    ∀ (I : Type) (Ω : I → Lin) [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] (𝓕 : Varieties Ω (Fin 2)) a G H, Seed 𝓕 a δ τ b M m G H →
      ∃ w t, RankTwoForms.Tails.IsBlock 𝓕 a ε C w t (G ^ m) (H ^ m) := by
  obtain ⟨η, n0, n1, ne⟩ : ∃ η > 0, η ≤ 1 / 2 ∧ 41 * η ≤ ε := ⟨min ε 1 / 41, by positivity, by linarith [min_le_right ε 1], by linarith [min_le_left ε 1]⟩
  obtain ⟨k, k0, thin⟩ := ((eventually_gt_atTop 0).and ((tendsto_natCast_atTop_atTop.const_mul_atTop e).eventually_ge_atTop 1)).exists
  obtain ⟨ξ, x0, wide⟩ := Degree.exists_small (b := 0) (fun ξ => max (ξ - η) (((1 + ξ) ^ 3 - 1) * k - η)) (by simpa)
  obtain ⟨θ, h0, many⟩ := le_dim_pow (c := η / 2 / k ^ 2) (by positivity)
  obtain ⟨δ, d0, small⟩ := Degree.exists_small (b := 0) (fun δ => max (Real.exp δ - (1 + ξ)) (max (4 * δ - θ) (δ * k - η))) (by simp [*])
  simp only [max_lt_iff, sub_neg] at small wide
  have d1 : δ ≤ 1 := by nlinarith [small.2.2, (Nat.one_le_cast (α := ℝ)).2 k0]
  refine ⟨δ, ⟨d0, d1⟩, fun τ τ0 => ?_⟩
  obtain ⟨s, many⟩ := eventually_atTop.1 (many τ τ0)
  refine ⟨k * (k / η + 1 + s), by positivity, fun b b1 => ?_⟩
  have b2 := one_le_pow₀ (n := 2) b1
  obtain ⟨t, st, lo, hi⟩ : ∃ t : ℕ, s ≤ t ∧ k / η * b ^ 2 ≤ t ∧ t ≤ (k / η + 1 + s) * b ^ 2 := by
    refine ⟨⌈k / η * b ^ 2⌉₊ + s, by simp, (Nat.le_ceil _).trans (by simp), ?_⟩
    push_cast; linear_combination (Nat.ceil_lt_add_one (a := k / η * b ^ 2) (by positivity)).le + (1 + s) * b2
  have t0 : 0 < t := (Nat.cast_pos (α := ℝ)).1 (lo.trans_lt' (by positivity))
  refine ⟨k * t, by positivity, by push_cast; linear_combination (k : ℝ) * hi, fun M => ⟨max (max M (k * t : ℕ)) (t / ξ), by positivity, ?_⟩⟩
  intro I Ω _ _ 𝓕 a G H h
  have r := h.upper.rational
  have tilt (i) : (Pi.single a 1 : Fin 2 → ℝ) i - δ ≤ 𝓕.tilt H i τ := by
    obtain rfl | n := eq_or_ne i a
    exacts [by simpa using h.tilt, (r.over.tilt_nonneg i τ0).trans' (by simp [n, d0.le])]
  have step : δ * (k * t : ℕ) ≤ η * t := by push_cast; linear_combination (t : ℝ) * small.2.2.le
  refine ⟨k * t, t, isBlock (h.rational.over.pow _) (h.quot.mono fun n q => ⟨RankTwoForms.Tails.Block.quot_pow q.1 _, ?_⟩) ((h.upper.spread.pow _).mono ?_)
    (fun F f => ?_) (fun i => ?_) ?_ (fun F y f l₁ l₂ => ?_) x0 wide.1.le n1 ne t0 (by push_cast; linear_combination (t : ℝ) * thin)
    (by rw [Nat.cast_mul, ← mul_assoc]; gcongr ?_ * _; exact wide.2) (by simp) ((div_le_iff₀' x0).1 (le_max_right ..))⟩
  · have := (G n).rank_nonneg; have := (H n).rank_nonneg
    simp only [Pi.pow_apply, Sys.rank_pow]
    grw [q.2, mul_pow, add_comm 1, Real.add_one_le_exp, ← Real.exp_nat_mul, mul_div_cancel₀ _ (by positivity), small.1]
  · push_cast; field_simp at lo ⊢; exact lo
  · have := many (k * t) (st.trans (Nat.le_mul_of_pos_left _ k0)) I Ω 𝓕 H F b t h.upper
      (fun i => (h.deg i).trans (by rw [Pi.single_apply]; split_ifs <;> linarith))
      (by rw [tail, Fin.sum_univ_two]; linarith [tilt 0, tilt 1, h.deg 0, h.deg 1]) f (mod_cast Nat.le_mul_of_pos_left _ k0)
    rw [deg_pow r, deg_pow r, ← mul_add]
    exact this.trans_eq (by push_cast; field_simp)
  · rw [deg_pow r, mul_comm, ← sub_mul, abs_mul, Nat.abs_cast]
    refine le_trans ?_ step
    gcongr
    exact abs_le.2 ⟨by linarith [tilt i, r.upper_le_sub i τ0, r.upper_nonneg i τ0], by linarith [h.deg i]⟩
  · obtain ⟨C, c⟩ := h.size
    refine ⟨C ^ (k * t), c.mono fun n c => ?_⟩
    simp only [Pi.pow_apply, Sys.rank_pow, Sys.size_pow, ← mul_pow]
    exact pow_le_pow_left₀ ((H n).rank_nonneg.trans (H n).rank_le_size) c _
  have t' : (0 : ℝ) ≤ t := t.cast_nonneg
  filter_upwards [h.count F y f (fun i => by nlinarith [l₁ i]) (by grw [← l₂, ← t']; simp)] with T c Λ l
  exact (c Λ l).trans (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp δ]) (mul_nonneg (f.even.nonneg 0) (f.even.nonneg 1)))

end SteinbergRankThree.Descent.Tower.Boxes
