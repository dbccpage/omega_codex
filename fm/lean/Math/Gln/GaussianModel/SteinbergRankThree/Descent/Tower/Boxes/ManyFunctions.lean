import Gln.GaussianModel.RankTwo.TameSystems.Limit.UniformConvergence

namespace SteinbergRankThree.Descent.Tower.Boxes
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties Maass.Cut Filter Topology
variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)} {X F : ∀ n, Sys (Ω n)}
  {Y : ∀ n, (Ω n).Sub Unit} {c δ τ p : ℝ}

theorem exists_tame (y : 𝓕.Subsheaf Y) (half : 𝓕.corank Y = 1 / 4) (d0 : 0 < δ) (d1 : δ ≤ 1 / 8) (t0 : 0 ≤ τ) (p1 : 1 ≤ p) (big : 4 * τ ≤ p)
    (deg : 𝓕.dot 𝓕.rulings (𝓕.cls (quot Y)) ≤ 4) (tail : 𝓕.tail (quot Y) τ ≤ 2 * δ) :
    ∃ Z, 𝓕.NormLe Z √(16 * heightsConst * p) ∧ (∀ᶠ n in 𝓕.𝒰, Sys.Covers (𝓕.const n) (9 * δ / p) (quot Y n) (Z n)) ∧
      𝓕.deg Z 0 + 𝓕.deg Z 1 ∈ Set.Icc (𝓕.dot 𝓕.rulings (𝓕.cls (quot Y)) - 38 * δ) 8 := by
  have := heightsConst_pos
  obtain ⟨Z, z⟩ := 𝓕.exists_tames (τ := p) (by positivity) Y
  have H : 𝓕.dot 𝓕.rulings (𝓕.chern Y) ≤ 1 := by simp only [chern, half, map_smul, smul_eq_mul]; linarith
  have s : 𝓕.slack 𝓕.rulings Y (p / 2) ≤ δ / 2 := ((Move.slack_anti (by positivity) (by linarith)).trans
    (y.slack_le_tail t0)).trans (by rw [half]; linarith)
  have s0 := Move.slack_nonneg y z.nonneg
  have g0 := gap_nonneg (𝓕 := 𝓕) Z Y
  have g' := z.gap_le (σ := p / 2) (by positivity)
  have g : p * 𝓕.gap Z Y ≤ δ := by linarith
  have ⟨lo, hi⟩ := abs_le.1 ((abs_corank_sub_le Z Y).trans ((le_mul_of_one_le_left g0 p1).trans g))
  have pos : 0 < 𝓕.corank Z := by linarith
  have D0 := (Nef.cls (𝓕 := 𝓕) (quot Z)).total_nonneg
  have D : 𝓕.dot 𝓕.rulings (𝓕.cls (quot Z)) ≤ 8 := by
    have := (z.ht_le y).trans H
    simp only [chern, map_smul, smul_eq_mul] at this
    nlinarith [mul_nonneg z.nonneg g0]
  refine ⟨_, z.subsheaf.normLe_of_slack pos (z.squaresLe y) (by positivity) ?_, covers_quot y.field z.subsheaf.field pos (by positivity) ?_, ?_⟩
  · rw [Real.sq_sqrt (by positivity)]
    calc _ ≤ heightsConst * (2 * p * 1) := by gcongr
      _ = 1 / 8 * (16 * heightsConst * p) := by ring
      _ ≤ _ := by gcongr; linarith
  · rw [half, gap_comm, div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]; linarith
  rw [← dot_rulings_cls (z.subsheaf.rational pos)]
  have e := z.eq
  simp only [slack, chern, half, map_smul, smul_eq_mul] at e s g' hi
  exact ⟨by linarith [mul_le_mul_of_nonneg_right hi D0, mul_le_mul_of_nonneg_left D d0.le], D⟩

theorem le_dim_pow (c0 : 0 < c) : ∃ δ > 0, ∀ τ ≥ 0, ∀ᶠ m : ℕ in atTop,
    ∀ (I : Type) (Ω : I → Lin) [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] (𝓕 : Varieties Ω (Fin 2)) X F (b t : ℝ), 𝓕.UpperLe X b → (∀ i, 𝓕.deg X i ≤ 2) →
      𝓕.tail X τ ≤ δ → 𝓕.Box F (fun _ => t) → t ≤ m → t ^ 2 + t * (m * (𝓕.deg X 0 + 𝓕.deg X 1)) ≤ 𝓕.dim (F * X ^ m) + c * m ^ 2 := by
  have := heightsConst_pos
  obtain ⟨κ, k0, small⟩ := Degree.exists_small (b := 0) (fun κ => max (κ ^ 2 - 1 / 8) (24 * heightsConst * κ + 3240 * κ + 38 * κ ^ 2 - c)) (by simpa)
  simp only [max_lt_iff, sub_neg] at small
  have d0 := pow_pos k0 2
  refine ⟨_, d0, fun τ t0 => ?_⟩
  obtain ⟨τ', t1, sub⟩ := exists_subsheaf 2 t0 d0
  have price := tendsto_natCast_atTop_atTop.const_mul_atTop k0
  filter_upwards [eventually_gt_atTop 0, price.eventually_ge_atTop 1, price.eventually_ge_atTop (4 * τ')] with m m0 one big I Ω _ _ 𝓕 X F b t x deg tail f le
  obtain ⟨Y, y, half, cov, same, tail'⟩ := sub I Ω 𝓕 X 1 one_pos x.rational (by simpa using deg)
  have eq : 𝓕.dot 𝓕.rulings (𝓕.cls (quot Y)) = 𝓕.deg X 0 + 𝓕.deg X 1 := by rw [dot_eq_of_length same, dot_rulings_cls x.rational]
  simp only [mul_one] at tail'
  obtain ⟨Z, z, cov', lo, hi⟩ := exists_tame y half d0 small.1.le t1 one big (by linarith [deg 0, deg 1]) (by linarith)
  have t0 : 0 ≤ t := f.even.nonneg 0
  have h₁ := (z.lowerLe.pow m).le_dim_box (z.upperLe.pow m) f
  have h₂ := (f.even.spread.mul (z.upperLe.spread.pow m)).dim_le_hull (r := 18 * m) fun i => by
    have : 𝓕.deg Z i ≤ 8 := by fin_cases i <;> simp <;> linarith [deg_nonneg (𝓕 := 𝓕) Z 0, deg_nonneg (𝓕 := 𝓕) Z 1]
    grw [deg_mul f.even.rational (z.rational.pow m), deg_pow z.rational, f.even.deg_eq, this]; linarith
  have h₃ := Growth.hull_le_of_covers (X := X ^ m) (Y := Z ^ m) (ε := 10 * κ) (Λ := (18 * m) ^ 2) (by
    filter_upwards [cov (κ / m) (by positivity), cov', x.rational.over, z.rational.over] with n a b c d
    exact ((a.trans b).pow c d _).mono (le_of_eq (by field_simp; ring))) (x.rational.over.pow _) (z.rational.over.pow _) f.even.over (by positivity)
  have h₄ := (f.even.normLe.upperLe.mul (x.pow m)).hull_le_dim (sq_nonneg (18 * m : ℝ))
  simp (disch := positivity) only [mul_pow √_, Real.sq_sqrt, deg_pow z.rational, mul_comm _ F, eq] at h₁ h₂ h₃ lo
  linear_combination h₁ + h₂ + h₃ + h₄ + t * m * lo + m ^ 2 * small.2.le + 38 * κ ^ 2 * m * le

end SteinbergRankThree.Descent.Tower.Boxes
