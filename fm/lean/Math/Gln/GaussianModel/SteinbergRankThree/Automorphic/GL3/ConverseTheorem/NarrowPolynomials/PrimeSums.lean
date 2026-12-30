import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.NarrowPolynomials.Defs

noncomputable section
namespace AutomorphicGLn.Converse
open AutomorphicGLn.Statement MvPolynomial Filter Finset Real

variable {k : Type} [Field k] [NumberField k] {F : Forms k} {K : ℕ} {ex : Finset ℕ} {B Y x ξ A : ℝ}
  {U : F.Form → ℝ → Power k → ℂ} {u : Power k → ℂ} {τ τ' : F.Form} {S : Finset F.Form}

theorem bin_width_le (K : ℕ) : 1 / (4 * K : ℝ) ≤ 1 / 4 := by
  rcases K.eq_zero_or_pos with rfl | h
  · simp
  · gcongr; norm_cast; omega

theorem deg_mem_of_mem_bin {n : Power k} (h : n ∈ bin k K ex x) : deg n ∈ Set.Icc x (x + 1 / (4 * K)) :=
  Set.Ico_subset_Icc_self (mem_bin.1 h).1

theorem HasMeanSquares.len_le (h : HasMeanSquares F) (K : ℕ) : ∃ A ≥ (1 : ℝ), ∀ᶠ Y in atTop, ∀ ex, ∀ x ≥ log Y,
    ∀ τ ∈ F.small K Y, len (bin k K ex x) (shift (F.seq τ) (1 / 2)) ≤ A := by
  obtain ⟨A, h⟩ := h K
  refine ⟨max 1 √(j₀ K * exp 2 * (2 * |A|)), le_max_left _ _, ?_⟩
  filter_upwards [h, tendsto_log_atTop.eventually_ge_atTop 1] with Y h hY ex x hx τ hτ
  have x1 : 1 ≤ x := hY.trans hx
  have h := h τ hτ (1 / x) ⟨by positivity, by bound⟩ (bin k K ex x)
  refine le_max_of_le_right (sqrt_le_sqrt (le_of_mul_le_mul_right ?_ (one_pos.trans_le x1)))
  have e : A * (1 / (1 / x) + log Y) ≤ 2 * |A| * x := by
    rw [one_div_one_div]; nlinarith [le_abs_self A, abs_nonneg A]
  grw [mul_assoc _ _ x, ← e, ← h, sum_mul, mul_sum]
  refine sum_le_sum fun n hn => ?_
  obtain ⟨⟨a, b⟩, -, c⟩ := mem_bin.1 hn
  have l0 := log_natCast_nonneg (ResidueFieldSize n.1)
  have e1 : x ≤ j₀ K * log (ResidueFieldSize n.1) := by grw [a, deg_eq, c]
  have e2 : exp (-(1 / 2) * deg n) ^ 2 ≤ exp 2 * exp (-(1 + 1 / x) * deg n) := by
    have : deg n / x ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith [bin_width_le K]
    rw [sq, ← exp_add, ← exp_add, exp_le_exp]; linear_combination this
  grw [norm_shift, show (1 / 2 : ℂ).re = 1 / 2 by simp, mul_pow, e2]
  exact (mul_le_mul_of_nonneg_left e1 (by positivity)).trans_eq (by ring)

theorem IsOrthogonal.mono {Y' : ℝ} (h : IsOrthogonal F K ex Y x u) (le : Y' ≤ Y) : IsOrthogonal F K ex Y' x u :=
  fun τ hτ φ hφ => h τ ⟨hτ.1, hτ.2.1, hτ.2.2.trans le⟩ φ (hφ.trans le)

theorem eval_perp (I : Finset (Power k)) (a : Power k → ℂ) : eval a (lin I (perp F S I U u)) =
    eval a (lin I u) - ∑ τ ∈ S, ∑ n ∈ I, u n * shift (F.seq τ) (1 / 2) n * eval a (lin I (U τ (deg n))) := by
  simp only [eval_lin, perp, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_mul, sum_sub_distrib,
    sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]; congr 1; exact sum_congr rfl fun _ _ => sum_comm

theorem IsDual.isOrthogonal_perp (h : IsDual F K ex B Y x U) (hS : ∀ τ, τ ∈ S ↔ τ ∈ F.small K Y) (u : Power k → ℂ) :
    IsOrthogonal F K ex Y x (perp F S (bin k K ex x) U u) := by
  intro τ hτ φ hφ
  have := eval_perp (S := S) (U := U) (u := u) (bin k K ex x) fun n => shift (F.seq τ) (1 / 2) n * φ.eval (deg n : ℂ)
  simp only [eval_lin, ← mul_assoc] at this
  rw [this, sub_eq_zero, sum_comm]
  refine sum_congr rfl fun n hn => ?_
  rw [sum_congr rfl fun σ hσ => by rw [h.moments σ ((hS σ).1 hσ) _ (deg_mem_of_mem_bin hn) τ hτ φ hφ]]
  classical simp [hS, hτ]

theorem sum_perp_le {I : Finset (Power k)} {f : F.Form → Power k → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hA : ∀ τ ∈ S, len I (shift (F.seq τ) (1 / 2)) ≤ A) (hf : ∀ τ ∈ S, ∀ n ∈ I, f τ n ≤ T) :
    ∑ τ ∈ S, ∑ n ∈ I, ‖u n * shift (F.seq τ) (1 / 2) n‖ * f τ n ≤ #S * A * T * len I u := by
  have := len_nonneg I u
  refine (sum_le_card_nsmul _ _ (len I u * A * T) fun τ hτ => ?_).trans_eq (by rw [nsmul_eq_mul]; ring)
  grw [← hA τ hτ, ← sum_norm_mul_le_len, sum_mul]
  gcongr with n hn; exact hf τ hτ n hn

theorem IsDual.len_perp_le (h : IsDual F K ex B Y x U) (hY : 0 ≤ Y) (hS : ∀ τ, τ ∈ S ↔ τ ∈ F.small K Y)
    (hA : ∀ τ ∈ F.small K Y, len (bin k K ex x) (shift (F.seq τ) (1 / 2)) ≤ A) (u : Power k → ℂ) :
    len (bin k K ex x) (perp F S (bin k K ex x) U u) ≤ (1 + #S * A * Y ^ B) * len (bin k K ex x) u := by
  grw [perp, len_sub_le, len_sum_le, one_add_mul, ← sum_perp_le (f := fun τ n => len (bin k K ex x) (U τ (deg n)))
    (rpow_nonneg hY B) (fun τ hτ => hA τ ((hS τ).1 hτ)) fun τ hτ n hn => h.norm τ ((hS τ).1 hτ) _ (deg_mem_of_mem_bin hn)]
  gcongr
  grw [len_sum_le]; simp only [len_smul, le_rfl]

theorem norm_exp_sub_taylor_le {z : ℂ} {d : ℕ} (h : ‖z‖ ≤ d / 4) :
    ‖Complex.exp z - ∑ i ∈ range d, z ^ i / i.factorial‖ ≤ 2 * exp (-d / 3) := by
  have d0 : (0 : ℝ) ≤ d := d.cast_nonneg
  have e : exp (4 / 3) ≤ 4 := by
    rw [← le_log_iff_exp_le four_pos, show log 4 = 2 * log 2 by rw [← log_rpow two_pos]; norm_num]
    linarith [log_two_gt_d9]
  grw [Complex.exp_bound' (by rw [div_le_iff₀ (by positivity)]; push_cast; linarith), h, mul_comm, div_pow, div_right_comm,
    pow_div_factorial_le_exp _ d0, ← e, ← exp_nat_mul, ← exp_sub]
  exact le_of_eq (by ring_nf)

theorem norm_eval_shift_sub_le {M : Power k → ℂ} {a s : ℂ} (hξ : ξ ∈ Set.Icc x (x + 1 / (4 * K))) (hs : ‖s‖ ≤ Y)
    (h : ∀ φ : Polynomial ℂ, φ.natDegree ≤ Y → ∑ n ∈ bin k K ex x, u n * M n * φ.eval (deg n : ℂ) = a * φ.eval (ξ : ℂ)) :
    ‖eval (shift M s) (lin (bin k K ex x) u) - a * Complex.exp (-s * ξ)‖ ≤
      len (bin k K ex x) u * len (bin k K ex x) M * (2 * exp (-s.re * ξ - Y / 3)) := by
  have h := h (∑ i ∈ range (⌊Y⌋₊ + 1), .C (i.factorial : ℂ)⁻¹ * (.C (-s) * (.X - .C (ξ : ℂ))) ^ i) <| by
    rw [← Nat.le_floor_iff ((norm_nonneg s).trans hs)]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
    grw [Polynomial.natDegree_C_mul_le, Polynomial.natDegree_pow_le, Polynomial.natDegree_C_mul_le,
      Polynomial.natDegree_X_sub_C, mul_one]
    exact mem_range_succ_iff.1 hi
  have h : ∑ n ∈ bin k K ex x, u n * M n * ∑ i ∈ range (⌊Y⌋₊ + 1), (-s * (deg n - ξ)) ^ i / i.factorial = a := by
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_X, inv_mul_eq_div] at h
    rw [h]; simp [sum_range_succ']
  grw [eval_lin, ← h, sum_mul, ← sum_sub_distrib, ← sum_norm_mul_le_len, sum_mul]
  refine norm_sum_le_of_le _ fun n hn => ?_
  have Yl := (Nat.lt_floor_add_one Y).le
  have near : ‖(deg n - ξ : ℂ)‖ ≤ 1 / 4 := by
    have := deg_mem_of_mem_bin hn
    rw [← Complex.ofReal_sub, Complex.norm_real, norm_eq_abs, abs_le]
    constructor <;> linarith [bin_width_le K, this.1, this.2, hξ.1, hξ.2]
  have T := norm_exp_sub_taylor_le (z := -s * (deg n - ξ)) (d := ⌊Y⌋₊ + 1)
    (by grw [norm_mul, norm_neg, near]; push_cast; linarith)
  rw [Nat.cast_add_one] at T
  generalize ∑ i ∈ range (⌊Y⌋₊ + 1), (-s * (deg n - ξ)) ^ i / (i.factorial : ℂ) = t at T
  rw [show u n * shift M s n - u n * M n * t * Complex.exp (-s * ξ) =
    u n * M n * ((Complex.exp (-s * (deg n - ξ)) - t) * Complex.exp (-s * ξ)) by
      rw [sub_mul, ← Complex.exp_add, shift]; ring_nf, norm_mul]
  gcongr
  grw [norm_mul, T, Complex.norm_exp, mul_assoc, ← exp_add]
  gcongr; simp; linarith

open Classical in
theorem IsDual.eval_shift (h : IsDual F K ex B Y x U) (hτ : τ ∈ F.small K Y) (hξ : ξ ∈ Set.Icc x (x + 1 / (4 * K)))
    (hτ' : τ' ∈ F.small K Y) {s : ℂ} (hs : ‖s‖ ≤ Y) :
    ‖eval (shift (F.seq τ') (1 / 2 + s)) (lin (bin k K ex x) (U τ ξ)) - if τ' = τ then Complex.exp (-s * ξ) else 0‖ ≤
      Y ^ B * len (bin k K ex x) (shift (F.seq τ') (1 / 2)) * (2 * exp (-s.re * ξ - Y / 3)) := by
  have := len_nonneg (bin k K ex x) (shift (F.seq τ') (1 / 2))
  have n : len (bin k K ex x) (U τ ξ) ≤ Y ^ B := h.norm τ hτ ξ hξ
  grw [← shift_shift, ← boole_mul, norm_eval_shift_sub_le hξ hs fun φ hφ => by rw [h.moments τ hτ ξ hξ τ' hτ' φ hφ, boole_mul], n]

theorem IsOrthogonal.eval_shift (h : IsOrthogonal F K ex Y x u) (hτ : τ ∈ F.small K Y) {s : ℂ} (hs : ‖s‖ ≤ Y) :
    ‖eval (shift (F.seq τ) (1 / 2 + s)) (lin (bin k K ex x) u)‖ ≤
      len (bin k K ex x) u * len (bin k K ex x) (shift (F.seq τ) (1 / 2)) * (2 * exp (-s.re * x - Y / 3)) := by
  simpa only [zero_mul, sub_zero, shift_shift] using norm_eval_shift_sub_le (a := 0) (ξ := x)
    ⟨le_rfl, le_add_of_nonneg_right (by positivity)⟩ hs fun φ hφ => (h τ hτ φ hφ).trans (zero_mul _).symm

end AutomorphicGLn.Converse
