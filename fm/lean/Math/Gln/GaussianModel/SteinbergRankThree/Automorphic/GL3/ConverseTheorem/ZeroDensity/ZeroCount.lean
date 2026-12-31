import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.ZeroRepulsion.LandauLemma

namespace AutomorphicGLn.Density
open AutomorphicGLn.Statement AutomorphicGLn.Converse AutomorphicGLn.Converse.Zeros Filter Real Metric Finset
open Complex (I)

variable {k : Type} [Field k] [NumberField k] [IsImaginaryQuadratic k] {F : Forms k} (P : F.ImaginaryQuadraticCuspFormHypotheses)

theorem sum_count_le (s : Finset ℂ) (W : Multiset ℂ) : ∑ z ∈ s, W.count z ≤ W.card :=
  (sum_le_sum_of_ne_zero fun _ _ h => by simpa using h).trans W.toFinset_sum_count_eq.le

theorem count_disc (K : ℕ) : ∃ C > 0, ∀ᶠ Y in atTop, ∀ σ ∈ F.small K Y, ∀ τ ∈ F.small K Y, ∀ t, |t| ≤ Y → ∀ Z : Finset ℂ,
    (∀ ρ ∈ Z, ρ ∈ closedBall (2 + t * I) (15 / 8) ∧ ρ ≠ 1) → ∑ ρ ∈ Z, analyticOrderNatAt (P.L σ τ) ρ ≤ C * log Y := by
  obtain ⟨C, C0, H⟩ := landau (r' := 0) (r := 15 / 8) (R := 2) le_rfl (by norm_num) (by norm_num)
  obtain ⟨c, up⟩ := exists_upper P K
  obtain ⟨b, b0, low⟩ := exists_lower P K
  refine ⟨C * (c + 1 : ℕ), by positivity, ?_⟩
  filter_upwards [up, eventually_ge_atTop 4, eventually_ge_atTop (1 / b)] with Y up Y4 Yb σ hσ τ hτ t ht Z hZ
  obtain ⟨E, hE, E0, e⟩ := exists_entire P hσ.1 hτ.1
  obtain ⟨β, R⟩ := P.rankinSelberg σ τ hσ.1 hτ.1
  have top : closedBall (2 + t * I) 2 ⊆ {s | ‖E s‖ ≤ Y ^ c} := by
    have cl : IsClosed {s | ‖E s‖ ≤ Y ^ c} := isClosed_le (continuous_iff_continuousAt.2 fun s => (hE s).continuousAt).norm continuous_const
    rw [← closure_ball _ two_ne_zero]
    refine closure_minimal (((dense_compl_singleton 1).open_subset_closure_inter isOpen_ball).trans (closure_minimal (fun s hs => ?_) cl)) cl
    have m := ball_subset_closedBall hs.1
    have n : ‖2 + t * I‖ ≤ 2 + |t| := by simpa using norm_add_le 2 (t * I)
    change ‖E s‖ ≤ _
    rw [(e s (.inr hs.2)).eq_of_nhds]
    exact up σ hσ τ hτ s (by linarith [(abs_le.1 (abs_re_sub_le m)).1]) (by nlinarith [norm_le_of_mem_closedBall m])
  have centre : b ≤ ‖E (2 + t * I)‖ := by
    rw [(e _ (.inr (by simp [Complex.ext_iff]))).eq_of_nhds, norm_mul, norm_pow]
    exact (low σ τ hσ.1 hτ.1 hσ.2.1 hτ.2.1 _ (by simp)).trans
      (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (le_trans (by norm_num) (Complex.re_le_norm _))))
  obtain ⟨W, h, L⟩ := H E (2 + t * I) ((c + 1 : ℕ) * log Y) (mul_pos (by positivity) (log_pos (by linarith))) (fun s _ => hE s)
    (E0 _ (by simp)) fun s hs => le_trans (top hs) (by
      rw [exp_nat_mul, exp_log (by linarith), pow_succ, mul_assoc]
      exact le_mul_of_one_le_right (by positivity) (by grw [← centre]; exact (div_le_iff₀ b0).1 Yb))
  grw [mul_assoc, ← L.card, Nat.cast_le, ← sum_count_le Z]
  refine sum_le_sum fun ρ hρ => ENat.toNat_le_of_le_natCast ?_
  obtain ⟨m, n⟩ := hZ ρ hρ
  rw [← L.count ρ m, analyticOrderAt_congr (e ρ (.inr n))]
  exact le_add_self.trans (analyticOrderAt_mul (f := fun s : ℂ => (s - 1) ^ pole σ τ) (by fun_prop) (R.analytic ρ (.inr n))).ge

theorem count_box (K : ℕ) : ∀ᶠ Y : ℝ in atTop, ∀ σ ∈ F.small K Y, ∀ τ ∈ F.small K Y, ∀ Z : Finset ℂ,
    (∀ ρ ∈ Z, 1 / 2 ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ Y) → ∑ ρ ∈ Z, analyticOrderNatAt (P.L σ τ) ρ ≤ Y ^ 3 := by
  obtain ⟨C, C0, H⟩ := count_disc P K
  filter_upwards [H, eventually_ge_atTop 1, eventually_ge_atTop (3 * C)] with Y H Y1 YC σ hσ τ hτ Z hZ
  have Y2 := Nat.floor_le (show 0 ≤ 2 * Y by positivity)
  rw [← sum_fiberwise_of_maps_to (g := fun ρ : ℂ => ⌊ρ.im + Y⌋₊) (t := range (⌊2 * Y⌋₊ + 1)) fun ρ h =>
    mem_range_succ_iff.2 (Nat.floor_mono (by linarith [le_abs_self ρ.im, (hZ ρ h).2.2])), Nat.cast_sum]
  refine (sum_le_card_nsmul _ _ _ fun j hj => H σ hσ τ hτ ((j : ℕ) - Y) ?_ _ fun ρ hρ => ?_).trans ?_
  · have := (Nat.cast_le.2 (mem_range_succ_iff.1 hj)).trans Y2
    exact abs_le.2 ⟨by simp, by linarith⟩
  · obtain ⟨m, rfl⟩ := mem_filter.1 hρ
    obtain ⟨lo, hi, im⟩ := hZ ρ m
    have := Nat.floor_le (show 0 ≤ ρ.im + Y by linarith [(abs_le.1 im).1])
    have := Nat.lt_floor_add_one (ρ.im + Y)
    refine ⟨?_, by rintro rfl; simp at hi⟩
    rw [mem_closedBall, Complex.dist_eq_re_im, sqrt_le_left (by norm_num)]
    simp; nlinarith
  · grw [card_range, nsmul_eq_mul, log_le_self (by positivity), Nat.cast_add_one, Y2, show 2 * Y + 1 ≤ 3 * Y by linarith]
    linear_combination Y ^ 2 * YC

theorem count_all (K : ℕ) : ∃ c ≥ (0 : ℝ), ∀ᶠ Y : ℝ in atTop, ∀ σ ∈ F.small K Y, ∀ Z : Finset (F.Form × ℂ),
    (∀ z ∈ Z, z.1 ∈ F.small K Y ∧ 1 / 2 ≤ z.2.re ∧ z.2.re < 1 ∧ |z.2.im| ≤ Y) → ∑ z ∈ Z, analyticOrderNatAt (P.L σ z.1) z.2 ≤ Y ^ c := by
  classical
  obtain ⟨c, H⟩ := P.count K
  refine ⟨|c| + 3, by positivity, ?_⟩
  filter_upwards [H, count_box P K, eventually_ge_atTop 1] with Y ⟨fin, card⟩ box Y1 σ hσ Z hZ
  grw [sum_le_sum_of_subset (t := fin.toFinset ×ˢ Z.image Prod.snd) fun z h => mem_product.2 ⟨fin.mem_toFinset.2 (hZ z h).1, mem_image_of_mem _ h⟩]
  rw [sum_product, Nat.cast_sum]
  refine (sum_le_card_nsmul _ _ _ fun τ h => box σ hσ τ (fin.mem_toFinset.1 h) _ (forall_mem_image.2 fun z h => (hZ z h).2)).trans ?_
  grw [nsmul_eq_mul, ← Set.ncard_eq_toFinset_card _ fin, card, rpow_add (by positivity), rpow_ofNat]
  gcongr; exact le_abs_self c

end AutomorphicGLn.Density
