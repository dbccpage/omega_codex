import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.ZeroDensity.Main

noncomputable section
namespace AutomorphicGLn.Converse.Dual
open AutomorphicGLn.Statement Filter Topology Real Metric Zeros Finset
open Complex (I)

theorem mem_disc {s : ℂ} {r : ℝ} (h : |s.re - 2| < r) : s ∈ ball (2 + s.im * I) r := by
  rw [mem_ball, Complex.dist_of_im_eq (by simp)]; simpa [Real.dist_eq] using h

theorem glue {G₀ : ℂ → ℂ} {T r B : ℝ} (h : ∀ t, |t| < T → ∃ g : ℂ → ℂ, ∀ s ∈ ball (2 + t * I) r,
    AnalyticAt ℂ g s ∧ ‖g s‖ ≤ B ∧ (1 < s.re → g s = G₀ s)) :
    ∃ G : ℂ → ℂ, ∀ s : ℂ, |s.im| < T → |s.re - 2| < r → AnalyticAt ℂ G s ∧ ‖G s‖ ≤ B ∧ (1 < s.re → G s = G₀ s) := by
  choose! g hg using h
  refine ⟨fun s => g s.im s, fun s ht hs => (hg _ ht s (mem_disc hs)).imp_left fun a => a.congr ?_⟩
  have r0 := (abs_nonneg _).trans_lt hs
  have near {f : ℂ → ℝ} {b} (c : Continuous f) (h : f s < b) : ∀ᶠ z in 𝓝 s, f z < b := (c.tendsto s).eventually_lt_const h
  filter_upwards [near (f := fun z => |z.im|) (by fun_prop) ht, near (f := fun z => |z.re - 2|) (by fun_prop) hs,
    near (f := fun z => dist (2 + s.im * I) (2 + z.im * I)) (b := r) (by fun_prop) (by simpa),
    isOpen_ball.mem_nhds (mem_disc hs)] with z zt zs zd zb
  have c : 2 + s.im * I ∈ ball (2 + s.im * I) r ∩ ball (2 + z.im * I) r := ⟨mem_ball_self r0, zd⟩
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ) (f := g s.im) (g := g z.im)
    (fun w hw => (hg _ ht w hw.1).1) (fun w hw => (hg _ zt w hw.2).1) ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected c ?_
    ⟨zb, mem_disc zs⟩
  filter_upwards [(isOpen_ball.inter isOpen_ball).mem_nhds c,
    (Complex.continuous_re.tendsto (2 + s.im * I)).eventually_const_lt (u := 1) (by simp)] with w hw one
  rw [(hg _ ht w hw.1).2.2 one, (hg _ zt w hw.2).2.2 one]

variable {k : Type} [Field k] [NumberField k] {F : Forms k} (P : F.ImaginaryQuadraticCuspFormHypotheses)

def IsZeroSet (σ τ : F.Form) (T : ℝ) (Z : Finset ℂ) : Prop :=
  ∀ ρ, ρ ∈ Z ↔ (1 / 2 ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T + 2) ∧ analyticOrderNatAt (P.L σ τ) ρ ≠ 0

theorem exists_zeroSet [IsImaginaryQuadratic k] (K : ℕ) : ∃ d : ℕ, ∀ᶠ T : ℝ in atTop, ∀ σ ∈ F.small K T, ∀ τ ∈ F.small K T,
    ∃ Z, IsZeroSet P σ τ T Z ∧ ∑ ρ ∈ Z, (analyticOrderNatAt (P.L σ τ) ρ : ℝ) ≤ T ^ d := by
  obtain ⟨c, h⟩ := P.density K
  obtain ⟨d, hd⟩ := exists_nat_ge c
  use d + 1
  filter_upwards [(tendsto_pow_atTop two_ne_zero).eventually h, eventually_ge_atTop 2, eventually_ge_atTop c] with T h two hc σ hσ τ hτ
  have sq : T + 2 ≤ T ^ 2 := by nlinarith
  have up := F.small_mono (le_refl K) (show T ≤ T ^ 2 by linarith)
  let S := {ρ : ℂ | (1 / 2 ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T + 2) ∧ analyticOrderNatAt (P.L σ τ) ρ ≠ 0}
  have le (Z : Finset ℂ) (hZ : ↑Z ⊆ S) : ∑ ρ ∈ Z, (analyticOrderNatAt (P.L σ τ) ρ : ℝ) ≤ T ^ (d + 1) := by
    have := h σ (up hσ) (1 / 2) (by simp) ({τ} ×ˢ Z) fun z hz => by
      obtain ⟨a, b, c⟩ := (hZ (mem_product.1 hz).2).1
      exact ⟨mem_singleton.1 (mem_product.1 hz).1 ▸ up hτ, by linarith, b, c.trans sq⟩
    rw [sum_product, sum_singleton, Nat.cast_sum, ← rpow_natCast_mul (by positivity)] at this
    rw [pow_succ', ← rpow_natCast]
    exact this.trans (mul_le_mul hc (rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)) (by positivity) (by positivity))
  have fin : S.Finite := by
    by_contra inf
    obtain ⟨n, hn⟩ := exists_nat_gt (T ^ (d + 1))
    obtain ⟨Z, hZ, rfl⟩ := Set.Infinite.exists_subset_card_eq inf n
    refine hn.not_ge (le_trans ?_ (le Z hZ))
    rw [cast_card]
    exact sum_le_sum fun ρ hρ => mod_cast Nat.one_le_iff_ne_zero.2 (hZ hρ).2
  exact ⟨fin.toFinset, fun _ => fin.mem_toFinset, le _ (by simp)⟩

variable {P} in
theorem IsZeroSet.split {σ τ T Z t B W h} (hZ : IsZeroSet P σ τ T Z) (H : IsExpansion P σ τ t B W h) (ht : |t| ≤ T + 1 / 2) :
    ∃ Z' ⊆ Z, (∀ ρ ∈ Z', 3 / 2 < dist ρ (2 + t * I)) ∧ ∀ f : ℂ → ℂ,
      ∑ ρ ∈ Z, analyticOrderNatAt (P.L σ τ) ρ * f ρ = ∑ ρ ∈ Z', analyticOrderNatAt (P.L σ τ) ρ * f ρ + (W.map f).sum := by
  have count {ρ : ℂ} (m : ρ ∈ closedBall (2 + t * I) (3 / 2)) (lt : ρ.re < 1) : analyticOrderNatAt (P.L σ τ) ρ = W.count ρ := by
    rw [analyticOrderNatAt, H.count ρ m (.inr (by rintro rfl; simp at lt))]; rfl
  have sub : W.toFinset ⊆ Z := fun ρ hρ => by
    rw [Multiset.mem_toFinset] at hρ
    obtain ⟨m, lt, -⟩ := H.mem ρ hρ
    have im : |ρ.im - t| ≤ 3 / 2 := by simpa using (Complex.abs_im_le_norm _).trans (mem_closedBall_iff_norm.1 m)
    exact (hZ ρ).2 ⟨⟨by linarith [(abs_le.1 (abs_re_sub_le m)).1], lt, by linarith [abs_sub_abs_le_abs_sub ρ.im t]⟩,
      by simpa [count m lt]⟩
  refine ⟨Z \ W.toFinset, sdiff_subset, fun ρ hρ => lt_of_not_ge fun m => ?_, fun f => ?_⟩
  · obtain ⟨a, b⟩ := (hZ ρ).1 (mem_sdiff.1 hρ).1
    exact (mem_sdiff.1 hρ).2 (by simpa [count m a.2.1] using b)
  · rw [← sum_sdiff sub, sum_multiset_map_count]
    refine congrArg _ (sum_congr rfl fun ρ hρ => ?_)
    obtain ⟨m, lt, -⟩ := H.mem ρ (Multiset.mem_toFinset.1 hρ)
    rw [count m lt, nsmul_eq_mul]

theorem exists_remainder [IsImaginaryQuadratic k] (K : ℕ) : ∃ r > 1, ∃ d : ℕ, ∀ᶠ T : ℝ in atTop, ∀ σ ∈ F.small K T, ∀ τ ∈ F.small K T,
    ∃ Z, IsZeroSet P σ τ T Z ∧ ∑ ρ ∈ Z, (analyticOrderNatAt (P.L σ τ) ρ : ℝ) ≤ T ^ d ∧
      ∃ G : ℂ → ℂ, ∀ s : ℂ, |s.im| < T + 1 / 2 → |s.re - 2| < r → AnalyticAt ℂ G s ∧ ‖G s‖ ≤ T * T + T ^ d * 4 ∧ (1 < s.re →
        G s = dir (naive F σ τ) s - pole σ τ * (s - 1)⁻¹ + ∑ ρ ∈ Z, analyticOrderNatAt (P.L σ τ) ρ * (s - ρ)⁻¹) := by
  obtain ⟨r, hr, C, C0, h⟩ := exists_naive P K
  obtain ⟨d, hd⟩ := exists_zeroSet P K
  refine ⟨r, hr.1, d, ?_⟩
  filter_upwards [h, hd, eventually_ge_atTop 1, eventually_ge_atTop C] with T h hd one hC σ hσ τ hτ
  obtain ⟨Z, hZ, le⟩ := hd σ hσ τ hτ
  refine ⟨Z, hZ, le, glue fun t ht => ?_⟩
  obtain ⟨W, _, h, H, hh⟩ := (h σ hσ τ hτ).2 t (by linarith)
  obtain ⟨Z', sub, out, sum⟩ := hZ.split H ht.le
  refine ⟨fun s => h s + ∑ ρ ∈ Z', analyticOrderNatAt (P.L σ τ) ρ * (s - ρ)⁻¹, fun s hs => ?_⟩
  obtain ⟨a, b, e⟩ := hh s (ball_subset_closedBall hs)
  have far (ρ) (hρ : ρ ∈ Z') : 4⁻¹ ≤ ‖s - ρ‖ := by
    linarith [dist_triangle_left ρ (2 + t * I) s, out ρ hρ, mem_ball.1 hs, hr.2, dist_eq_norm s ρ]
  refine ⟨a.fun_add (Z'.analyticAt_fun_sum fun ρ hρ => ?_), norm_add_le_of_le ?_ ?_, fun one => by rw [e one, sum]; ring⟩
  · have : s - ρ ≠ 0 := norm_pos_iff.1 (by linarith [far ρ hρ])
    fun_prop (disch := assumption)
  · grw [b, log_le_self (by positivity), hC]
  · grw [← le, ← sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => Nat.cast_nonneg _, sum_mul]
    exact norm_sum_le_of_le _ fun ρ hρ => norm_mul_le_of_le (by simp) (by rw [norm_inv]; exact inv_le_of_inv_le₀ four_pos (far ρ hρ))

end AutomorphicGLn.Converse.Dual
