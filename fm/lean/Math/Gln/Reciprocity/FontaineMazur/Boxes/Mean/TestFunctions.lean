import Gln.Reciprocity.FontaineMazur.Boxes.RandomWalk.Kernel
import Gln.Reciprocity.FontaineMazur.Character.Means.Primes

noncomputable section

open Real Filter Topology Finset FontaineMazurTheory.Character

namespace FontaineMazurTheory.Boxes.Mean

variable {a : ℕ → ℂ} {A K : ℝ} {κ : ℝ → ℂ} {D : ℝ → ℝ}

theorem hasMean_iff_smoothMean {m : ℂ} : HasMean a m ↔ ∀ D : ℝ → ℝ, Continuous D → HasCompactSupport D →
    Tendsto (fun x => smoothMean (D ·) a x) atTop (𝓝 ((∫ u, D u) • m)) := by
  simp only [HasMean, smoothMean, Complex.real_smul, Complex.ofReal_mul, mul_assoc]

theorem exists_limit (hκ : IsKernel K κ) (bounded : ∀ p, ‖a p‖ ≤ A) (𝒰 : Ultrafilter ℝ) :
    ∃ (c : ℝ → ℂ) (C : ℝ), Continuous c ∧ (∀ u, ‖c u‖ ≤ C) ∧
      ∀ u, Tendsto (fun x => smoothMean κ a (x + u)) 𝒰 (𝓝 (c u)) := by
  have each (u) : ∃ c ∈ Metric.closedBall 0 (4 * (2 * K + 1) * (K * A)),
      Tendsto (fun x => smoothMean κ a (x + u)) 𝒰 (𝓝 c) :=
    (isCompact_closedBall _ _).ultrafilter_le_nhds' (𝒰.map fun x => smoothMean κ a (x + u))
      (Ultrafilter.mem_map.2 (univ_mem' fun x => mem_closedBall_zero_iff.2 (hκ.norm_smoothMean_le bounded _)))
  choose c mem lim using each
  refine ⟨c, _, (LipschitzWith.of_dist_le' (K := 8 * (2 * K + 3) * (K * A)) fun u v => ?_).continuous,
    fun u => mem_closedBall_zero_iff.1 (mem u), lim⟩
  exact le_of_tendsto' ((lim u).dist (lim v)) fun x => by
    simpa [dist_eq_norm] using hκ.norm_smoothMean_sub_le bounded (x + u) (x + v)

theorem eventually_norm_le {f : ℝ → ℂ} {L ε : ℝ} (lipschitz : ∀ x y, ‖f x - f y‖ ≤ L * |x - y|) {l : Filter ℝ}
    (lim : ∀ u, Tendsto (fun x => f (x + u)) l (𝓝 0)) (pos : 0 < ε) :
    ∀ᶠ x in l, ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖f (x + u)‖ ≤ ε := by
  obtain ⟨δ, hδ, small⟩ := exists_pos_mul_lt (half_pos pos) |L|
  obtain ⟨t, -, fin, cover⟩ := finite_cover_balls_of_compact (isCompact_Icc (a := (0 : ℝ)) (b := 1)) hδ
  filter_upwards [fin.eventually_all.2 fun u _ => (lim u).eventually (Metric.ball_mem_nhds 0 (half_pos pos))]
    with x hx u hu
  obtain ⟨v, hv, near⟩ := Set.mem_iUnion₂.1 (cover hu)
  have h₁ : ‖f (x + v)‖ < ε / 2 := mem_ball_zero_iff.1 (hx v hv)
  have h₂ : L * |u - v| ≤ |L| * δ := mul_le_mul (le_abs_self L) (le_of_lt near) (abs_nonneg _) (abs_nonneg _)
  have h₃ := lipschitz (x + u) (x + v)
  rw [add_sub_add_left_eq_sub] at h₃
  linarith [norm_sub_norm_le (f (x + u)) (f (x + v))]

theorem exists_isKernel (smooth : ContDiff ℝ 1 D) (compact : HasCompactSupport D) :
    ∃ K, IsKernel K fun u => (D u : ℂ) := by
  obtain ⟨L, hL⟩ := smooth.lipschitzWith_of_hasCompactSupport compact one_ne_zero
  obtain ⟨R, -, hR⟩ := compact.exists_pos_le_norm
  obtain ⟨C, hC⟩ := compact.exists_bound_of_continuous smooth.continuous
  obtain ⟨K, h₁, h₂, h₃⟩ : ∃ K : ℝ, R ≤ K ∧ C ≤ K ∧ L ≤ K := ⟨max R (max C L), by simp⟩
  refine ⟨K, fun u le => by simp [hR u (h₁.trans le)], fun u => by simpa using (hC u).trans h₂, fun u v => ?_⟩
  rw [← Complex.ofReal_sub, Complex.norm_real]
  exact (hL.dist_le_mul u v).trans (mul_le_mul_of_nonneg_right h₃ dist_nonneg)

theorem smoothMean_eq_sum (zero : ∀ u, K ≤ |u| → D u = 0) (a : ℕ → ℂ) (x : ℝ) : smoothMean (D ·) a x =
    ∑ p ∈ Primes.between (exp (x - K)) (exp (x + K)), (log p / p) • (D (x - log p) * a p) := by
  refine (tsum_eq_sum fun p hp => ite_eq_right_iff.2 fun prime => ?_).trans
    (sum_congr rfl fun p hp => if_pos (Primes.mem_between.1 hp).1)
  have : K ≤ |x - log p| := le_of_not_gt fun lt =>
    hp (Primes.mem_between_exp.2 ⟨prime, by linarith [(abs_lt.1 lt).2], by linarith [(abs_lt.1 lt).1]⟩)
  simp [zero _ this]

theorem hasMean_zero_of_smooth (bounded : ∀ p, ‖a p‖ ≤ A)
    (h : ∀ D : ℝ → ℝ, ContDiff ℝ 1 D → HasCompactSupport D → ∫ u, D u ≠ 0 →
      Tendsto (fun x => smoothMean (D ·) a x) atTop (𝓝 0)) : HasMean a 0 := by
  have all (D : ℝ → ℝ) (smooth : ContDiff ℝ 1 D) (compact : HasCompactSupport D) :
      Tendsto (fun x => smoothMean (D ·) a x) atTop (𝓝 0) := by
    rcases ne_or_eq (∫ u, D u) 0 with ne | zero
    · exact h D smooth compact ne
    let b : ContDiffBump (0 : ℝ) := default
    obtain ⟨_, k⟩ := exists_isKernel smooth compact
    obtain ⟨_, k'⟩ := exists_isKernel b.contDiff b.hasCompactSupport
    have := (h (fun u => D u + b u) (smooth.add b.contDiff) (compact.add b.hasCompactSupport) (by
      rw [MeasureTheory.integral_add (smooth.continuous.integrable_of_hasCompactSupport compact) b.integrable,
        zero, zero_add]
      exact b.integral_pos.ne')).sub (h b b.contDiff b.hasCompactSupport b.integral_pos.ne')
    simpa [k.smoothMean_add k'] using this
  refine hasMean_iff_smoothMean.2 fun D cont compact => ?_
  rw [smul_zero, Metric.tendsto_nhds]
  intro ε pos
  obtain ⟨K, hK, zero⟩ := compact.exists_pos_le_norm
  obtain ⟨δ, hδ, small⟩ := exists_pos_mul_lt (half_pos pos) (4 * (2 * K + 1) * A)
  obtain ⟨g, smooth, near, sub⟩ := cont.exists_contDiff_approx 1 continuous_const fun _ => hδ
  filter_upwards [Metric.tendsto_nhds.1 (all g (mod_cast smooth) (compact.mono sub)) _ (half_pos pos)] with x hx
  have : dist (smoothMean (g ·) a x) (smoothMean (D ·) a x) ≤ 4 * (x + K - (x - K) + 1) * (δ * A) := by
    rw [dist_eq_norm, smoothMean_eq_sum (D := D) zero,
      smoothMean_eq_sum (D := g) (K := K) fun u le => by_contra fun ne => sub ne (zero u le), ← sum_sub_distrib]
    simp only [← smul_sub, ← sub_mul, ← Complex.ofReal_sub]
    exact norm_sum_between_le (by linarith) fun p =>
      norm_mul_le_of_le ((Complex.norm_real _).trans_le (near _).le) (bounded p)
  linarith [dist_triangle_left (smoothMean (D ·) a x) 0 (smoothMean (g ·) a x)]

end FontaineMazurTheory.Boxes.Mean
