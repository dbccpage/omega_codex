import Gln.Motives.AbelianVarieties.CompactMetricGroups

noncomputable section
namespace Cover.Exact
open AbelianMotives Filter Topology MeasureTheory Metric Set

def PolynomialBallMeasure (G : QGroup) : Prop := ∃ C : ℕ, ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ^ C ≤ G.haar.real (closedBall 1 δ)

variable {G : QGroup}

theorem Group.haar_closedBall (g : G) (δ : ℝ) : G.haar (closedBall g δ) = G.haar (closedBall 1 δ) := by
  rw [← measure_preimage_mul G.haar g, preimage_mul_left_closedBall, inv_mul_cancel]

theorem polynomialBallMeasure_of_antilipschitz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : G → E} (hf : Continuous f) {K : ℝ} (hK : 0 < K) (le : ∀ a b, dist a b ≤ K * dist (f a) (f b)) :
    PolynomialBallMeasure G := by
  borelize E
  obtain ⟨M, hM⟩ := (isCompact_range hf).isBounded.subset_closedBall 0
  let μ : Measure E := .addHaar
  set n := Module.finrank ℝ E
  have key {r : ℝ} (h0 : 0 < r) (h1 : r ≤ 1) :
      r ^ n * μ.real (ball 0 1) ≤ G.haar.real (closedBall 1 (2 * K * r)) * μ.real (closedBall 0 (M + 1)) := by
    have m : MeasurableSet {x : G × E | dist x.2 (f x.1) ≤ r} := (isClosed_le (by fun_prop) (by fun_prop)).measurableSet
    have e : G.haar.prod μ {x : G × E | dist x.2 (f x.1) ≤ r} = ENNReal.ofReal (r ^ n) * μ (ball 0 1) := by
      rw [Measure.prod_apply m]
      change ∫⁻ g, μ (closedBall (f g) r) ∂G.haar = _
      simp [μ.addHaar_closedBall _ h0.le, n]
    have : ENNReal.ofReal (r ^ n) * μ (ball 0 1) ≤ G.haar (closedBall 1 (2 * K * r)) * μ (closedBall 0 (M + 1)) := by
      rw [← e, Measure.prod_apply_symm m, ← lintegral_indicator_const measurableSet_closedBall]
      refine lintegral_mono fun x => ?_
      change G.haar {g | dist x (f g) ≤ r} ≤ _
      obtain e | ⟨g, (hg : dist x (f g) ≤ r)⟩ := eq_empty_or_nonempty {g | dist x (f g) ≤ r}
      · simp [e]
      rw [indicator_of_mem, ← Group.haar_closedBall g]
      · refine measure_mono fun a (ha : dist x (f a) ≤ r) => (le a g).trans ?_
        nlinarith [dist_triangle_left (f a) (f g) x]
      · exact mem_closedBall.2 (by linarith [dist_triangle x (f g) 0, mem_closedBall.1 (hM ⟨g, rfl⟩)])
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top (by finiteness) measure_closedBall_lt_top.ne) this
    rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
  have pos : 0 < μ.real (ball 0 1) := ENNReal.toReal_pos (measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne
  have t : Tendsto (fun δ : ℝ => δ * (2 * K) ^ n * μ.real (closedBall 0 (M + 1))) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  refine ⟨n + 1, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (show 0 < 2 * K by positivity), nhdsWithin_le_nhds (t.eventually_lt_const pos)]
    with δ ⟨h0, h1⟩ h2
  obtain ⟨r, rfl⟩ : ∃ r, δ = 2 * K * r := ⟨δ / (2 * K), by field_simp⟩
  have r0 : 0 < r := by nlinarith
  refine le_of_lt (lt_of_mul_lt_mul_right (lt_of_lt_of_le ?_ (key r0 (by nlinarith))) measureReal_nonneg)
  convert mul_lt_mul_of_pos_left h2 (pow_pos r0 n) using 1
  ring

end Cover.Exact
