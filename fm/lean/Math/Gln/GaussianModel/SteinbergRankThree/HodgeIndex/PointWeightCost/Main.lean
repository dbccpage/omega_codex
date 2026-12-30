import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.PointWeightCost.SharpVariety

noncomputable section

namespace SteinbergRankThree.Hodge.Variety
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] (V : Variety Ω) {ε u η η' : ℝ}

theorem cost_point_constant_sharp_of_scales (f : Filter ℝ) [i : V.Scales f] : V.HasCostPointCodim V.cost f := by
  obtain rfl | ⟨h, rfl⟩ := i.out; exacts [V.hasCostPointCodim_least_bound, ⟨V.cost_pointCodim_pos, h.eventually_codim_le_every_order, h.eventually_principal_vanishingCodimGe⟩]

theorem boundsCostPadVanishing_of_lt_of_scales {C : ℝ} (lt : V.cost < C) (f : Filter ℝ) [i : V.Scales f] :
    ∃ all, V.BoundsCostPadVanishing all C ∧ ∀ {s₀ : ℝ}, (all → s₀ = 0) → ∀ᶠ s in f, s₀ < s := by
  obtain rfl | ⟨h, rfl⟩ := i.out; exacts [⟨_, V.boundsCostPadVanishing_false_of_lt lt, fun _ => eventually_gt_atTop _⟩, ⟨_, h.boundsCostPadVanishing_true_of_lt lt, IsSharp.eventually_above⟩]

theorem cost_exists_hasPointCodim : ∃ β, V.HasCostPointCodim β := ⟨_, V.hasCostPointCodim_least_bound⟩

theorem transfer_of_weight (e : 0 < ε) (u0 : 0 < u) (w : 0 < η') (f : Filter ℝ := atTop) [V.Scales f] :
    ∃ a > 0, ∃ M ≥ 1, ∃ B > V.cost, ∃ S ∈ f, ∀ᶠ n : ℕ in atTop, ∀ t > (0 : ℝ),
    ∀ s ∈ Set.Icc (n * t) ((n + 1) * t), s ∈ S → ∃ Λ ≥ 0, ∀ (Y : Sys Ω) (b κ), 0 < κ → Y.Over V.const V.field →
      V.points.IsWeight b (a * t) M (B * κ) Λ → b Y ≤ B * κ → (1 - M⁻¹) * (κ * t ^ 2 * u) ≤ Y.hull V.const (κ * t ^ 2 * u) →
        ∀ᶠ q in V.pads (η' * s), q.2 * s ^ 2 * (u - ε) ≤ (q.1 * Y ^ n).hull V.const (q.2 * s ^ 2 * u) := by
  have β0 := V.cost_pointCodim_pos
  obtain ⟨δ, d0, d1, room⟩ := exists_small_lt (f := fun δ => u - ε + δ) (g := fun δ => (1 - δ) ^ 5 / (1 + δ) * u)
    (by fun_prop) (by fun_prop (disch := simp)) (by simpa)
  have d' := sub_pos.2 d1
  obtain ⟨ρ, dear⟩ := eventually_atTop.1 ((V.cost_point_constant_sharp_of_scales f).dear d0)
  have lim : Tendsto (fun r : ℕ => ρ * ((1 - δ) * √((1 - δ) * u / ((1 + δ) * V.cost) / r))) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, mul_zero] using ((tendsto_const_div_atTop_nhds_zero_nat ((1 - δ) * u / ((1 + δ) * V.cost))).sqrt.const_mul (1 - δ)).const_mul ρ
  obtain ⟨r, ⟨M, m, saves⟩, r0, thin⟩ := ((V.points.saves_pow d0).and ((eventually_gt_atTop 0).and (lim.eventually_le_const w))).exists
  obtain ⟨a, a0, thin, sq⟩ : ∃ a > 0, ρ * ((1 - δ) * a) ≤ η' ∧ a ^ 2 = (1 - δ) * u / ((1 + δ) * V.cost) / r :=
    ⟨_, by positivity, thin, Real.sq_sqrt (by positivity)⟩
  have o0 := mul_pos d' a0
  obtain ⟨S, mem, dear⟩ := (V.mul_scale o0 (dear _ ((le_div_iff₀ o0).2 thin))).exists_mem
  refine ⟨a, a0, M, m, (1 + δ) * V.cost, by nlinarith, S, mem, ?_⟩
  filter_upwards [saves, tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 / δ), eventually_gt_atTop 0] with n saves large n0 t t0 s ⟨lo, hi⟩ big
  have s0 : 0 < s := lt_of_lt_of_le (by positivity) lo
  obtain ⟨L, L0, dear⟩ := dear s big
  rw [← mul_assoc, div_mul_cancel₀ _ o0.ne'] at dear
  obtain ⟨ε', e', -, tiny⟩ := exists_small_lt (f := (L * ·)) (g := fun _ => δ * s ^ 2) (by fun_prop) (by fun_prop) (by simp only [mul_zero]; positivity)
  obtain ⟨Λ, Λ0, saves⟩ := saves ε' e'
  refine ⟨Λ, Λ0, fun Y b κ k y weight le full => ?_⟩
  have order : (1 - δ) * a * s ≤ n * (a * t) := by
    linarith [mul_le_mul_of_nonneg_left hi o0.le, mul_le_mul_of_nonneg_left ((div_le_iff₀ d0).1 large) (mul_pos a0 t0).le, show 0 < δ * a * t by positivity]
  replace saves := (saves Y b _ _ _ (by positivity) (mul_pos a0 t0) (by positivity) y weight le full
    (by rw [mul_pow, sq]; field_simp; rfl)).of_order_le (mul_pos o0 s0) order
  filter_upwards [dear, V.eventually_pad (mul_pos w s0)] with q dear ⟨o, k⟩
  have unit : 0 < q.2 * s ^ 2 := by positivity
  have mass : r * (V.cost * q.2 * ((1 - δ) * a * s) ^ 2) = (1 - δ) ^ 3 / (1 + δ) * (q.2 * s ^ 2 * u) := by rw [mul_pow, mul_pow, sq]; field_simp
  refine le_trans ?_ ((Sys.rank_pow Y n ▸ saves).le_hull dear (y.pow n).pos o (by positivity) (by positivity) (by positivity) ?_)
  · rw [mul_mul_mul_comm (1 - δ), mass]
    rw [div_eq_mul_inv] at room ⊢
    linarith [mul_lt_mul_of_pos_left tiny k, mul_lt_mul_of_pos_left room unit]
  · rw [mass]
    exact mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).2 ((pow_le_one₀ d'.le (by linarith)).trans (by linarith)))

theorem transfer' (e : 0 < ε) (u0 : 0 < u) (w : 0 < η') (f : Filter ℝ := atTop) [V.Scales f] :
    ∃ δ > 0, ∀ R : ℝ, ∀ η > 0, ∃ n₀ : ℕ, ∀ᶠ t in f, ∀ n ≥ n₀,
    ∀ X, V.Narrow X (R * t) δ → ∀ s ∈ Set.Icc (n * t) ((n + 1) * t), ∀ᶠ p in V.pads (η * t),
      p.2 * t ^ 2 * (u - δ) ≤ (p.1 * X).hull V.const (p.2 * t ^ 2 * u) →
        ∀ᶠ q in V.pads (η' * s), q.2 * s ^ 2 * (u - ε) ≤ (q.1 * (p.1 * X) ^ n).hull V.const (q.2 * s ^ 2 * u) := by
  obtain ⟨a, a0, M, m, B, lt, S, late, h⟩ := V.transfer_of_weight e u0 w f
  obtain ⟨C, lo, hi⟩ := exists_between lt
  obtain ⟨all, bounds, above⟩ := V.boundsCostPadVanishing_of_lt_of_scales lo f
  obtain ⟨σ, σ0, weight⟩ := bounds.exists_weight (V.cost_pointCodim_pos.trans lo) hi m
  obtain ⟨n₀, h⟩ := eventually_atTop.1 (h.and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 : ℝ)))
  refine ⟨min σ (M⁻¹ * u), by positivity, fun R η η0 => ⟨n₀, ?_⟩⟩
  obtain ⟨s₀, -, z, weight⟩ := weight ((η + R) / a)
  filter_upwards [V.scale_pos f, V.scale_ge (P := (· ∈ S)) late, V.mul_scale a0 (above z)] with t t0 big large n late X ⟨x, G, g, c⟩ s mem
  obtain ⟨h, n1⟩ := h n late
  obtain ⟨Λ, Λ0, h⟩ := h t t0 s mem (big s (by nlinarith [mem.1]))
  filter_upwards [weight _ large (mul_pos η0 t0) (le_of_eq (by field_simp)) ⟨x, G, g, c.mono (min_le_left ..)⟩ Λ Λ0,
    V.eventually_pad (mul_pos η0 t0)] with p ⟨b, weight, le⟩ ⟨o, k⟩ full
  exact h _ b _ k (o.mul x) weight le (by linarith [mul_le_mul_of_nonneg_left (min_le_right σ (M⁻¹ * u)) (show 0 ≤ p.2 * t ^ 2 by positivity)])

theorem transfer (e : 0 < ε) (u0 : 0 < u) (w : 0 < η') (f : Filter ℝ := atTop) [V.Scales f] :
    ∃ δ > 0, ∀ R : ℝ, ∀ η > 0, ∃ n₀ : ℕ, ∀ᶠ t in f, ∀ n ≥ n₀,
    ∀ X, V.Narrow X (R * t) δ → ∀ᶠ p in V.pads (η * t), p.2 * t ^ 2 * (u - δ) ≤ (p.1 * X).hull V.const (p.2 * t ^ 2 * u) →
      ∀ᶠ q in V.pads (η' * (n * t)), q.2 * (n * t) ^ 2 * (u - ε) ≤ (q.1 * (p.1 * X) ^ n).hull V.const (q.2 * (n * t) ^ 2 * u) := by
  obtain ⟨δ, d, h⟩ := V.transfer' e u0 w f
  refine ⟨δ, d, fun R η p => (h R η p).imp fun n₀ h => ?_⟩
  filter_upwards [h, V.scale_pos f] with t h p n l X x using h n l X x _ ⟨le_rfl, by linarith⟩

variable {V} in
theorem IsSharp.transfer (sharp : V.IsSharp) (e : 0 < ε) (p : 0 < η) (w : 0 < η') : ∀ᶠ n : ℕ in atTop, ∀ᶠ p in V.pads η,
    ∀ᶠ q in V.pads (η' * n), q.2 * n ^ 2 * (η ^ 2 - ε) ≤ (q.1 * p.1 ^ n).hull V.const (q.2 * n ^ 2 * η ^ 2) := by
  obtain ⟨a, a0, M, m, B, lt, S, late, h⟩ := V.transfer_of_weight e (pow_pos p 2) w
  obtain ⟨C, lo, hi⟩ := exists_between lt
  obtain ⟨σ, σ0, weight⟩ := (sharp.boundsCostPadVanishing_true_of_lt lo).exists_weight (V.cost_pointCodim_pos.trans lo) hi m
  obtain ⟨s₀, -, z, weight⟩ := weight (η / a)
  filter_upwards [h, tendsto_natCast_atTop_atTop.eventually_mem late] with n h big
  obtain ⟨Λ, Λ0, h⟩ := h 1 one_pos n (by simp) big
  filter_upwards [weight a (z trivial ▸ a0) p (by simp [a0.ne']) (V.narrow_one_zero σ0.le) Λ Λ0, V.eventually_pad p,
    V.eventually_full p (one_pos.trans_le m)] with p ⟨b, weight, le⟩ ⟨o, k⟩ full
  exact h _ b _ k o (by simpa) (by simpa using le) (by simpa)

end SteinbergRankThree.Hodge.Variety
