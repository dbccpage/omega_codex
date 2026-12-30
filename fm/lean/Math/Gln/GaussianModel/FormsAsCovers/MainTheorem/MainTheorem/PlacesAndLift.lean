import Gln.GaussianModel.FormsAsCovers.MainTheorem.MainTheorem.InscribedPolytopes02
import Gln.GaussianModel.FormsAsCovers.MainTheorem.MainTheorem.LiftRates
import Gln.GaussianModel.FormsAsCovers.MainTheorem.MainTheorem.LiftEstimates

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12800000
noncomputable section
namespace FormsAsCovers.Summit.Main
open Filter Topology Choices GaussianFoundations.Laurent
open GaussianFoundations (Lin Site)
open Grand.Limit (IsConvex majorant)
open Fibres (polars)
open Grand (IsPolytope)
open UltraPower (diag)
open Prime.Term (TestConstants Densities Stand Query groundConsts)

attribute [local instance] Prime.Settled.field

open Grand.Limit in
theorem lifted (G : Given) : ∀ᶠ C : Choices G in choices G, ∀ [C.HasGrids] Θ, C.IsTiedTower → C.total.NearlyContainsPolytopes → ∀ {𝔸 : C.base.counted.Atlas} (g : 𝔸.model.Hom C.total C.base.pull) (S : C.Shared 𝔸)
    (A : C.FilterPositions) (T : Finset ℚ), ∀ least > 0, ∃ᶠ δ in dials, ∃ m ≥ 0, ∃ h ∈ Set.Ioc (0 : ℚ≥0) 1, ∀ᶠ r : ℝ in atTop, ∀ β > 0, ∀ drift, ∀ᶠ k in 𝓝[>] 0, ∃ α > 0,
    ∀ᶠ j in atTop, ∀ offer : ℚ → (Fin 2 → signs) → C.Offer, ∃ (wish : C.Wish) (n₁ R₁ : _),
    IsPolytope R₁ ∧ R₁ ∘ C.total.val n₁ ∈ Set.Icc 0 majorant ∧ ∀ (first : ∀ a, A.First a) (r₁ : ℕ), ∃ᶠ q in atTop, ∃ π : TestConstants C.dim r₁,
      (π.α = α ∧ π.k = k ∧ ((2 ^ π.Δ.i : ℕ) / π.q : ℚ≥0) = h) ∧ π.drift = drift ∧ 24 * π.rows * π.α ≤ β * π.k * π.lift ∧ π.q ∣ q ∧
    ∀ K ≥ 1, ∀ᶠ cost in atTop, ∀ η > 0, ∀ letters, ∀ᶠ ε in 𝓝[>] 0, ∀ size, ∀ᶠ j₂ in atTop, ∃ n R, IsPolytope R ∧ R ∘ C.total.val n ∈ Set.Icc 0 majorant ∧
    ∀ a 𝓛 (Φ : A.FarTestFamily a 𝓛), Φ.first = first a → ∃ p, ∀ᶠ H in polars C.Top, (∃ δ > (0 : ℝ), δ • majorant ≤ H.1) →
    ∀ F : C.Frame ![C.polytope Θ r j₂ + R ∘ C.total.val n, C.polytope Θ r j + R₁ ∘ C.total.val n₁] H, F.Has p → ∀ e : F.frame.r₁ = r₁, F.frame.IsFull →
    ∃ᶠ q₂ in atTop, ∃ q' > 0, ∀ᶠ η' in 𝓝[>] 0, ∀ᶠ κ in atTop, ∀ 𝔅 : AssembledFrameData F g κ a (e ▸ π) size letters (|A.y₁| + 1) K ε cost η,
      𝔅.𝒬.M.q = q ∧ 𝔅.𝒬.M.q' = q' * q₂ * q ∧ 𝔅.𝒬.M.η = η' ∧ 𝔅.𝒬.q₂ = q₂ → ∃ P : 𝔅.Placing δ m, (∀ s, P.terms s = (offer s a).terms wish k) ∧ ∀ s ∈ T, ∀ u : ℝ, |u - s| < S.w →
        least ≤ Fibres.cutoffAt G.n C.bandData.ρ s u → C.Nearby (|A.y₁| + 1) s u (P.Lifts S s) := by
  obtain ⟨N, sited⟩ := Prime.Interior.exists_sited (2 * Grand.frank G.n - 1 + (2 * Grand.frank G.n - 2) + 1 + 1 + 1 + 1 + 1 + 1 + 1)
  refine (lift_scores_bound G N).mono fun C h _ Θ risen ins 𝔸 g S A T least pos => (h Θ risen g S A T least pos).mono fun δ ⟨k₀, k0, o, depth, h⟩ => ?_
  have few (a : ℝ) {b : ℝ} (p : 0 < b) : ∀ᶠ r in 𝓝[>] 0, 0 < r ∧ a * r ≤ b :=
    eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (((continuous_const_mul a).tendsto' 0 0 (mul_zero a)).eventually_le_const p))
  obtain ⟨⟨M, h, big⟩, B, passes⟩ := And.intro (h.and (eventually_gt_atTop (C.dim + o + δ.W))).exists (Prime.Ends.exists_passes C.dim)
  obtain ⟨q₀, h, sited, room⟩ := ((h (M + B) le_self_add).and ((sited k₀ k0 (M + M) (by omega) o M (le_self_add.trans_lt big) (M + B) le_self_add).and
    (eventually_ge_atTop (M + B + 1 + (2 * C.dim + 2 + Prime.Term.labelCount C.dim))))).exists
  obtain ⟨sides, weights⟩ := (eventually_all.2 fun k => tendsto_natCast_atTop_atTop.eventually_ge_atTop |liftWeight C.dim k|).exists
  have q0 : 0 < q₀ := by omega
  refine ⟨(M + B : ℕ), Nat.cast_nonneg _, (q₀ : ℚ≥0)⁻¹, ⟨by positivity, Nat.cast_inv_le_one _⟩, (h.and (eventually_gt_atTop 0)).mono fun r ⟨⟨D₂, c₂, h⟩, r0⟩ β β0 drift => ?_⟩
  obtain ⟨ρ, ρ0, bulges⟩ := C.exists_extraPolytope ins Θ r0
  obtain ⟨lift, ⟨l0, l1⟩, h⟩ := h _ (ρ0 _ c₂)
  filter_upwards [h, few 2 one_pos] with k h ⟨pos, half⟩
  obtain ⟨α, ⟨α0, α1⟩, -, fine⟩ := ((few 1 one_pos).and (few (24 * (2 ^ (C.dim + 1) * (M + M + 2) : ℕ)) (show 0 < β * k * lift by positivity))).exists
  rw [one_mul] at α1
  obtain ⟨x, ⟨x0, x1⟩, -, near⟩ := ((few 1 one_pos).and (few (|drift| * ((k + sides) * (4 * (C.dim + 1) ^ (C.dim * q₀ + 2)))) α0)).exists
  obtain ⟨t, h, t0, short⟩ := ((h α ⟨α0, α1⟩).and ((eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat (C.dim + 2 : ℝ)).eventually_le_const (half_pos x0)))).exists
  refine ⟨α, α0, (h.and bulges).mono fun j ⟨h, twoFactorBound⟩ offer => ?_⟩
  obtain ⟨D₁, c₁, h⟩ := h offer
  obtain ⟨μ₁, h, μ0⟩ := ((h _ (ρ0 _ c₁)).and eventually_mem_nhdsWithin).exists
  obtain ⟨θ₁, h, ⟨u₁, p₁, sited⟩, ⟨θ0, narrow⟩, -, less⟩ := (h.and ((sited t t0 μ₁ μ0).and ((few q₀ one_pos).and (few 2 x0)))).exists
  obtain ⟨P₁, on₁⟩ := twoFactorBound D₁ c₁ u₁ p₁ 1
  obtain ⟨⟨wish, h⟩, n₁, R₁, poly, e₁⟩ := And.intro (h P₁) P₁.polytope
  refine ⟨wish, n₁, R₁, poly, ?_⟩; rw [← e₁]; refine ⟨P₁.mem, fun first r₁ => ?_⟩
  obtain ⟨i, sited, c, stride⟩ := ((sited r₁).and (passes (r₁ + 1))).exists
  have often {n : ℕ} (p : 0 < n) : ∃ᶠ q in atTop, 0 < q ∧ n ∣ q := frequently_atTop.2 fun a => ⟨n * (a + 1), by nlinarith only [p], by positivity, dvd_mul_right ..⟩
  let π : TestConstants C.dim r₁ :=
    { Δ := ⟨B, i, c, stride⟩, q := q₀ * 2 ^ i, count := M + M, k, α, Λ := 4 * (C.dim + 1) ^ (C.dim * q₀ + 2), drift, lift, sides, pos := ⟨pos, by positivity, α0, α1⟩
      fine := lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_right _ i.two_pow_pos), lift_mem := ⟨l0, l1⟩ }
  refine (often (show 0 < q₀ * 2 ^ i * (q₀ * (k₀ * t)) by positivity)).mono fun q ⟨q1, both⟩ => ?_
  have dvd := dvd_of_mul_right_dvd both
  refine ⟨π, ⟨rfl, rfl, by simp only [π]; push_cast; field_simp⟩, rfl, fine, dvd, fun K one =>
    (h first π ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, dvd, dvd_of_mul_left_dvd both⟩ K one).mono fun cost h η _ letters => ?_⟩
  filter_upwards [h, few (cost * 4 * π.stiff K + k * K) (show 0 < k * (α / 256) by positivity),
    few (16 * cost * π.stiff K * (cost + 1 + 1 + π.stiff K) * (2 * π.Λ)) (show 0 < α / 128 by positivity)] with ε h ⟨_, small⟩ ⟨_, flat⟩ size
  obtain ⟨μ₂, h, sited⟩ := (h.and sited).exists
  obtain ⟨θ₂, h, u₂, p₂, sited⟩ := (h.and sited).exists
  filter_upwards [h size, bulges] with j₂ h twoFactorBound
  obtain ⟨P₂, on₂⟩ := twoFactorBound D₂ c₂ u₂ p₂ 0
  obtain ⟨n₂, R₂, poly, e₂⟩ := P₂.polytope
  refine ⟨n₂, R₂, poly, ?_⟩; rw [← e₂]; refine ⟨P₂.mem, fun a 𝓛 Φ e => (h P₂ a 𝓛 Φ e).imp fun p h => ?_⟩
  filter_upwards [h, on₁, on₂, Near.Top.eventually_deg (Near.Top.plus_legs C).1.1, Near.Top.eventually_deg (Near.Top.plus_legs C).2.1] with H h on₁ on₂ fast slow strict F has e full
  subst e
  obtain ⟨⟨O₁, ⟨s₁⟩, v₁⟩, O₂, ⟨s₂⟩, v₂⟩ := And.intro (on₁ F rfl) (on₂ F rfl)
  obtain ⟨⟨u, u0, sited⟩, ν, pad⟩ := And.intro (sited F.frame.r₂) (F.exists_padded fast slow)
  refine (often (show 0 < q₀ * (k₀ * t) * u₁ * u₂ by positivity)).mono fun q₂ ⟨q2, all⟩ => ⟨u, u0, ?_⟩
  filter_upwards [h strict F has rfl full O₁ O₂ q₂ q2 all, sited (u * q₂ * q) (by positivity) ⟨_, mul_assoc ..⟩] with η' h sited
  refine h.mono fun κ h 𝔅 ⟨eq, eq', eη, e₂⟩ => ?_
  have offset : θ₁ + (C.dim + 2) / t ≤ x := by linarith only [less, short]
  choose Z extra padded using sited (𝒬 := 𝔅.𝒬) (π := π) (β := F.L) ⟨rfl, rfl, eq', eη, rfl, rfl⟩ ⟨rfl, (M.add_sub_cancel_left B).ge, rfl, dvd.mul_left _⟩
    ⟨le_trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left offset (by simp only [π]; positivity)) near, offset.trans (one_mul x ▸ x1)⟩ s₁ s₂ (fun n => ⟨v₁ n, v₂ n⟩) pad.wide
    (tendsto_fst.comp (F.lim.mono_right curry_le_prod))
  replace padded x : F.IsPadded (Z x).f.ν := padded x ▸ pad.add _
  let P := 𝔅.placing δ Z padded ⟨le_add_self.trans_lt big, rfl⟩ room rfl ((mul_comm ..).trans_le narrow) (fun s => (offer s a).terms wish k) depth
    (add_nonneg (smul_nonneg r0.le (Θ.Q_nonneg _ j)) P₁.mem.1)
  have ε0 : 0 < 2 * k / ε + 2 := by positivity
  exact ⟨P, fun _ => rfl, fun s mem u close large => ((tendsto_id.atTop_div_const ε0).eventually
    (h 𝔅 ⟨eq, eq' ▸ (dvd_mul_left ..).mul_right q, eη, e₂⟩ Z P ⟨rfl, padded, rfl, rfl⟩ rfl (fun _ => rfl) s mem u close large)).mono fun _ h => h.mono fun _ => .imp fun _ => .imp_right
      fun h w narrow => AssembledFrameData.Placing.HasWeightedLifts.lifts (h w narrow) ⟨fun n => (mul_le_of_le_one_right (abs_nonneg _) half).trans (weights n), (mul_comm ..).trans_le small,
        le_of_eq_of_le (by ring) flat⟩⟩

end FormsAsCovers.Summit.Main
