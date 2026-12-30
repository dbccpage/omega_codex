import Gln.GaussianModel.RankTwo.SignComparison.Twist.Width.RuzsaInequality
import Gln.GaussianModel.RankTwo.SignComparison.Twist.Width.RotationInvariance
import Gln.GaussianModel.RankTwo.SignComparison.Twist.CompleteLattice
import Gln.GaussianModel.RankTwo.SignComparison.Twist.LocalBound.Defs

noncomputable section
namespace RankTwoForms.Same.Twist.Width
open GaussianFoundations GaussianFoundations.Galois Maass Points Heights Heights.Complete Heights.ExactFrameFilter Component ValuedField Filter Topology

theorem hull_le {K : Lin} [Tensor K] [ValuedField K] {P : Type} {𝓢 : Surface K P} (𝓕 : Frames 𝓢) [Counted 𝓢] {τ : Kind} (v : τ.Valid) {U : Set Lattices.Lat}
    (u : MeasurableSet U) {c ε : ℝ} (p : 0 < c) (h : ∀ Λ ∈ U, density τ.a τ.b τ.k (τ.m Λ) ≤ c) (e : 0 < ε) :
    ∃ η > 0, ∀ᶠ N in tame 𝓕 τ.a τ.b, ∀ J ≤ N.lat, N.share 𝓢.g (fun _ => τ.k) J ≤ η →
      letI w := 𝓢.w.restrict (𝓢.plane ⁻¹' U); letI m z := τ.m (𝓢.plane z)
      w.lenHull (2 * (c * N.κ)) J (N.vanish m) / N.rank ≤ c * N.κ * (N.share w m J + ε) := by
  let σ : Kind := { τ with m := τ.m.restrict U }
  have eq (Λ) : σ.m Λ = U.indicator τ.m Λ := τ.m.restrict_apply u Λ
  have v' : σ.Valid := ⟨v.a, v.b, fun Λ => (Set.indicator_nonneg (fun _ _ => v.m _) _).trans (eq Λ).ge, v.k⟩
  obtain ⟨η, η0, H⟩ := len_le_points 𝓕 v' p.le (fun Λ l => by by_cases m : Λ ∈ U <;> simp_all [σ]) (show 0 < c * (ε / 3) by positivity)
  refine ⟨η, η0, ?_⟩
  filter_upwards [H, tame_le (𝓕.eventually_exists (τ := σ) v' ((𝓕.eventually_holds σ η0).and (𝓕.eventually_holds σ (show 0 < ε / 3 by positivity))))]
    with N H ⟨R, _, ⟨n, r⟩, _, r'⟩ J j g
  have := r.le; have := r.within; have := n.κ_pos; have := n.rank_pos
  have zero {J} (j : J ≤ N.lat) (z) : len J (twist 0 N.lat ⊔ sub (N.kernel z)) = 0 := by rw [twist_zero]; exact (len_eq_zero (by within)).2 (le_sup_of_le_left j)
  have share {J} (j : J ≤ N.lat) : N.share 𝓢.w (fun z => σ.m (𝓢.plane z)) J = N.share (𝓢.w.restrict (𝓢.plane ⁻¹' U)) (fun z => τ.m (𝓢.plane z)) J := by
    simp only [Space.share, Weight.lenShare, Weight.restrict_apply]
    congr 2; ext z
    by_cases m : 𝓢.plane z ∈ U
    · rw [Set.indicator_of_mem (by exact m)]; simp only [Space.vanish, vanish, eq, Set.indicator_of_mem m]
    · rw [Set.indicator_of_notMem (by exact m)]; simp only [Space.vanish, vanish, eq, Set.indicator_of_notMem m, zero j]
  have : N.share 𝓢.w (fun z => (0 : Level) (𝓢.plane z)) J = 0 := by
    simp only [Space.share, Weight.lenShare, Space.vanish, vanish, MeasureTheory.SimpleFunc.coe_zero, Pi.zero_apply, zero j]; simp
  replace H := H R r J j (by rwa [Frame.defect, this, zero_add])
  have small := (n.points_le 𝓢 _ _ R).trans r'.defect
  rw [share j] at H; rw [share r.le] at small
  rw [div_le_iff₀ n.rank_pos]
  grw [Weight.lenHull_le_add_len _ _ J R _, Weight.lenHull_le_mul _ _ R _, n.len_eq, H, n.lenShare_eq, small]
  linarith

variable {Ω E : Lin} [Tensor Ω] [GaussianFoundations.Complete Ω] [Tensor E] [GaussianFoundations.Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {ℋ : Huge S j}
  {𝓢 : Surface ℋ.K ℋ.Q.toSample.P} (F : ℋ.Fits 𝓢) {a b ε : ℝ} {w : LegTurn} (F' : 𝓢.Fits (ℋ.Q.turn w))
include F F'

omit [GaussianFoundations.Complete E] [IsRich E] in
theorem eventually_whole {q : _ → Prop} (h : ∀ᶠ V in cuttingBlockFilter 𝓢 0, q V) : ∀ᶠ A in atTop, ∀ᶠ p in whole A, q ((ℋ.Q.turn w).plain (Descent.blocksOf p A 0), A) := by
  have t : Tendsto (fun x => (knife (ℋ.Q.turn w) 0 x, x.1)) shapes (cuttingBlockFilter (Q := ℋ.Q.toSample) 𝓢 0) := by
    simp only [cuttingBlockFilter, tendsto_inf, tendsto_iInf, tendsto_principal]
    exact fun ε e => have h := isCuttingBlock_turn (i := 0) w F.fits F' e
      ⟨⟨h.mono fun _ h => h.1, fun y p => h.mono fun _ h => h.2.adds fun k => ⟨p k, (add_assoc ..).ge⟩⟩, fun c p => eventually_hasWideGeneratingCuts_turn w F.fits (F.w_eq ▸ ℋ.Q.ruled) p e⟩
  filter_upwards [eventually_curry_iff.1 (t.eventually h), eventually_gt_atTop 0] with A h p
  refine eventually_map.2 (h.mono fun x h => ?_)
  simpa [Descent.blocksOf, blocks, div_div_cancel₀ p.ne', knife, edge] using h

theorem wide (p : 0 < a) (q : 0 < b) {n} (g : Gives n ![b, a]) (e : 0 < ε) : ∀ᶠ A in atTop, ∀ᶠ x in whole A, ∀ θ > 0, ∀ᶠ ζ in 𝓝[>] 0, ∀ᶠ d in seeds ℋ,
    ∀ᶠ T in F.frames.frames ζ ζ, (block ℋ n d.pair * T.toSample₂ * (ℋ.Q.turn w).plain (Descent.blocksOf x A 0)).BalancedAt 𝓢.w θ ε (A * a * T.κ) := by
  have R := ready F (knives_neBot F)
  filter_upwards [eventually_whole F F' (R.flat_knife (pair_pos p q) (half_pos e) 0), eventually_gt_atTop 0] with A h A0
  refine h.mono fun x h θ t => ?_
  have : ∀ᶠ X in F.frames.late a b, (X.1 * (ℋ.Q.turn w).plain (Descent.blocksOf x A 0)).BalancedAt 𝓢.w θ ε (A * a * X.2) := by
    filter_upwards [R.exists_flat (pair_pos p q) h t (half_pos e), frameFilter_le_pads eventually_pos] with X ⟨Y, y, h⟩ ⟨_, _⟩
    have : 0 ≤ A * a * X.2 := by positivity
    exact add_halves ε ▸ h (y.balancedAt (half_pos t) this) (half_pos e).le this
  filter_upwards [eventually_bind.1 (F.frames.closed p q this), eventually_mem_nhdsWithin] with ζ h (z : 0 < ζ)
  replace h := tendsto_block F (knives_neBot F) g (pair_pos z z) (𝒳 := {X | _}) (by rw [show ![b, a] + ![ζ, ζ] = ![b + ζ, a + ζ] by simp]; exact h)
  exact (ExactFrameFilter.tendsto_pair.eventually (eventually_curry_iff (p := fun x => ∀ᶠ X in late 𝓢 ![ζ, ζ], (block ℋ n x * X.1, X.2) ∈ _) |>.2 h)).mono
    fun d h => Complete.tendsto_pair.eventually h

theorem _root_.RankTwoForms.Same.Twist.hasWidths [Counted 𝓢] : HasWidths (ℋ.Q.turn w) F.frames (seeded ℋ) := by
  intro τ U μ Λ₀ ε v k u μ0 lt Λ0 e
  have ⟨a0, b0, _, _⟩ := v
  obtain ⟨t, ⟨t0, t1⟩, le⟩ : ∃ t ∈ Set.Ioc (0 : ℝ) (1 / 4), ∀ Λ ∈ U, τ.m Λ + 4 * t * μ ≤ μ := by
    have : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x ∈ τ.m '' U, x + 4 * t * μ < μ := (τ.m.finite_range.subset (Set.image_subset_range ..)).eventually_all.2 <| by
      rintro _ ⟨Λ, m, rfl⟩; exact ExactFrameFilter.small (fun t => τ.m Λ + 4 * t * μ) μ (by simpa using lt Λ m)
    exact (Eventually.and (Ioc_mem_nhdsGT (by simp)) this).exists.imp fun t h => ⟨h.1, fun Λ m => (h.2 _ ⟨Λ, m, rfl⟩).le⟩
  obtain ⟨A', A0, large⟩ : ∃ A' > 0, μ + τ.a = t * A' := ⟨(μ + τ.a) / t, by positivity, by field_simp⟩
  replace e : ∃ δ > 0, 3 * δ * Λ₀ / t = ε := ⟨ε * t / (3 * Λ₀), by positivity, by field_simp⟩
  obtain ⟨ε, e, rfl⟩ := e
  have z : 0 < t * μ := by positivity
  have : 0 < 1 - t := by linarith
  have g := gives_floor (pair_pos A0 z · |>.le)
  refine ⟨Λ₀ / (μ * t), by positivity, ?_⟩
  filter_upwards [wide F F' A0 z g e, eventually_gt_atTop 0] with A h _
  filter_upwards [h] with p h
  filter_upwards [Ioc_mem_nhdsGT z] with θ ⟨θ0, θ1⟩
  obtain ⟨η, η0, up⟩ := hull_le F.frames (τ := ⟨τ.a + A', τ.b + t * μ, τ.m + θ, τ.k⟩) ⟨by positivity, by positivity, fun Λ => add_nonneg (v.m Λ) θ0.le, v.k⟩ u
    (c := (1 - t) * μ * A') (by positivity) (fun Λ m => by
      have := le Λ m; have : 0 ≤ τ.m Λ := v.m Λ
      change (τ.m Λ + θ + (τ.a + A') - τ.k)⁺ * (τ.m Λ + θ + (τ.b + t * μ) - τ.k)⁺ ≤ _
      refine (mul_le_mul (b := (1 + t) * A') (d := (1 - 2 * t) * μ) (sup_le (by linarith) (by positivity)) (sup_le (by linarith) (by linarith)) (posPart_nonneg _)
        (by positivity)).trans ?_
      linarith [show 0 ≤ t * t * μ * A' by positivity]) (mul_pos e θ0)
  replace up := eventually_map.1 (eventually_copies.1 (copies_le_tame F (a := τ.a + A') (b := τ.b + t * μ)
    ((show ![τ.b, τ.a] + ![t * μ, A'] = ![τ.b + t * μ, τ.a + A'] by simp) ▸ (gives_floor (pair_pos a0 b0 · |>.le)).add g) (by positivity) (by positivity) up))
  refine ⟨_, lt_min (mul_pos e θ0) η0, (eventually_after _).2 ((h θ θ0).mono fun ζ h => eventually_copies.2 (eventually_map.2 ?_))⟩
  filter_upwards [h, up] with d h up X eq x
  filter_upwards [h, Complete.eventually_valid] with T h o off Y y small
  rw [le_min_iff] at small
  obtain ⟨e₁ : X.toSample₂ = _, e₂ : X.κ = _⟩ := Prod.ext_iff.1 eq
  refine le_pairHull _ x o off (C := block ℋ (fun i δ => ⌊![t * μ, A'] i / δ⌋₊) d.pair) (r' := (1 / 2) ^ (⌊t * μ / d.δ⌋₊ + ⌊A' / d.δ⌋₊))
    (by simp [Descent.blocksOf, blocks]) (by simp [block, blocks, pow_add]) h y ((x.points_le 𝓢 _ _ Y).trans small.1)
    ((x.gauss_le 𝓢 _ _ Y).trans small.2) (fun N n => up N ?_) (by linarith) (by fun_prop) (by and_intros <;> positivity)
  simp only [n, e₁, e₂, Seed.frame, block_add, mul_assoc]

end RankTwoForms.Same.Twist.Width
