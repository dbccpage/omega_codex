import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.SecondLift.RegularKernel
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Statement
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SaturatedChains.StepEmbedding
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.DefinableSubspaces.SmallTwistBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Spans.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.SingleSlice.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.Rounding.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.SecondSlices.SliceSum

namespace FormsAsCovers.Summit.Products

open Grand Grand.Limit RamanujanBound Filter Topology Finset Products.Lat Products.Lat.Stage First

section

variable {P ι : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {W : Stage F} {𝒟 : Family W} {g G : Point}
  {I J : W.Part} {𝓢 : Profiles} {U : Setup F}

theorem First.HasLifts.eventually_lifted {θ m N c ν} (h : HasLifts F θ m N c ν) (E : Stage F) (le : g + m • θ • First.ray ≤ G) (σ) :
    ∀ᶠ n in F.𝒰, lifted (ν σ n) (E.sheaf n).cx (F.deg g n) / E.unit n ≤ 1 + (∑ k, |c k|) * Sub.size (⊤ : E.Sub) (G + 1) := by
  obtain ⟨_, ⟨L⟩⟩ := h.out E
  filter_upwards [((Sub.tendsto_size (G + 1) (⊤ : E.Sub)).const_mul (∑ k, |c k|)).eventually_le_const (lt_one_add _)] with n near
  have pos σ : 0 ≤ lifted (ν σ n) (E.sheaf n).cx (F.deg g n) / E.unit n := by
    let S := (E.sheaf n).twist _ (F.convex_deg g n)
    have := (L.isHeart σ n).rankOf_id (F.convex_deg ..) S
    rw [(E.sheaf n).hilbert_twist, Near.Second.rankOf_eq _ _ S.cx.2 S.cx.2] at this
    exact div_nonneg (le_of_le_of_eq ((L.ρ σ n).nonneg _) this) (E.pos n).le
  have sum := h.sum n ((E.sheaf n).twist _ (F.convex_deg g n)).cx
  rw [show GradedComplexes.hilbert _ = _ from (E.sheaf n).hilbert_twist (F.convex_deg g n)] at sum
  refine (single_le_sum (fun σ _ => pos σ) (mem_univ σ)).trans (le_trans ?_ near)
  rw [← sum_div, term_top, ← mul_div_assoc, sum_mul]
  refine div_le_div_of_nonneg_right (sum.trans_le (sum_le_sum fun k _ => ?_)) (E.pos n).le
  obtain ⟨t, rfl⟩ := exists_add_of_le ((add_le_add le_rfl (nsmul_le_nsmul_left (fun _ => by simp) k.2 : (k.1 + 1) • θ • First.ray ≤ _)).trans le)
  refine le_of_eq_of_le (congrArg _ (.trans (congrArg (E.sheaf n).hilbert ?_) ((E.sheaf n).hilbert_eq (F.convex_deg (g + (k.1 + 1) • θ • First.ray) n))))
    (mul_le_mul (le_abs_self _) ?_ ENNReal.toReal_nonneg (abs_nonneg _))
  · rw [F.deg_add, ← Nat.cast_smul_eq_nsmul ℚ≥0 _ (θ • _), deg_smul (k.1 + 1 : ℕ), NNRat.cast_natCast, Nat.cast_smul_eq_nsmul]; exact add_comm ..
  · rw [add_assoc _ t, F.deg_add _ (t + 1)]
    refine Bridges.dim_le (E.isTame.regular n) (F.convex_deg ..) ?_
    rw [add_sub_cancel_left]; exact Bridges.isAmpleDegree_deg F (fun _ => by simp) n

theorem concave_φ [fits : U.Fits 𝒟] {τ : 𝓢.Ψ → ι → Transport.Test H} (mean : ∀ ⦃ψ n p χ⦄, 𝓢.IsMean (n := n) ψ p χ → τ ψ = ∑ i, p i • τ (χ i))
    (b : ∀ ψ, F.Bounds U.w (τ ψ) U.A) {ε} (pos small) (h : 𝒟.Def g I) : 𝓢.Concave fun ψ => Deform.φ 𝒟 ⟨U, τ ψ, b ψ, ε, pos, small⟩ g I := fun ψ _ _ χ k =>
  Deform.sum_φ_le ⟨U, τ ψ, b ψ, ε, pos, small⟩ (fits := fits) (b <| χ ·) (fun i _ => 𝓢.nonneg k i) (𝓢.sum k) (mean k) h

theorem slice_greatest [Nonempty 𝓢.Ψ] {τ : 𝓢.Ψ → ι → Transport.Test H} {q A β} (mean : ∀ ⦃ψ n p χ⦄, 𝓢.IsMean (n := n) ψ p χ → τ ψ = ∑ i, p i • τ (χ i))
    (b : ∀ ψ, F.Bounds (grid q 1 1 1) (τ ψ) A) (suits : 𝒟.Suits U q) (one : 1 ≤ g .slow) (i : 𝒟.Def g I) (j : 𝒟.Def g J) (pos : 0 < β) :
    letI Z ψ := I.test (τ ψ) q g - J.test (τ ψ) q g; 𝓢.Slice (1 / 2) fun χ => ∀ ψ, |Z ψ| ≤ |Z χ| + β := by
  let Z ψ := I.test (τ ψ) q g - J.test (τ ψ) q g
  obtain ⟨e, far⟩ := Finite.exists_le fun x : Iic q × Iic q => letI o := grid q x.1 x.2 0; gap (g + o) (𝒟.span o I) (𝒟.span o J)
  obtain ⟨_, h⟩ := Profiles.exists_slice (g := fun (_ : Unit) ψ => -|Z ψ|) (fun _ ψ n p χ k => by
      simp only [mul_neg, sum_neg_distrib, neg_le_neg_iff]
      refine le_of_eq_of_le (congrArg _ ?_) ((abs_sum_le_sum_abs (fun i => p i * Z (χ i)) _).trans_eq (sum_congr rfl fun i _ => by rw [abs_mul, abs_of_nonneg (𝓢.nonneg k i)]))
      simp only [Z, mean k, Part.test_sum (suits.fine.plain i) fun i _ => b (χ i), Part.test_sum (suits.fine.plain j) fun i _ => b (χ i), mul_sub, sum_sub_distrib])
    (fun _ ψ => neg_le_neg (suits.test_near one (b ψ) i j fun a x b y => far (⟨a, mem_Iic.2 x⟩, ⟨b, mem_Iic.2 y⟩))) pos one_half_pos
  exact h.mono fun χ h ψ => by linarith [h () ψ]

end

variable (d : ℕ) [NeZero d] {θ : ℚ≥0} (step : 1 ≤ θ) (m N : ℕ)
include step

set_option maxHeartbeats 600000 in
theorem exists_signal_le : ∃ (B : ℝ) (G : Point) (κ : Type) (_ : Fintype κ) (w : κ → ℝ) (t : κ → Point), 0 ≤ B ∧ ∑ i, w i = 1 ∧
    ∀ r : ℕ, ∀ᶠ q in atTop, ∀ A, ∃ C₀ ≥ (1 : ℝ), ∀ᶠ ε in 𝓝[>] 0,
    ∀ {P ι : Type} [Divisors P] {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {𝓢 τ₁ t₂ τ₂ β c ν}, F.r₁ = r → F.IsFull → HasRoofs X F.n₀ →
      HasPieces F 𝓢 τ₁ t₂ τ₂ β q C₀ ε → 0 < β → (∀ ψ, F.Bounds (grid q 1 0 1) (τ₁ ψ) A) →
      IsAffineTestFamily F 𝓢 τ₁ t₂ τ₂ → HasLifts F θ m N c ν → ∀ e ≤ d, ∀ C, ∀ᶠ δ in 𝓝[>] 0, ∀ E : Stage F, IsCone E e C δ → IsWellBehaved ν E t₂ →
        ∀ ψ, ∃ S : κ → ℝ, (∀ i, Tendsto (signal ν E (τ₂ ψ) (t i)) F.𝒰 (𝓝 (S i))) ∧ |∑ i, w i * S i| ≤ β * B * (1 + (∑ k, |c k|) * Sub.size (⊤ : E.Sub) G) := by
  obtain ⟨b, bundles⟩ := exists_bounds d
  obtain ⟨g, one, seconds⟩ := Products.Second.exists_seconds b step m N
  have f := b.pos; have twoFactorBound := Steps.one_le_twoFactorBound b.C
  obtain ⟨B, eq⟩ : ∃ B, 6 * Lat.Second.bulk d (b.C 1) * (2 * (|b.C 1| + 1) ^ 2) = B := ⟨_, rfl⟩
  have Bp : 0 ≤ B := by have := Lat.Second.one_le_bulk d (b.C 1); rw [← eq]; positivity
  let G := g + Dir.two.by 1 + m • θ • First.ray
  refine ⟨Steps.twoFactorBound b.C * (10 * B * (2 * b.size ^ 2 + 1) + 11) / (∑ j, b.f j) ^ 2, G + 1, Fin (d + 1) × Fin (d + 1), inferInstance, fun x => b.f x.1 * b.f x.2 / (∑ j, b.f j) ^ 2,
    fun x => g + Dir.one.by x.1.1 + Dir.two.by x.2.1, by positivity, by rw [← sum_div, Fintype.sum_prod_type, ← sum_mul_sum, ← sq, div_self (by positivity)], fun r => ?_⟩
  choose! n embeds using fun t => b.exists_embeds (t := t) r (μ := (4 * (d + 1))⁻¹) (by positivity)
  filter_upwards [eventually_gt_atTop (Generic.side d (r + 5) 0 + (r + 5))] with q₁ wide₁ A₁
  obtain ⟨Λ₁, one₁, scale⟩ := Generic.exists_isHuge d r q₁ b.C (fun r _ _ => 3 * 2 ^ (r + 1)) A₁ n wide₁
  refine ⟨Λ₁ ^ 30, one_le_pow₀ one₁, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT (show 0 < 1 / Λ₁ ^ 30 by positivity)] with ε ⟨εp, tiny⟩
  rw [le_div_iff₀' (by positivity)] at tiny
  intro P ι _ X H F 𝓢 τ₁ t₂ τ₂ β₀ c ν first full roofs pieces β₀p b₁ tests lifts e low C
  obtain ⟨β, eqβ, βp⟩ : ∃ β, β₀ * Steps.twoFactorBound b.C = β ∧ 0 < β := ⟨_, rfl, by positivity⟩
  obtain ⟨K, K', good, good', both⟩ := bundles F
  obtain ⟨Λ, big, seconds⟩ := seconds good good' both full lifts
  obtain ⟨q, pieces, ⟨A, bounds⟩, seconds, wide⟩ := (pieces.and_eventually (tests.bounds.and (seconds.and (eventually_gt_atTop (Steps.breadth d (F.r₁ + F.r₂ + 5)))))).exists
  replace wide := Steps.wide_of_span (F.span_grid (a := 1) (s := 1) wide.pos) wide
  replace wide₁ := Generic.wide_of_side (F := F) (w := grid q₁ 1 0 1) (first ▸ F.span_flat) wide₁
  let U : Setup F := ⟨b.C, fun r _ _ => 3 * 2 ^ (r + 1), grid q₁ 1 0 1, fun i x y => by simp [grid, x, y], by
    rw [show grid q₁ 1 0 1 .one = (q₁ : ℚ≥0)⁻¹ by simp [grid]]; exact mul_inv_le_one_of_le₀ (mod_cast wide₁.le) (by simp), A₁⟩
  replace scale := scale U first rfl rfl rfl rfl
  have suits E : (K.both K' E).Suits U q := ⟨K.isFine_both K' E, List.forall_mem_cons.2 ⟨(both E).1.isReg, List.forall_mem_singleton.2 (both E).2.isReg⟩, wide⟩
  have fits E : U.Fits (K.both K' E) := ⟨(suits E).fine, (both E).1.isReg⟩
  have fits' E : U.Fits (K.family E) := ⟨K.isFine (by simp) E, (good.family E).isReg⟩
  replace embeds t l E : (K.both K' E).Embeds .one (4 * (d + 1))⁻¹ t (n t) := embeds t l (x := F.first) (suits E).fine (both E).1 first
  have small := (scale.small εp tiny).2.2.2
  obtain ⟨q', fine, treats⟩ := small_slice U full roofs scale (both · |>.1) εp tiny pieces β₀p eqβ wide b₁ (bounds · |>.2.2) (fun _ _ _ _ h => (tests.mean h).1) (suits · |>.reg) embeds εp.le small
  obtain ⟨γ, γp, treats⟩ := treats Λ (by linarith)
  let Δ ψ : Deform F := ⟨U, τ₁ ψ, b₁ ψ, ε, εp.le, small⟩
  have : ∀ ψ E, (Δ ψ).Fits (K.both K' E) := fun _ => fits
  have : ∀ ψ E, (Δ ψ).Fits (K.family E) := fun _ => fits'
  obtain ⟨k, ω, mesh, γ, γp, total⟩ := Lat.Second.exists_total (Δ := Δ) (β := 10 * β) (fun _ => rfl) suits (fun t l => ⟨_, embeds t l⟩) one fine big γp (by positivity) εp (bounds · |>.2.2)
    (fun _ _ _ => concave_φ (U := U) (fun _ _ _ _ h => (tests.mean h).1) _ _ _) fun l mem _ _ _ _ _ _ _ => treats one mem
  filter_upwards [seconds wide e low C (q' * q) k ω mesh γ γp] with δ seconds E cone ⟨D, lies, quiet⟩ ψ
  replace seconds := seconds E cone D lies 𝓢 Δ fun _ _ _ => concave_φ (U := U) (fun _ _ _ _ h => (tests.mean h).1) _ _ _
  have : Nonempty 𝓢.Ψ := ⟨ψ⟩
  have lim (S : Products.Second.Seconds K K' b ν D E g q k ω γ) ψ : ∃ T : Fin (d + 1) × Fin (d + 1) → ℝ,
      (∀ x, Tendsto (signal ν E (τ₂ ψ) (g + Dir.one.by x.1.1 + Dir.two.by x.2.1)) F.𝒰 (𝓝 (T x))) ∧
        (S.J true k).test (τ₂ ψ) q g - (S.J false k).test (τ₂ ψ) q g = ∑ x, b.f x.1 * b.f x.2 * T x := by
    choose T x y using fun σ => S.top σ ((bounds ψ).2.2 (τ₂ ψ) (by simp))
    refine ⟨fun x => T true x.1 x.2 - T false x.1 x.2, fun i => ((x ..).sub (x ..)).congr fun n => by simp only [signal, map_sub, sub_div], ?_⟩
    simp only [Fintype.sum_prod_type, mul_sub, sum_sub_distrib]; linarith [y true, y false]
  obtain ⟨S₀, -⟩ := seconds _ (.true ψ one_half_pos.le)
  obtain ⟨S, slice⟩ := seconds _ (slice_greatest (fun _ _ _ _ h => (tests.mean h).2) (fun ψ => (bounds ψ).2.2 (τ₂ ψ) (by simp)) (suits _) one.ge
    (S₀.isDef true k) (S₀.isDef false k) βp)
  have size σ t (l : t ≤ 1) := S.size σ t (lifts.eventually_lifted (G := G) E (add_le_add (add_le_add le_rfl (Pi.single_mono _ l)) le_rfl) σ)
  have large : 1 ≤ 1 + (∑ k, |c k|) * Sub.size (⊤ : E.Sub) (G + 1) :=
    le_add_of_nonneg_right (mul_nonneg (by positivity) ((Sub.size_bot _).ge.trans (Sub.size_mono _ bot_le)))
  generalize 1 + (∑ k, |c k|) * Sub.size (⊤ : E.Sub) (G + 1) = s at size large ⊢
  obtain ⟨χ, best, h⟩ := total (m := 2 * (b.size ^ 2 * s)) S (fun ψ => ⟨(bounds ψ).2.1, quiet ψ⟩) slice fun σ => by
    have := size σ 0 zero_le_one
    rw [Dir.by, Pi.single_zero, add_zero, (S.isDef ..).span_zero (suits _).fine] at this
    rw [Lat.Second.outer, Family.span_bot]; linarith [size σ 1 le_rfl]
  obtain ⟨T, x, y⟩ := lim S χ
  obtain ⟨T', x', y'⟩ := lim S₀ χ
  rw [y, funext fun i => tendsto_nhds_unique (x i) (x' i), ← y'] at h
  obtain ⟨T, x, y⟩ := lim S₀ ψ
  refine ⟨T, x, ?_⟩
  simp only [div_mul_eq_mul_div, ← mul_div_assoc, ← sum_div, ← y, abs_div, abs_sq]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  simp only [U, eq] at h
  rw [← mul_assoc β₀, eqβ]
  linarith [best ψ, mul_le_mul_of_nonneg_left large βp.le, mul_le_mul_of_nonneg_left large (mul_nonneg βp.le Bp)]

theorem exists_signed_le : ∃ B ≥ (0 : ℝ), ∃ G : Point, ∀ r : ℕ, ∀ᶠ q in atTop, ∀ A, ∃ C₀ ≥ (1 : ℝ), ∀ᶠ ε in 𝓝[>] 0,
    ∀ {P ι : Type} [Divisors P] {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {𝓢 τ₁ t₂ τ₂ β c ν}, F.r₁ = r → F.IsFull → HasRoofs X F.n₀ →
      HasPieces F 𝓢 τ₁ t₂ τ₂ β q C₀ ε → 0 < β → (∀ ψ, F.Bounds (grid q 1 0 1) (τ₁ ψ) A) →
      IsAffineTestFamily F 𝓢 τ₁ t₂ τ₂ → HasLifts F θ m N c ν → ∀ e ≤ d, ∀ C, ∀ᶠ δ in 𝓝[>] 0, ∀ (E : Bool → Stage F) (s : ℝ),
        (∀ σ, IsCone (E σ) e C δ ∧ IsWellBehaved ν (E σ) t₂ ∧ Sub.size (⊤ : (E σ).Sub) G ≤ s) → ∀ ψ S,
          (∀ g, Tendsto (fun n => signal ν (E true) (τ₂ ψ) g n - signal ν (E false) (τ₂ ψ) g n) F.𝒰 (𝓝 S)) → |S| ≤ β * B * (1 + (∑ k, |c k|) * s) := by
  obtain ⟨B, G, κ, _, w, t, Bp, one, h⟩ := exists_signal_le d step m N
  refine ⟨2 * B, by positivity, G, fun r => (h r).mono fun q h A => (h A).imp fun C₀ => And.imp_right (·.mono fun ε h => ?_)⟩
  intro P ι _ X H F 𝓢 τ₁ t₂ τ₂ β c ν first full roofs pieces βp bounds tests lifts e low C
  filter_upwards [h first full roofs pieces βp bounds tests lifts e low C] with δ h E s k ψ S lim
  choose T a b using fun σ => h (E σ) (k σ).1 (k σ).2.1 ψ
  have l σ : |∑ i, w i * T σ i| ≤ β * B * (1 + (∑ k, |c k|) * s) := (b σ).trans (by gcongr; exact (k σ).2.2)
  have eq : S = ∑ i, w i * T true i - ∑ i, w i * T false i := by
    simp only [← sum_sub_distrib, ← mul_sub, fun i => tendsto_nhds_unique ((a true i).sub (a false i)) (lim _), ← sum_mul, one, one_mul]
  rw [eq]; linarith [abs_sub (∑ i, w i * T true i) (∑ i, w i * T false i), l true, l false]

end FormsAsCovers.Summit.Products
