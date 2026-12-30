import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Labels.Lemmas
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Labels.EventualTermValues
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Labels.ToleranceMonotone
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.LiftData.ChosenTests
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.LiftData.DominatingSteps
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Faces.LiftValues
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Faces.TermView

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace FormsAsCovers.Summit.Main
open Filter Topology Choices
open Grand.Limit (IsConvex majorant)
open Prime.Term (TestConstants)
open Products.Lat (grid)
open Products.Lat (Dir)
open Prime.Term.Stand (exists_eventual_term_values eventually_small)
open Prime.Interior (Sited boxRowCount)
open Summit.Far.Lift (huge)
open Transport (cost)
open LabelEstimates
attribute [local instance] Prime.Settled.field
attribute [local irreducible] Prime.Term.Stand.TestedTerm.LiftGrowthAndTest Prime.Interior.Sited.HasDensityValues

def Choices.noPadding {G : Given} (C : Choices G) : Fibres.Padding C.top C.pencils (C.slow ∘ C.place 0) :=
  ⟨0, 0, fun _ => ⟨.zero, .zero⟩, fun _ => ⟨le_rfl, le_rfl⟩, fun _ pos => .of_forall fun _ => ⟨smul_nonneg pos.le (Grand.Limit.majorant_pos · |>.le),
    have legs := Summit.Near.Top.plus_legs C
    have points (i) : 0 ≤ C.points i := fun _ => add_nonneg (add_nonneg le_sup_right le_sup_right) le_sup_right
    .of_nonneg (sub_nonneg.2 <| smul_nonneg pos.le (add_nonneg (add_nonneg (add_nonneg (add_nonneg legs.1.2 legs.2.2) (points 0)) (points 1)) (smul_nonneg (Real.exp_nonneg _) legs.2.2)))⟩⟩

set_option maxHeartbeats 12800000 in
theorem lift_scores_bound (G : Given) (N : ℕ) : ∀ᶠ C : Choices G in choices G, ∀ [C.HasGrids] Θ, C.IsTiedTower → ∀ {𝔸 : C.base.counted.Atlas} (g : 𝔸.model.Hom C.total C.base.pull) (S : C.Shared 𝔸)
    (A : C.FilterPositions) (T : Finset ℚ), ∀ least > 0, ∃ᶠ δ in dials, ∃ k₀ > 0, ∃ o depth, ∀ᶠ M : ℕ in atTop, ∀ m ≥ M, ∀ᶠ q₀ : ℕ in atTop, ∀ᶠ r : ℝ in atTop,
    ∃ D₂, IsConvex D₂ ∧ ∀ ρ₂ > (0 : ℝ), ∃ lift ∈ Set.Ioc (0 : ℝ) 1, ∀ᶠ k in 𝓝[>] (0 : ℝ), ∀ α ∈ Set.Ioc (0 : ℝ) 1, ∀ᶠ t : ℕ in atTop, ∀ᶠ j in atTop, ∀ offer : ℚ → (Fin 2 → signs) → C.Offer,
    ∃ D₁, IsConvex D₁ ∧ ∀ ρ₁ > (0 : ℝ), ∀ᶠ μ₁ in 𝓝[>] (0 : ℝ), ∀ᶠ θ₁ in 𝓝[>] (0 : ℝ), ∀ P₁ : C.ExtraPolytope (ρ₁ • D₁), ∃ wish : C.Wish, ∀ (first : ∀ a, A.First a) {r₁ q} (π : TestConstants C.dim r₁),
      (π.α = α ∧ π.k = k ∧ π.lift = lift) ∧ π.q = q₀ * 2 ^ π.Δ.i ∧ π.Λ = 4 * (C.dim + 1) ^ (C.dim * q₀ + 2) ∧ π.count = M + M ∧ π.q ∣ q ∧ q₀ * (k₀ * t) ∣ q →
    ∀ K ≥ 1, ∀ᶠ cost in atTop, ∀ᶠ ε in 𝓝[>] 0, ∀ᶠ μ₂ in 𝓝[>] (0 : ℝ), ∀ᶠ θ₂ in 𝓝[>] (0 : ℝ), ∀ size, ∀ᶠ j₂ in atTop, ∀ (P₂ : C.ExtraPolytope (ρ₂ • D₂)) (a 𝓛) (Φ : A.FarTestFamily a 𝓛), Φ.first = first a →
    ∃ p, ∀ᶠ H in Fibres.polars C.Top, (∃ δ > (0 : ℝ), δ • majorant ≤ H.1) → ∀ F : C.Frame ![C.polytope Θ r j₂ + P₂.R, C.polytope Θ r j + P₁.R] H, F.Has p → ∀ e : F.frame.r₁ = r₁, F.frame.IsFull →
    ∀ {u₁ u₂} (O₁ : P₁.FactorPolytopeData F 1 (grid u₁ 1 0 0)) (O₂ : P₂.FactorPolytopeData F 0 (grid u₂ 0 1 0)), ∀ q₂ > 0, q₀ * (k₀ * t) * u₁ * u₂ ∣ q₂ → ∀ᶠ η' in 𝓝[>] 0, ∀ᶠ κ in atTop,
    ∀ {letters η} (𝔅 : AssembledFrameData F g κ a (e ▸ π) size letters (|A.y₁| + 1) K ε cost η), 𝔅.𝒬.M.q = q ∧ q₂ ∣ 𝔅.𝒬.M.q' ∧ 𝔅.𝒬.M.η = η' ∧ 𝔅.𝒬.q₂ = q₂ →
    ∀ (Z : ∀ x : 𝔅.𝒬.Spot, Prime.Interior.Sited ⟨N, k₀, m, M, o, q₀, t, u₁, u₂, μ₁, μ₂, θ₁, θ₂⟩ (e ▸ π) O₁.D O₂.D O₁.z O₂.z F.L x) (P : 𝔅.Placing δ m), P.Follows Z → P.depth = depth →
      (∀ s, P.terms s = (offer s a).terms wish k) → ∀ s ∈ T, ∀ u : ℝ, |u - s| < S.w → least ≤ Fibres.cutoffAt G.n C.bandData.ρ s u → C.Nearby (|A.y₁| + 1) s u (P.HasWeightedLifts S s) := by
  have bulk_mem {D η μ Δ : ℝ} (p : 0 ≤ D) (q : η ∈ Set.Ioc 0 μ) (l : D * (1 + 4 * μ) + 1 ≤ Δ) : D * (1 + 4 * η) + 1 ∈ Set.Icc 0 Δ := have := q.1; ⟨by positivity, l.trans' (by grw [q.2])⟩
  refine .of_forall fun C _ Θ _ 𝔸 g S A T least l0 => ?_
  choose B D B0 cv turned using fun x : T × (Fin 2 → signs) => C.exists_turned (x.1.1 : ℚ) x.2
  obtain ⟨b, b0, top⟩ := ((eventually_gt_atTop (0 : ℝ)).and (eventually_all.2 fun x => eventually_all.2 fun k => eventually_ge_atTop (B x k))).exists
  obtain ⟨most, most1, below⟩ : ∃ b ≥ (1 : ℝ), ∀ s x, Fibres.cutoffAt G.n C.bandData.ρ s x < b :=
    let ⟨b, k⟩ := Prime.Lift.exists_most C.bandData.suits.cutoff G.n; ⟨max 1 b, le_max_left .., (lt_max_of_lt_right <| k · ·)⟩
  obtain ⟨k₀, lag, k0⟩ : ∃ k, k = Prime.Rays.lag C.dim + (C.dim + 2) ∧ 0 < k := ⟨_, rfl, by positivity⟩
  obtain ⟨o, row⟩ : ∃ o, o = (Summit.Far.Lift.numbers C.dim).o := ⟨_, rfl⟩
  obtain ⟨depth, scores⟩ := exists_eventual_term_values C.dim G.n C.N N (Summit.Generic.reach C.dim + (k₀ + (C.dim + 1)) + boxRowCount C.top N + C.dim + o)
  obtain ⟨D₂, convex₂, over₂⟩ := exists_over (D · 0) (cv · 0)
  refine frequently_dials k0 ((eventually_ge_atTop (Summit.Generic.reach C.dim)).mono fun K₀ wide => ?_)
  refine ((scores K₀ wide).and ((eventually_hasDensityValues C A N).and ((eventually_ge_atTop (Summit.Generic.reach C.dim)).and (eventually_ne_atTop 0)))).mono ?_
  clear scores; rintro L ⟨scores, ⟨M₂, E', E0, worths⟩, long, ne⟩ dvd
  obtain ⟨M₁, W₀, all⟩ := @scores ⟨ne⟩ (lag ▸ dvd); clear scores
  refine (eventually_ge_atTop W₀).mono fun W windows => (eventually_ge_atTop 1).mono fun E E1 => ?_
  generalize same : (⟨K₀, L, W, E⟩ : Dials) = δ
  obtain ⟨rfl, rfl, rfl, rfl⟩ : δ.K = K₀ ∧ δ.N = L ∧ δ.W = W ∧ δ.E = E := same ▸ ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨k₀, k0, o, depth, ?_⟩; clear same
  filter_upwards [eventually_ge_atTop M₁, eventually_ge_atTop (4 * (M₂ + (k₀ + (C.dim + 1)))), eventually_ge_atTop (C.dim + o), eventually_ge_atTop (boxRowCount C.top N),
    C.eventually_suit N o (k₀ + (C.dim + 1))] with M m₁ m₂ m₃ m₄ suit m _
  refine (eventually_gt_atTop 0).mono fun q₀ q0 => ?_
  replace worths (a) := worths a (2 * q₀ : ℚ≥0)⁻¹ ⟨by positivity, inv_le_one_of_one_le₀ (mod_cast Nat.mul_pos two_pos q0)⟩ (2 * M + m + 1 + 2 * boxRowCount C.top N : ℕ) (Nat.cast_nonneg _)
  choose A' D' signed worths using worths
  obtain ⟨c, norms⟩ := (eventually_all.2 fun a => eventually_all.2 fun k => eventually_ge_atTop (A' a k)).exists
  refine (C.eventually_bulges Θ).mono fun r exceeds => ⟨D₂, convex₂, fun ρ₂ p₂ => ?_⟩
  obtain ⟨r₂, wide₂, pos₂⟩ := ((eventually_ge_atTop ((ρ₂⁻¹ + 1) * (2 * q₀) + (m + (k₀ + (C.dim + 1)) : ℕ))).and (eventually_gt_atTop 0)).exists
  obtain ⟨lift, range, -, slight⟩ := (Eventually.and (Ioc_mem_nhdsGT one_pos) (eventually_small
    (huge C.dim * (huge C.dim * (2 * (C.dim + 1)) / least) * (b * cost C.dim r₂ * cost C.dim r₂)) one_pos)).exists
  refine ⟨lift, range, (eventually_small 0 one_pos).mono fun k k1 α α0 => ?_⟩
  replace k1 := k1.1; replace α0 := α0.1
  obtain ⟨m₀, mass, m0⟩ := exists_ge_ge (2 * (4 * (C.dim + 1) ^ (C.dim * q₀ + 2)) : ℝ) 0
  obtain ⟨t₀, T₁, γ, γ0, scores⟩ := all m₀ m0 α α0; clear all
  obtain ⟨a', a₁, a₂⟩ := ((eventually_ge_atTop (δ.K + 2 * C.dim + 2)).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop k⁻¹)).exists
  refine ((eventually_ge_atTop t₀).and (eventually_gt_atTop 0)).mono fun t fine => exceeds.mono fun j exceeds₁ offer => ?_
  obtain ⟨D₁, convex₁, over₁⟩ := exists_over (Sum.elim (D · 1) fun x : T × (Fin 2 → signs) => (offer x.1 x.2).D) (Sum.rec (cv · 1) fun _ => (offer ..).convex)
  refine ⟨D₁, convex₁, fun ρ₁ p₁ => ?_⟩
  obtain ⟨r₁, wide₁, pos₁⟩ := ((eventually_ge_atTop ((ρ₁⁻¹ + 1) * (q₀ * (k₀ * t)) + (m + (k₀ + (C.dim + 1)) : ℕ))).and (eventually_gt_atTop 0)).exists
  obtain ⟨y, y0, -, round⟩ := (Eventually.and (Ioc_mem_nhdsGT one_pos) (Ioc_mem_nhdsGT (show 0 < ρ₁ / (q₀ * (k₀ * t)) by have := fine.2; positivity))).exists
  have L0 := mul_pos b0 (Transport.cost_twist_constant_pos C.dim r₁)
  obtain ⟨worst, one, bounds⟩ := exists_worst E0.le most c (b * cost C.dim r₂ * cost C.dim r₂ * (Summit.Generic.Scale.slack C.dim + 1))
    (b * cost C.dim r₁ * cost C.dim r₁) (b * cost C.dim r₂ * cost C.dim r₂) (b * cost C.dim (r₁ + r₂) * cost C.dim r₂ * cost C.dim r₁) (Sited.turnCostConst C.dim (k₀ + (C.dim + 1) + boxRowCount C.top N))
  refine ((eventually_small 0 one_pos).and (eventually_all.2 fun x : T × (Fin 2 → signs) => scores ((offer x.1 x.2).L y (b * cost C.dim r₁) γ)
    (b * cost C.dim (r₁ + r₂) * cost C.dim r₂ * cost C.dim r₁) L0 pos₁.le one l0 k1 E1)).mono ?_
  clear scores; rintro μ₁ ⟨⟨μ0, -⟩, scores⟩
  refine (suit.and (eventually_small (T₁ * a') one_pos)).mono fun θ₁ thin₁ P₁ => ?_
  obtain ⟨B₁, inside⟩ := P₁.exists_bound
  refine ⟨⟨y, _, γ, ⟨y0, L0, γ0⟩, B₁⟩, ?_⟩
  rintro _ _ q π ⟨⟨rfl, rfl, rfl⟩, -, total, -, ticks⟩ K K1
  refine .of_forall fun _ => (eventually_small K μ0).mono fun ε ε0 => ?_
  refine ((eventually_small 0 one_pos).and (eventually_all.2 fun x => scores x (ε * π.α / (256 * π.k)) (by have := ε0.1; positivity))).mono ?_
  clear scores; rintro μ₂ ⟨⟨μ1, -⟩, scores⟩
  choose e e0 scores using scores
  refine (thin₁.1.and (eventually_small (T₁ * a') one_pos)).mono fun θ₂ thin₂ size => exceeds.mono fun j₂ exceeds₂ P₂ a 𝓛 Φ _ => ⟨C.noPadding, ?_⟩
  refine (eventually_all.2 fun s : T => (scores (s, a) (C.chosenFactorData (s.1 : ℚ) 1 (a 1).1) (C.chosenFactorData (s.1 : ℚ) 0 (a 0).1)).and <| (turned (s, a)).and <|
    (C.eventually_twisted (s.1 : ℚ) a).and <| (eventually_hasAim C (s.1 : ℚ) a).and <| worths a (s.1 : ℚ) ![C.polytope Θ r j₂ + P₂.R, C.polytope Θ r j + P₁.R]
      (Fin.forall_fin_two.2 ⟨(exceeds₂ P₂).2.2, (exceeds₁ P₁).2.2⟩) Φ (edge := ![P₂.edge, P₁.edge]) (Fin.forall_fin_two.2 ⟨P₂.plus, P₁.plus⟩)).mono ?_
  clear scores turned worths suit; rintro H all strict F - rfl - u₁ u₂ O₁ O₂ q₂ q2 mesh
  refine Eventually.mono (Ioc_mem_nhdsGT (lt_min μ1 μ0)) fun η' tiny => .of_forall ?_
  dsimp only; rintro _ letters η 𝔅 ⟨rfl, finer, rfl, rfl⟩ Z P ⟨e₁, padded, e₃, e₄⟩ e₅ e₆ s mem u - above
  obtain ⟨scores, turned, twisted, lending, worths⟩ := all ⟨s, mem⟩; clear all
  have error : 𝔅.𝒬.M.C * 𝔅.𝒬.M.ε ∈ Set.Ioc 0 μ₁ := by rw [𝔅.margins.1, 𝔅.margins.2]; exact ⟨mul_pos (one_pos.trans_le K1) ε0.1, ε0.2⟩
  obtain ⟨Δ, dense⟩ := (eventually_all.2 fun k => eventually_ge_atTop (D' a k * (1 + 4 * μ₁) + 1)).exists
  obtain ⟨τ, τ0, flat⟩ := (eventually_small (most ^ 2 * m₀ * (3 + 2 * Δ)) (e0 (⟨s, mem⟩, a))).exists
  refine (eventually_ge_atTop (((1 + 4 * (C.dim + 1)) / π.k + (Prime.Lift.weightNorm C.dim + 1)) * Δ)).mono fun _ large => ?_
  refine (Eventually.and (Ioc_mem_nhdsGT (below s u)) (Prime.Weight.eventually_flat C.Λ (C.bandData.suits.cutoff.cutoffAt (n := G.n) s).lipschitz.continuous (l0.trans_le above) τ0)).mono
    fun v near => near.2.imp fun U => .imp_right fun narrow w sub => ?_
  obtain ⟨ρ, cutoff, close⟩ := narrow w (sub.trans Set.inter_subset_left)
  have v0 := (l0.trans_le above).trans near.1.1
  intro rows shared count apart i₁ i₂ _ _ x _ κ κ0 μ R _ _ i carries
  have round₁ (n) := O₁.round (W := C.polytope Θ r j) rfl (exceeds₁ P₁).1 p₁ (over₁ (.inl (⟨s, mem⟩, a))) n
  have suit := @thin₂.1 k₀ m q₀ t u₁ u₂ μ₁ μ₂
  have shaped (n) : ∀ i, 0 < ![r₂, r₁] i ∧ (Z x.toSpot).IsShaped n i (D (⟨s, mem⟩, a) i) (C.factorParameters a (some i)).lines (![r₂, r₁] i) :=
    have small := And.intro (suit.small.2.1.trans (suit.small.2.2.trans one_half_lt_one.le)) m₄
    Fin.forall_fin_two.2 ⟨⟨pos₂, (Z x.toSpot).isShaped (i := 0) (padded _) strict (exceeds₂ P₂).2.2.choose_spec.convex (exceeds₂ P₂).2.1
      (O₂.round (W := C.polytope Θ r j₂) rfl (exceeds₂ P₂).1 p₂ (over₂ _) n) p₂ small wide₂⟩,
      pos₁, (Z x.toSpot).isShaped (i := 1) (padded _) strict (exceeds₁ P₁).2.2.choose_spec.convex (exceeds₁ P₁).2.1 (round₁ n) p₁ small wide₁⟩
  rw [← total] at mass
  have same : (Z x.toSpot).place = P.place x.toSpot := (congrFun e₁ _).symm
  refine (scores (𝒮 := 𝔅.stand) x (Z x.toSpot) same ⟨rfl, lag, rfl, rfl⟩ ⟨m₁, fine.1, a₁⟩ (by simp only [List.forall_mem_cons]; exact ⟨thin₁.2.imp_left le_of_lt, thin₂.2.imp_left le_of_lt, nofun⟩)
    ⟨row, m₃⟩ ⟨rfl, mass⟩).mp ((worths (x := x) μ (Frame.isReadable (I := ⟨N, k₀, m, M, o, q₀, t, u₁, u₂, μ₁, μ₂, θ₁, θ₂⟩) O₁ O₂ (Z x.toSpot) suit ⟨q2, mesh, finer⟩ ⟨𝔅.late.pos.2, ticks.symm⟩
      (padded _) fun n i => (shaped n i).2.strict) same rfl m₂ κ0 tiny.1 error.1 τ0).mono ?_)
  clear scores worths
  rintro _ worths scores 𝔱 fixed pos ⟨rfl, -⟩ ⟨-, fits, exact, -, _, aim, base, l, suits, aimed, ours, low, gauged, -⟩ V σ rounds sign
  obtain ⟨t₁, t₂, t₃, natural, ⟨_, finite⟩, plain, sixPartsOrZero⟩ := turned strict (Z x.toSpot) aimed.unit aimed.supportCondition (shaped 𝔱.n)
  have size : |π.lift * σ| = π.lift := by rw [abs_mul, sign, mul_one, abs_of_pos range.1]
  have gap {v η τ'} (k N) (p : v ∈ Set.Icc 0 (most ^ 2)) (q : η ∈ Set.Ioc 0 μ₁) (l : τ' ≤ 2 * τ) :=
    have le : D' a k * (1 + 4 * η) + 1 ∈ Set.Icc 0 Δ := bulk_mem (signed a k).2 q (dense k)
    gap_le p ⟨𝔱.mass_mem.1.1, 𝔱.mass_mem.1.2.trans mass⟩ (𝔅.stand.gapAt_mem w le.2 i N).2 τ0.le l le flat
  have first : v ∈ Set.Icc 0 (most ^ 2) := ⟨v0.le, near.1.2.trans (le_self_pow₀ most1 two_ne_zero)⟩
  have second : 𝔅.𝒬.M.η ∈ Set.Ioc 0 μ₁ := ⟨tiny.1, (le_min_iff.1 tiny.2).2⟩
  have double := le_mul_of_one_le_left τ0.le one_le_two
  obtain ⟨⟨l, edge⟩, plus, spare, rest⟩ := O₁.spare 𝔱.n
  have := scores 𝔱 fixed pos ours fits (s := π.lift * σ) (q := v) (j := i) (twisted := C.IsTwisted s a aim.Θ.z (F.N 𝔱.n))
    (v := fun b => w.mean 𝔅.home.hosts (F.solution a ((𝔅.𝒬.site x.r x.g).add (cond b (Dir.one.by 1) 0)) (some 0) i 𝔱.n V ∘ (C.tower.towerLevels.C i).q))
    (u := w.mean 𝔅.home.hosts (F.solution a ((𝔅.𝒬.site x.r x.g).add (Dir.one.by (P.place x.toSpot).later)) none i 𝔱.n V ∘ (C.tower.towerLevels.C i).q))
    ⟨rfl, congrFun e₃ _, e₅.symm, congrFun₂ e₄ ..⟩ low
    (shaped 𝔱.n 0).2.ample (fun j => (shaped 𝔱.n 0).2.ne (nsmul_nonneg (aim.Θ.le.1.trans aim.Θ.le.2) j)) (C.opens_wall suits.2.1 aimed.unit aimed.supportCondition aimed.above.1) gauged
    (by rw [e₆]; exact ⟨⟨rfl, rfl, rfl⟩, inside O₁ _ _, a₂⟩)
    (by rw [e₆]; exact (Z x.toSpot).wish (O₁.round (W := C.polytope Θ r j) rfl (exceeds₁ P₁).1 p₁ (over₁ (.inr (⟨s, mem⟩, a))) 𝔱.n) (offer s a).convex (exceeds₁ P₁).2.1 round)
    (shaped 𝔱.n 1).2.twist ⟨edge ▸ (C.lifting_place 1).pulls (P₁.plus l).1, show 0 ≤ (O₁.z 𝔱.n).1 from edge ▸ fun _ => (P₁.plus l).2 _⟩
    ⟨_, plus, spare.trans aimed.poles C.poles_nonneg (aim.Θ.le.1.trans aim.Θ.le.2), rest⟩ finite
    (full_le plain.first (mul_le_mul_of_nonneg_right (top ..) (Transport.cost_twist_constant_pos ..).le)) (sixPartsOrZero_le sixPartsOrZero (top _))
    (twisted strict aimed.unit (F.pos _).1.ne' natural ..) ⟨windows, le_rfl⟩ ⟨above.trans near.1.1.le, size.trans_le range.2, by rw [size]; exact slight⟩ ⟨error.2, le_min_iff.1 tiny.2⟩
    (bounds v0.le near.1.2 (A' a) (signed a · |>.1.le) (norms a)) (fun N => ⟨gap (some 0) N first second double, gap (some 1) N first error double,
      gap none N ⟨sq_nonneg v, pow_le_pow_left₀ v0.le near.1.2 2⟩ second le_rfl⟩) large fun cell eq late am power => by
      have := @worths _ _ _ _ _ _ _ _ _ _ _ _ _ 𝔅.home.hosts w _ _ _ _ cell (𝔱.T.view (s := 𝔅.𝒬.s) (t := 𝔅.𝒬.t) fits eq late x.r rfl 𝔱.steps am) i₁ i₂
      replace this := this (lending strict 𝔱 (Z x.toSpot) fits eq late _ am same exact aimed long power) exact rfl v0 cutoff close
        (fun z m => abs_le.2 (sub ⟨z, m, rfl⟩).2) carries rounds aimed.supportCondition
      rw [show (Z x.toSpot).column (k₀ + (C.dim + 1)) = _ from (Z x.toSpot).column_eq, same] at this
      simp only [site_add] at this; exact this
  rwa [Bool.cond_false, site_zero] at this

end FormsAsCovers.Summit.Main
