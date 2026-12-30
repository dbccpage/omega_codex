import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.Means

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Prime.Term
open QuaternionForms hiding len img
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Variety Filter Topology Powers Model Model.Over
open Products.Lat (Stage Mult Presented Leg Dir Margins)
open Products.Steps (tick)
open Yoneda (Sites ClosureSquareData Decides)
open FormsAsCovers.Summit.Prime.Ends (Ready StepScaleParameters corner generic)
open UltraPower (diag)
open Closed

local notation "Cv" => Grand.Limit.IsConvex

open Products.Generic (relations)
open Products.Lat (grid)
open FormsAsCovers.Close (flow Recurrence AreFrobenius)

variable {P ι : Type} [Limit.Divisors P] {d : ℕ} [NeZero d] {X : Model P d} {H : (convex P).Convex} {F : Products.Lat.Frame ι X H} {E : Stage F}
  {𝕃 : Lin} [World 𝕃] [Arith 𝕃] {P₀ : Type} [FormsAsCovers.Graph.Meets 1 P₀] {W : Counted P₀} {A : W.Atlas} {pull : (P₀ → ℝ) → P → ℝ}

variable {n₀ : ℕ} [HasField n₀] [NeZero n₀] [IsPrincipalIdealRing (NumberField.RingOfIntegers (Fld n₀))] [FormsAsCovers.Graph.IsGauss (Fld n₀)] {Z : GaussianFoundations.Flow}
  {𝓦 : Integers.Cover (thetaCode 𝕃) Z} {Λ : LanglandsGroupTheory.Labels 𝓦 (Fld n₀)} {Fr : GaussianFoundations.Ideles.DegOne (Fld n₀) → flow Λ} {P₁ : Type} [Limit.Divisors P₁] {places : Finset (GaussianFoundations.Ideles.Place (Fld n₀))}
  {pr : P₁ → FormsAsCovers.Graph.Pair n₀} {B : Fibres.TowerBands Fr places pr} {y c : ℝ} {rec : Recurrence (Fld n₀)}

variable {i₀ : Op (Far.Const 𝕃) →ₒ X.k} {κ₀} {S : Settled i₀ κ₀ E}

attribute [local instance] Settled.field

variable (B rec) in
def Decomposes (k₀ : Lin) [Ranked k₀] (κ : Type) (y C α η θ γ ε K : ℝ) (ψ : (B.profiles y).Ψ) : Prop := ∃ (m : ℕ → ℕ) (w : ∀ j, Fin (m j) → ℝ) (χ : ∀ j, Fin (m j) → _),
    (∀ j, (B.profiles y).IsMean ψ (w j) (χ j)) ∧ ∃ j₀, (∀ j ≥ j₀, (B.C j).Carries ψ.1 ∧ ∀ i, (B.C j).Carries (χ j i).1) ∧
    ∀ {L' Ω : Lin} [World L'] [GaussianFoundations.Sheaves L'] [Places L'] [Tensor Ω] [Complete Ω] [Products Ω] {R : Integers.Realisation (absolute 𝕃) L'} {k : SubField Ω} [Volume.Exact k] [Wild k]
      {σ : SitedFieldEmbedding (CoverField.closure 𝕃).Sq Ω} (H : ContainsCurveConstants R k σ) (closed : IsClosure k k) {X J : Type} (𝓕 : ℕ → Filter X) (bad : ∀ j, Finset (Fin (m j))) (T : ℕ → X → C(flow Λ, ℝ)) {D}
      {U : J → Set ℝ}, Emb k₀ k.lin → (∀ j, 2 * K * ∑ i ∈ bad j, w j i ≤ α) → (∀ j, ∀ᶠ x in 𝓕 j, ∀ z, ψ.1 z ≠ 0 → |T j x z| ≤ D) → (∀ u, IsOpen (U u)) → Set.Icc (-y) y ⊆ ⋃ u, U u →
      (∀ u (p : Weight Λ) (j : ℕ → ℕ) (G : ℕ → X → Prop), (∀ l, j₀ + l ≤ j l ∧ (B.C (j l)).Carries p.ψ ∧ ∃ᶠ x in 𝓕 (j l), G l x) → (flow Λ).pos '' tsupport p.ψ ⊆ U u ∩ Set.Icc (-y) y →
        ∃ x : ℕ → X, (∀ l, G l (x l)) ∧ p.IsServed Fr H closed rec y κ C α η θ γ ε K (B.C <| j ·) (fun l => (χ (j l) · |>.1) '' {i | i ∉ bad (j l)}) fun l => T (j l) (x l)) →
      ∀ᶠ j in atTop, ∀ᶠ x in 𝓕 j, ∫ z, ψ.1 z * T j x z ≤ 12 * α

namespace Stand

set_option maxHeartbeats 800000 in
theorem TestedTerm.exists_level_of_testedTerm {𝒮 : Stand A pull B.C S} {place : ∀ x : 𝒮.𝒬.Spot, x.Place 𝒮.π} {w rows shared count apart r} {x : Query.Task place}
    (t : 𝒮.TestedTerm w (rows := rows) (shared := shared) count apart x r) (pos) (fine : 0 < 𝒮.η ∧ 4 * (𝒮.C * 4) * 𝒮.η ≤ 𝒮.π.α / 384) :
    ∃ a : Fin 𝒮.letters → _, (∀ i, a i ∈ t.T.V.letters t.T.V.poles ∧ Lies (rows ∪ shared) (a i)) ∧ ∀ i ≤ t.D, ∀ {c : (𝒮.home.ground w.zone count apart).Cell tripleUltrafilter},
      c.Within r → IsDeterminedOnCellForOperators (t.test pos) c a ⌈𝒮.θ / 𝒮.γ⌉₊ 𝒮.η (𝒮.π.α / 192) (1 / (i + 1)) := by
  obtain ⟨a, letters, h⟩ := t.decide (𝒮.π.α / 192 - 4 * (𝒮.C * 4) * 𝒮.η) (by linarith only [fine.2])
  exact ⟨a, letters, fun i le _ => isStableOnCell_test_of_within (t.T.V.termSharedConstants t.T.V.poles) t.loose pos fine.1 (fun i => (letters i).imp_left And.left) (t.Φ.sites w.zone count apart t.inf).splits le @h⟩

theorem TestedTerm.rank_eq {𝒮 : Stand A pull B.C S} {place : ∀ x : 𝒮.𝒬.Spot, x.Place 𝒮.π} {w rows shared count apart r} {x : Query.Task place}
    (t : 𝒮.TestedTerm w (rows := rows) (shared := shared) count apart x r) : (place x.toSpot).rank t.n = t.T.m' :=
  (congrArg (_ ⊔ · ⊓ _) t.T.rank_eq).trans ((congrArg _ (inf_eq_left.2 (t.T.mem.2.trans (place x.toSpot).unit.2.2))).trans (sup_eq_right.2 ((place x.toSpot).unit.2.1.trans t.T.mem.1)))

variable {𝒮 : Stand A pull B.C S} {place : ∀ x : 𝒮.𝒬.Spot, x.Place 𝒮.π} {τ₁ t₂ τ₂ : (B.profiles 𝒮.y).Ψ → ι → Transport.Test H} (read : 𝒮.𝒟.Read c rec 𝒮.𝒬 τ₁ t₂ τ₂)
  (nums : 𝒮.π.Suits c 𝒮.𝒬.M (𝒮.C * 4) 𝒮.late.ζ)
include read nums

theorem exists_whole {S : Products.Generic.Site 𝒮.𝒬.stage} {𝒯 𝒟 m v} (st : S.IsStable 𝒮.𝒬.M 𝒯 𝒟 m v) (m0 : 0 < m) (j) : ∃ V : ∀ n, (𝒮.𝒬.stage.Y n).Cx H, ∃ κ > 0, ∃ μ, ∀ᶠ n in F.𝒰,
    (Products.Rough.IsTame (F.deg 1 n) κ (μ * 𝒮.𝒬.stage.unit n) (V n) ∧ S.Rounds (fun a : Finset.Iic 𝒮.𝒬.M.q => tick .one 𝒮.𝒬.M.q a) (fun _ => S.rel) (𝒮.𝒬.M.η * m) n (V n)) ∧
      (∀ τ ∈ 𝒯, |S.label τ n (V n) - v τ| ≤ 𝒮.𝒬.M.η * m) ∧ ∀ σ, |(flow _).pos σ| ≤ 𝒮.y → |𝒮.𝒟.first S j n (V n) σ| ≤ 𝒮.π.bound c 𝒮.𝒬.M.C * m := by
  obtain ⟨⟨κ, κ0, μ, h⟩, ⟨c0, ε1⟩, one, -, η⟩ := And.intro st.whole.rounds (And.intro nums.pos 𝒮.late.margins)
  obtain ⟨V, h⟩ := skolem.1 h
  refine ⟨V, κ, κ0, μ, ?_⟩
  filter_upwards [h, read.first S j κ κ0 μ m m0, (Set.finite_Iic _).eventually_all.2 st.size] with n h le size
  refine ⟨⟨h.1, h.2.1⟩, h.2.2, fun σ p => (le h.2.1.1 h.1 (rows_le (Z := fun _ => S.rel) h.2.1 ((Set.finite_Icc ..).eventually_all.2 fun a i => size a i.2)) σ p).trans ?_⟩
  have k : 𝒮.𝒬.M.C + 4 * 𝒮.𝒬.M.η ≤ 2 * 𝒮.𝒬.M.C ^ 2 + 4 * (𝒮.𝒬.M.C * (2 * 𝒮.π.rows + 7 + 𝒮.𝒬.M.C)) := by nlinarith only [one, η.2, ε1, 𝒮.π.rows.cast_nonneg (α := ℝ)]
  grw [TestConstants.bound, ← k]; exact le_of_eq (by ring)

def EventualTermCondition (x : Query.Task place) (c : ℝ) (j b : ℕ) (n : ι) : Prop := ∀ ⦃Q s⦄, Transport.IsThick Q → Products.Rough.IsTame (F.deg 1 n) (b + 1 : ℝ)⁻¹ (b * 𝒮.𝒬.stage.unit n) Q →
  (∀ a ∈ Set.Icc 1 𝒮.𝒬.M.q, ∀ᶠ i in atTop, Tests.Mods.row Q (F.deg (((x.job 𝒮.late).site.row 𝒮.𝒬.M a).far i) n) ≤ s * (x.job 𝒮.late).site.unit n i) →
    ∀ σ, |(flow _).pos σ| ≤ 𝒮.y → |𝒮.𝒟.first (x.job 𝒮.late).site j n Q σ| ≤ c * s + x.m

set_option maxHeartbeats 1600000 in
theorem TestedTerm.exists_storey {w rows shared count apart r} {x : Query.Task place} (t : 𝒮.TestedTerm w (rows := rows) (shared := shared) count apart x r) {fixed pos j gap V s Q β good}
    (ties : t.QuotientRoundingBound fixed pos j gap V (x.job 𝒮.late).site (𝒮.C * 4) (𝒮.π.α / 4)) (tops : t.WholeQuotientBound pos j gap V (x.job 𝒮.late).site (3 * 𝒮.π.α / 16))
    (lifts : t.Lifts fixed pos j gap s Q (𝒮.𝒟.product 𝒮.𝒬.M (𝒮.𝒬.site x.r x.g) j t.n Q)) (gap0 : ∀ c : (𝒮.home.ground w.zone count apart).Cell tripleUltrafilter, 0 ≤ gap c.slow) (late : 𝒮.EventualTermCondition x c j t.b t.n)
    (thick : Transport.IsThick V) (near : ∀ τ ∈ x.𝒯, |(x.job 𝒮.late).site.label τ t.n V - x.v τ| ≤ 𝒮.𝒬.M.η * x.m)
    (small : ∀ σ, |(flow _).pos σ| ≤ 𝒮.y → |𝒮.𝒟.first (x.job 𝒮.late).site j t.n V σ| ≤ 𝒮.π.bound c 𝒮.𝒬.M.C * x.m) (level : x.A = 𝒮.π.bound c 𝒮.𝒬.M.C + 1)
    (absorbs : w.Absorbs Fr 𝒮.home.hosts rec 𝒮.y (B.C j) good β) (some : good.Nonempty) (all : ∀ χ ∈ good, (B.C j).Carries χ ∧ ∃ p, τ₁ ⟨χ, p⟩ ∈ x.𝒯)
    (fine : 0 < 𝒮.η ∧ 4 * (𝒮.C * 4) * 𝒮.η ≤ 𝒮.π.α / 384) :
    letI ε := 𝒮.π.ε 𝒮.𝒬.M.C (𝒮.C * 4) 𝒮.𝒬.M.ε
    ∃ β', Nonempty (TupleDeficitBounds (Fin 𝒮.letters) (t.above fixed) (t.test pos) r 𝒮.η 𝒮.θ 𝒮.γ ε 𝒮.π.α β' fun N =>
      w.mean 𝒮.home.hosts (fun z => t.T.m' / x.m * s / ε * 𝒮.𝒟.product 𝒮.𝒬.M (𝒮.𝒬.site x.r x.g) j t.n Q ((B.C j).q z)) N - 2 * 𝒮.π.price c 𝒮.𝒬.M.C * β N - 𝒮.π.α - 3 * gap N) := by
  obtain ⟨⟨k0, Λ0, α0, -⟩, ⟨c0, ε1⟩, m0, one, δ, η⟩ := And.intro 𝒮.π.pos (And.intro nums.pos (And.intro x.pos 𝒮.late.margins))
  have ε0 := δ.1.trans_le δ.2; have δ0 := δ.1; have η0 := η.1; have C0 := zero_le_one.trans one; have G0 := 𝒮.π.bound_pos c0 C0
  have lo : (2 * 𝒮.π.rows : ℝ)⁻¹ ≤ t.T.m' := (place x.toSpot).unit.2.1.trans t.T.mem.1
  have hi : t.T.m' ≤ 2 * 𝒮.π.Λ := t.T.mem.2.trans (place x.toSpot).unit.2.2
  have u0 : 0 < t.T.m' := lo.trans_lt' (by positivity)
  have K0 : 0 ≤ cost ⟨𝒮.π.count, 0, 0, 0⟩ (𝒮.π.Δ.C * 2 ^ (F.r₁ + 5)) 𝒮.𝒬.M.C := by unfold cost; positivity
  have e0 : 0 < 𝒮.π.ε 𝒮.𝒬.M.C (𝒮.C * 4) 𝒮.𝒬.M.ε := by unfold TestConstants.ε; positivity
  have top := nums.top; have room := nums.room; have tiny := nums.small.1
  grw [← hi] at top room tiny
  obtain ⟨a, letters, robust⟩ := t.exists_level_of_testedTerm pos fine
  refine ⟨fun N => 𝒮.π.price c 𝒮.𝒬.M.C * β N + 𝒮.π.α / 2 + gap N, ?_⟩
  refine t.T.nonempty_storey 𝒮.closed fixed (t.test pos) t.dividingLine k0
    ⟨nums.big, (mul_le_mul_of_nonneg_right le_sup_left (mul_pos ε0 u0).le).trans top⟩
    ((mul_le_mul_of_nonneg_right (le_sup_of_le_right (congrArg (· + 1 + 1) level).le) (mul_pos ε0 u0).le).trans top) nums.fine room a letters robust
    (fun c => ?first) (fun {cell} within power Y => (ties within power Y).imp fun dividingLine ties g R sub rounds => ?_) fun e cell within power =>
      (lifts e cell within power).imp fun _ => .imp fun _ => .imp_right (.imp_right ?last)
  case first => have := gap0 c; have := absorbs.nonneg c.slow; unfold TestConstants.price; positivity
  case last =>
    obtain ⟨ψ, mem⟩ := some
    obtain ⟨χ, mem, le⟩ := exists_profile_ge (ψ := ⟨ψ, (all ψ mem).2.1⟩) (c := 2 * 𝒮.π.bound c 𝒮.𝒬.M.C * x.m) absorbs mem (read.holds (x.job 𝒮.late).site j t.n V).1 (by positivity)
      (fun σ p => (small σ p).trans (by linarith only [mul_pos G0 m0])) (ε := 𝒮.π.α / 16 / 𝒮.π.price c 𝒮.𝒬.M.C) (by unfold TestConstants.price; positivity) cell.slow
    obtain ⟨on, p, mem⟩ := all χ mem
    have eq := (read.labels (x.job 𝒮.late).site (ψ := ⟨χ, p⟩) on thick).1
    have g0 : 0 ≤ gap cell.slow := gap0 (cell.along _ e); have β0 := absorbs.nonneg cell.slow
    exact lift_le e0 (mean_mul ((read.holds (𝒮.𝒬.site x.r x.g) j t.n Q).2.comp (map_continuous (B.C j).q)) ..) (by unfold TestConstants.price; positivity) <|
      𝒮.π.test_le_excess_growth_bound G0 m0 u0 hi β0 (mul_nonneg pos zero_le_four) K0 C0 ε0 δ0.le (η.2.trans ε1.le) (near _ mem) (eq ▸ abs_profile ⟨χ, p⟩ small) (eq ▸ le) tiny
        (((x.job 𝒮.late).mean_le mem).resolve_right 𝒮.π.fine.ne_bot) t.T.growth (t.T.top.trans_eq (congrArg (fun a => (a + 1 + 1) * _) level)) nums.last (tops within power)
  obtain ⟨-, _, -, -, -, rounded⟩ := rounds.model
  have gain : g ≤ 2 * 𝒮.π.rows + 7 := rounds.gain_le.trans (add_le_add (inv_le_of_inv_le₀ (by positivity) lo) (mul_le_of_le_one_right (by norm_num) ε1.le))
  obtain ⟨ψ, mem⟩ := some
  obtain ⟨χ, mem, le⟩ := exists_profile (ψ := ⟨ψ, (all ψ mem).2.1⟩) (c := 2 * 𝒮.π.bound c 𝒮.𝒬.M.C * x.m) absorbs mem
    (sub_mem (read.holds (x.job 𝒮.late).site j t.n V).1 (read.holds (x.job 𝒮.late).site j t.n R).1) (by positivity)
    (fun σ p => (abs_sub ..).trans ((add_le_add (small σ p) ((late rounded.1 (tame_mono (𝒮.𝒬.stage.pos _) rounds.tame) rounds.sizes σ p).trans
      (𝒮.π.le_bound c0 C0 m0.le ε1.le gain))).trans_eq (by ring))) (ε := 𝒮.π.α / 16 / 𝒮.π.price c 𝒮.𝒬.M.C) (by unfold TestConstants.price; positivity) cell.slow
  obtain ⟨on, p, mem⟩ := all χ mem
  rw [integral_sub_solutions ⟨χ, p⟩ on (read.holds _ j t.n V).1.1 (read.holds _ j t.n R).1.1, ← (read.labels _ (ψ := ⟨χ, p⟩) on thick).1, ← (read.labels _ (ψ := ⟨χ, p⟩) on rounded.1).1] at le
  exact ⟨_, mem, 𝒮.π.mul_div_add_le_badProfileBound G0 m0 u0 hi (absorbs.nonneg _) (abs_le.1 (near _ mem)).1 le tiny (ties g R sub rounds)⟩

end Stand
end FormsAsCovers.Summit.Prime.Term
