import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Conclusion.TestedTermBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.LiftData.InteriorParameters

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Prime.Term.Stand
open QuaternionForms hiding len img
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Variety Filter Topology Powers Model Model.Over
open Products.Lat (Stage Mult Presented Leg Dir Margins)
open Products.Steps (tick)
open Yoneda (Sites ClosureSquareData Decides)
open FormsAsCovers.Summit.Prime.Ends (Ready StepScaleParameters corner generic)
open UltraPower (diag)
open Closed
open Products.Generic (relations)
open Products.Lat (grid)
open FormsAsCovers.Close (flow)

open Interior (Sited View Face value)
open Transport (Dom IsAmple)

local notation "Cv" => Grand.Limit.IsConvex

attribute [local instance] Settled.field

variable (d n₀ : ℕ) [NeZero d] [HasField n₀] [NeZero n₀] [IsPrincipalIdealRing (NumberField.RingOfIntegers (Fld n₀))] [FormsAsCovers.Graph.IsGauss (Fld n₀)]

open Prime.Lift in
set_option maxHeartbeats 3200000 in
theorem exists_lifts (level N₀ L₁ R₁ : ℕ) [NeZero level] : ∃ depth K o T q J L : ℕ, L₁ ≤ L ∧ ∀ K₀ ≥ Summit.Generic.reach d, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], Rays.lag d + (d + 2) ∣ N →
    ∃ (M W₀ R : ℕ) (G₀ c : ℝ), (R₁ ≤ R ∧ 0 < c) ∧ ∀ m₀ ≥ (0 : ℝ), ∀ α > (0 : ℝ), ∃ t₀ T₁ : ℕ, ∀ γ ∈ Set.Icc (0 : ℝ) 1, ∀ L₂ : ℝ, ∀ L₀ > (0 : ℝ), ∀ k ≥ (0 : ℝ), ∀ x₀ B₃ ε₀ : ℝ,
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ᶠ μ₁ : ℝ in 𝓝[>] 0, ∀ ρ₂ > (0 : ℝ), ∀ᶠ δ₂ : ℝ in 𝓝[>] 0, ∀ᶠ μ₂ : ℝ in 𝓝[>] 0, ∀ {P : Type} [Limit.Divisors P] {supportCondition φ ψ σ σ'}
    {pr pr' : P → FormsAsCovers.Graph.Pair n₀} (Φ₁ : Summit.Generic.PullbackFormula (N := level) supportCondition pr φ σ) (Φ₂ : Summit.Generic.PullbackFormula (N := level) supportCondition pr' ψ σ'), ∀ᶠ H in Fibres.polars P,
    ∀ {ι P₀ : Type} {X : Model P d} {F : Products.Lat.Frame ι X H} {E : Stage F} {𝕃 : Lin} [World 𝕃] [Arith 𝕃] {𝔽 : GaussianFoundations.Flow} {𝓦 : Integers.Cover (thetaCode 𝕃) 𝔽}
    {Λ : LanglandsGroupTheory.Labels 𝓦 (Fld n₀)} [FormsAsCovers.Graph.Meets 1 P₀] {𝕎 : Counted P₀} {A : 𝕎.Atlas} {pull} {towerLevels : ℕ → LieCover Λ} {i₀ : Op (Far.Const 𝕃) →ₒ X.k} {κ₀} {𝕊 : Settled i₀ κ₀ E}
    {𝒮 : Stand A pull towerLevels 𝕊} {place : ∀ x : 𝒮.𝒬.Spot, x.Place 𝒮.π} (x : Query.Task place) {I D₁ D₂ z₁ z₂ β} (Z : Sited I 𝒮.π D₁ D₂ z₁ z₂ β x.toSpot) {a : ℕ},
    Z.place = place x.toSpot → I.N = N₀ ∧ I.k = Rays.lag d + (d + 2) ∧ I.μ₁ = μ₁ ∧ I.μ₂ = μ₂ → M ≤ I.M ∧ t₀ ≤ I.T ∧ K₀ + 2 * d + 2 ≤ a →
    (∀ θ ∈ [I.θ₁, I.θ₂], 0 ≤ θ ∧ T₁ * a * θ ≤ 1) → ∀ᶠ n in F.𝒰, ∀ {w : Weight Λ} {rows shared : Set Site} {count : (rows ∪ shared).Countable} {apart} [Algebra ℚ (Op (𝒮.home.tame w.zone count apart).L)]
      [∀ (c : (𝒮.home.ground w.zone count apart).Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] {l} (t : 𝒮.TestedTerm w count apart x l) (fixed : 𝒮.Fixed w) (pos : 0 ≤ 𝒮.C)
      {aim : t.T.bed.AdaptedRay N} {W₁ C₁ l₁ ε₁ G} (ours : aim.PieceTestData t.T.V.poles (I.A * 2 ^ 𝒮.π.Δ.i + Z.f.s) W₁ K₀ C₁ l₁ ε₁ G t.loose.t) {z g₀ : Deg H} {ξ L₃ t₁ t₂ τ B₂ y} {ω : Terms P},
      letI Λ := Z.f.layout; letI long := I.k • value t.n Λ.v + value t.n Λ.e; letI g₁ := g₀ + (Rays.lag d + (2 * d + 3)) • value t.n Λ.e
      t.n = n → t.T.IsLow x.g t.steps depth aim.Θ.z z aim.Θ.W aim.Θ.Φ aim.Θ.β → (𝒮.home.ground w.zone count apart).Cell tripleUltrafilter →
      IsAmple (X.self.all.rich H) (value t.n Λ.g) → (∀ j : ℕ, value t.n Λ.g + j • aim.Θ.Φ ≠ 0) → Cv z.1 ∧ Cv (aim.Θ.Φ - z).1 ∧ Cv (z - aim.Θ.W).1 → aim.Θ.z ≤ z ∧ Cv (aim.Θ.Φ - aim.Θ.z).1 →
      ours.IsLargeOrder Φ₁ ξ g₀ y ω → (ω.L₀ = L₀ ∧ ω.γ = γ ∧ ω.L = L₂) ∧ (Z.B.k • z₁ t.n).1 ∈ ω.𝓦 ∧ ω.a ≤ a → 0 < G ∧ y ∈ Set.Icc 0 x₀ ∧ W₀ ≤ W₁ ∧ t.T.m' ≤ m₀ →
      0 ≤ (value t.n Λ.e).1 ∧ Cv ((value t.n Λ.e).1 - ω.D) → Dom (X.self.all.rich H) (k • long) g₁ → Cv (z₁ t.n).1 ∧ 0 ≤ z₁ t.n →
      (∃ v : Deg H, 0 ≤ v ∧ X.Negligible aim.Θ.Φ v ∧ Cv (z₁ t.n - v).1 ∧ Cv (F.deg (grid I.u₁ 1 0 0) t.n - (z₁ t.n - v)).1) →
      Strong.IsFinite X.self L₃ Φ₁ ξ aim.Θ.z aim.Θ.W t₁ → HasFull X aim.Θ.z aim.Θ.W long t₁ L₀ →
      TestTriple X Φ₁ Φ₂ aim.Θ.z aim.Θ.W long (value t.n Λ.g) (shifted t₁ g₁) t₂ τ (L₀ * Transport.cost d k) B₂ B₃ →
      ∃ (eq : (x.job 𝒮.late).g = x.g + Z.B.corner Z.f.b ∧ Z.B.corner Z.f.b .slow = 0), ∀ {C} (fits : t.Φ.Fits F w.zone count apart t.inf C t.n t.steps ((x.job 𝒮.late).β t.n) (x.job 𝒮.late).L.f),
        ∃ late am, letI V := t.T.view (s := 𝒮.𝒬.s) (t := 𝒮.𝒬.t) fits eq late x.r rfl t.steps am
        ∃ (faces : Z.B.Faces V) (S : Setting t.T.V.poles z aim.Θ.W aim.Θ.Φ (value t.n Λ.g) J), (∀ m, S.D.w m + 1 = N * (aim.Θ.β * (m + 1))) ∧
          ((∀ i, S.R i = faces.inner i) ∧ S.corner = F.deg (Z.B.corner Z.f.b) t.n) ∧ (c * (μ₁ * t.T.m') ≤ δ ∧ c * (μ₂ * t.T.m') ≤ δ₂) ∧
          Λ.Holds o T q K L R c V faces S.x (value t.n Λ.v) (value t.n Λ.e) (value t.n Λ.g) (value t.n Λ.base) ∧
          ∀ {υ : Type} [Countable υ] {𝒰 : Ultrafilter υ} {π} (map : 𝒰.map π = tripleUltrafilter) (c : (𝒮.home.ground w.zone count apart).Cell 𝒰) {ε u₁ val u e₁ e₂ e₃},
            letI ends (b : Bool) := b.toNat • value t.n (Interior.flat (grid (I.q₀ * (I.k * I.T)) (I.q₀ * (I.k * I.T)) 0 0, Λ.top)); letI huge := Summit.Far.Lift.huge d
            (𝒮.home.ground w.zone count apart).SplitsAt 𝒰 → huge * |ε| * B₂ ≤ 1 → |ε| ≤ ε₀ →
            (∀ Θ : Strong.Ray X.self H N, Θ.𝔹.h = long ∧ Θ.z = aim.Θ.z ∧ Θ.W = aim.Θ.W ∧ Θ.β = aim.Θ.β →
              TestValueConditions Θ S (c.along π map) ⟨o, T, q, K, δ⟩ δ₂ (shifted t₁ g₁) t₂ τ (value t.n Λ.base) ends ρ ρ₂ u₁ val u e₁ e₂ e₃) →
            ∃ (c' : (𝒮.home.ground w.zone count apart).Cell 𝒰) (U : _), c.Embeds c' ∧ (t.T.V.tuple t.T.V.poles).IsLift c' map U ∧
              letI f (b) := (cond b 0 d + 1 : ℕ) * (Interior.rank t.T.V.inner (ends b) (ends b) - S.length ε (ends b) (val b) / (2 * (d + 1)))
              |(t.above fixed).frame.tilt (c'.along π map) (Ground.Cell.limit U) - (f true - (t.above fixed).frame.l * f false)| ≤
                (4 * d + 5) * ((ρ₂ + |ε| * (B₂ * ((Summit.Generic.Scale.slack d + 1) * ρ₂) + e₂) / huge) / (2 * (d + 1))) ∧
              G * (t.test pos).t (c'.along π map) ⊥ U + y * ((∑ k, ((Summit.Far.Lift.numbers d).z k).re * u₁ k + ε * u - (weightNorm d * e₁ + |ε| * e₃)) / (huge * (2 * (d + 1)))) ≤
                G * (t.test pos).t (c'.along π map) ⊥ ⊤ + G₀ * (γ * (10 * m₀)) + 3 * α := by
  obtain ⟨b, K, o, T, q, J, L, ⟨large, wide, J0⟩, whole⟩ := Interior.exists_viewed d n₀ level L₁ R₁
  refine ⟨b + 1, K, o, T, q, J, L, large, fun K₀ big => ?_⟩
  filter_upwards [whole K₀ big, (eventually_ge_atTop J).and ((eventually_gt_atTop d).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (Summit.Far.Lift.huge d)))] with N whole long _ dvd
  obtain ⟨M₁, W₀, R, G₀, large, whole⟩ := whole dvd
  obtain ⟨M, c, c0, held⟩ := exists_testedTerm_bound d n₀ N₀ o T q K L R wide
  refine ⟨M + M₁, W₀, R, G₀, c, ⟨large, c0⟩, fun m₀ m0 α α0 => ?_⟩
  obtain ⟨t₀, T₁, whole⟩ := whole c c0 m₀ m0 α α0
  refine ⟨t₀, T₁, fun γ mem L₂ L₀ L0 k k0 x₀ B₃ ε₀ => (whole γ mem L₂ L₀ L0 k k0 x₀ B₃ ε₀).mono fun ρ => (·.mono fun δ => (·.mono fun μ₁ whole ρ₂ pos => (whole ρ₂ pos).mono fun δ₂ => (·.mono ?_)))⟩
  intro μ₂ whole P _ _ _ _ _ _ _ _ Φ₁ Φ₂
  refine (whole Φ₁ Φ₂).mono fun H whole => ?_
  intro ι P₀ X F E _ _ _ _ _ _ _ _ _ _ _ _ _ 𝕊 𝒮 place x I _ _ z₁ _ _ Z a same numbers large θs
  obtain ⟨small, whole⟩ := whole Z numbers.2 ⟨le_add_self.trans large.1, large.2⟩ θs
  refine (whole.and (held x Z same numbers.1 (le_self_add.trans large.1) small long ⟨J0, b.succ_pos⟩)).mono ?_
  rintro n ⟨whole, held⟩ w _ _ count apart i₁ i₂ _ t fixed pos aim _ _ _ _ G ours z g₀ ξ _ t₁ t₂ τ B₂ y ω rfl low cell ample ne wall pole gauged terms sizes round dom plus spare finite full sixPartsOrZero
  refine (held t rfl low cell ⟨aim.Θ.D.moves, aim.Ξ.D.moves⟩ ample ne wall).imp fun eq held _ fits => ?_
  obtain ⟨late, am, faces, S, depths, inner, halves, holds, dies⟩ := held fits
  have sees : Interior.Sees (Products.GradedSubmodules.quot (x.own.N t.n)) t.T.V.inner (fun i => F.deg ((x.own.add (Z.B.corner Z.f.b)).far i) t.n) (x.own.unit t.n · / (t.T.m' / x.m)) :=
    (congrArg₂ (Interior.Sees (Y := 𝕊.stage.Y t.n) _ t.T.V.inner) (funext fun i => by simp only [Products.Generic.Site.far, eq.1] <;> rfl)
      (funext fun i => by rw [div_div_eq_mul_div, mul_comm]; rfl)).mp t.T.sees
  replace whole := @whole (t.T.view (s := 𝒮.𝒬.s) (t := 𝒮.𝒬.t) fits eq late x.r rfl t.steps am) i₁ i₂
  have key := whole (Y := t.T.V) (bed := t.T.bed) (aim := aim) (p := t.T.V.poles) (faces := faces) (t.test pos) (t.above fixed).frame ours S (m' := t.T.m') rfl rfl
    ⟨rfl, rfl, congrArg _ (congrFun (same ▸ Z.same.2.1.symm) t.n)⟩ pole gauged terms sizes round dom plus spare finite full sixPartsOrZero depths inner halves holds dies sees
  exact ⟨late, am, faces, S, (depths · |>.2.2), inner, key.1, holds, key.2⟩

end FormsAsCovers.Summit.Prime.Term.Stand
