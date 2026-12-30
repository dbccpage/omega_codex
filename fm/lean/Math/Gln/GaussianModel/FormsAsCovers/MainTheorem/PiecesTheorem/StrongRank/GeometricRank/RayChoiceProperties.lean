import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.EmptyBase
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.Points
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.RootAndDepth
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Labels.RayRoot
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.CommonChoices
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Rays.CommonRay
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.RoundTests.TwistedTestLinear
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Norm.StrongNormOfDensities

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent QuaternionForms Grand Filter Powers FormsAsCovers.Near.Diagonal Prime.Yoneda FibreRefinement
open scoped Grand.Volume
open FormsAsCovers.Summit.Prime.Term (Floor Piece RegularPieceModule Windows)
open FormsAsCovers.Summit.Prime.Strong (Twists Sinks)

local notation "Cvx" => Grand.Limit.IsConvex

variable {G : Main.Given} (C : Main.Choices G) [C.HasGrids] (s : ℝ) (a : Fin 2 → FormsAsCovers.Summit.Main.Choices.signs) (k : Fin 2) {A : C.base.counted.Atlas}

section
variable {H : (Summit.convex C.Top).Convex} {f : A.model.Lower C.top (C.base.pull · ∘ C.place 0)} {Y : C.top.Over} {i} {home : ClosureSquareData i} (Φ : Floor (Y := Y.flat) H f home C.surface.F)
  (p : Prime.Weight C.Λ) {rows shared : Set Site} {count : (rows ∪ shared).Countable} {apart : Disjoint rows shared} {inf : rows.Infinite} {M : Y.flat.Mod H} {Z : Products.GradedSubmodules M}
  {ω : Windows} {c h : Deg H} {r n : ℕ} {V : Piece (Φ.sites p.zone count apart inf) Z ω c h r} {j} {Λ : RegularPieceModule V j} (aim : Λ.AdaptedRay n)

set_option maxHeartbeats 800000 in
set_option genSizeOf false in
set_option genInjectivity false in
structure Internal.IsAimed (g o : Deg H) (l : ℝ) : Prop where
  unit : aim.Θ.z.1 = C.fast ∘ C.place 0
  supportCondition : aim.Θ.W.1 = (C.bandData.B s ∘ C.place 0)⁺
  above : Cvx (aim.Θ.Φ - g).1 ∧ g.1 ≤ aim.Θ.Φ.1
  pos : 0 < l
  low (N : ℝ) : Twists aim.Θ.D aim.Θ.z o (C.chosenFactorData s k (a k).1).1 ((Fibres.points (C.factorParameters a (some k)).lines).rename (N • ·)) (N ^ (C.factorParameters a (some k)).lines.length * l)
  high : Twists aim.Ξ.D aim.Θ.z o (C.chosenFactorData s k (a k).1).1 (Fibres.points (C.factorParameters a (some k)).lines) l
  level : Φ.IsLevel p aim.Ξ.D aim.Θ.𝔹.h aim.Θ.Φ
  tied : ∃ (u v : Deg H) (x y : ℝ), (0 < x ∧ 0 < y ∧ u.1 = x • C.fast ∘ C.place 0 ∧ v.1 = y • C.slow ∘ C.place 0) ∧ FibreRefinement.AreLegs u v Φ.baseComparison₃ ∧
    (u.1 = C.base.pull (zerosOf Φ.flowed (1, 0)) ∘ C.place 0 ∧ v.1 = C.base.pull (zerosOf Φ.flowed (0, 1)) ∘ C.place 0) ∧
    (x = Real.exp Φ.guest.s * Real.log 2 ∧ y = Real.exp Φ.guest.t * Real.log 2) ∧ aim.Clears ∧ FibreRefinement.IsPencilRay Φ.baseComparison₃ aim.Ξ.ray u v ∧
    (∀ cell : (home.ground p.zone count apart).Cell tripleUltrafilter, cell.IsPower →
    ∀ {Θ : ℕ → ℕ → Transport.Test H}, (∀ m j χ, Θ m j χ = fdeg G.n * x * y * MeasureTheory.integral ((home.hosts.banded p.zone).length (cell.slow m)) fun v =>
      letI y := (C.tower.towerLevels.C j).q (p.graph v); l⁻¹ * cutoffAt G.n C.bandData.ρ s (GaussianFoundations.Flow.pos _ y) ^ (factorConditions C s a (some k)).factors.length *
        C.density a (some k) j H (Products.Rough.shift o χ) y) →
    IsTiedTo (Φ.sites p.zone count apart inf) (home.inner C.surface.F p.zone count apart) cell aim.Ξ.D aim.Θ.𝔹.h u v Θ) ∧
    ∀ β ≥ aim.Θ.β, ∀ a k, PowerCellFormulaAt C s a k Φ p u v x y aim.Θ.z aim.Θ.W aim.Θ.Φ β
  poles : C.top.Negligible aim.Θ.Φ C.poles
  legs : ∃ (e : Deg H) (x y : ℝ), (0 ≤ x ∧ 0 ≤ y ∧ e.1 = x • C.fast ∘ C.place 0 + y • C.slow ∘ C.place 0) ∧ aim.Θ.Φ = g + e

export Internal (IsAimed)

end

variable {C} in
set_option maxHeartbeats 1600000 in
def Aims (S : C.Shared A) (s : ℚ) (Ψ : ℕ → C.T.P → ℝ) (a : Fin 2 → FormsAsCovers.Summit.Main.Choices.signs) (k : Fin 2) (H : (Summit.convex C.Top).Convex) (β₀ : Depth C.toScene) : Prop :=
    C.top.IsBig H.1 → (∃ δ > (0 : ℝ), δ • Limit.majorant ≤ H.1) →
    ∀ {f : A.model.Lower C.top (C.base.pull · ∘ C.place 0)} {Y : C.top.Over} {i} (home : ClosureSquareData i),
      (Laurent.UltraPower.diag Variety.late).comp ((Laurent.UltraPower.diag Variety.late).comp (baseConstsEmbedding Y.flat (marked C.holds) f)) = i →
    ∀ p : Prime.Weight C.Λ, (∃ (j : ℕ) (φ : _), p.ψ = φ ∘ (C.tower.towerLevels.C j).q) → (∀ v, p.ψ v ≠ 0 → |(FormsAsCovers.Close.flow C.Λ).pos v - s| ≤ S.w) → ∃ m,
    ∀ {z W g : Deg H}, z.1 = C.fast ∘ C.place 0 → W.1 = (C.bandData.B s ∘ C.place 0)⁺ → (∃ u, Sinks C u ∧ g.1 = u ∘ C.place 0) → Cvx (g.1 - Ψ m ∘ C.place 0) →
      (S.supportCondition s).Suits C.top (C.place 0) z W g →
    ∀ {Φ : Floor (Y := Y.flat) H f home C.surface.F}, S.B.Flows (fun r => (.log (r 0), .log (r 1))) Φ → ∀ {rows shared : Set Site} {count : (rows ∪ shared).Countable} {apart inf},
      (home.ground p.zone count apart).Cell tripleUltrafilter → ∀ {M : Y.flat.Mod H} {Z : Products.GradedSubmodules M} {ω : Windows} {c h r} {V : Piece (Φ.sites p.zone count apart inf) Z ω c h r} {j} (Λ : RegularPieceModule V j)
      (𝔸 : Prime.Ends.Scalars C.top.self (ω.step • h)), V.axes.x = (Prime.rooted Y.flat <| 𝔸.x ·) →
      (∀ Y : C.top.Over, Products.Lat.Divides Y (Prime.rooted Y <| 𝔸.x ·) ↑(ω.step • h) (C.dim • (ω.step • h).1)) → Transport.IsAmple (C.top.self.all.rich H) (ω.step • h) →
      (∃ δ > (0 : ℝ), δ • H.1 ≤ (ω.step • h).1) → 0 < C.top.vol ↑(ω.step • h) → ∀ o n, Summit.Generic.reach C.dim ≤ n →
    ∀ β ≥ β₀ home p, (∀ {Ψ β'}, Sites.IsSuited z W Ψ Λ.R β' → Sites.IsSuited z W Ψ Λ.R β) →
    ∃ (aim : Λ.AdaptedRay n) (l : ℝ), (aim.𝔸 = 𝔸 ∧ aim.Θ.z = z ∧ aim.Θ.W = W ∧ aim.Θ.β = β) ∧ IsAimed C s a k Φ p aim g o l

variable {C} in
set_option maxHeartbeats 3200000 in
theorem eventually_aimed (S : C.Shared A) {s : ℚ} {Ψ} (owns : PowerCellFormulaAll C s Ψ A) (a k) : ∀ᶠ H in polars C.Top, ∃ β₀ : Depth C.toScene, Aims S s Ψ a k H β₀ := by
  have rank : 2 ≤ frank G.n := by linarith only [G.rank]
  filter_upwards [owns, Prime.Strong.eventually_rooted C (C.chosenFactorData s k (a k).1) (Prime.Strong.vars_lines C a k).2,
    eventually_linearTest (d := C.dim) (C.chosenFactorData s k (a k).1) C.bandData.suits.tame (C.bandData.suits.cutoff.cutoffAt (n := G.n) s) ((Summit.Near.Top.lifting C k).family C.family) rank,
    (C.factorParameters a (some k)).lines.finite_toSet.eventually_all.2 fun υ m => Prime.Strong.eventually_deg (Prime.Strong.convex_lines C a k υ m).1] with H ⟨β₀, owns⟩ rooted linear lines
  refine ⟨@β₀, fun big large f Y i home same p level narrow => (owns big S.B S.two home same p level fun v ne => (narrow v ne).trans S.radius.2).imp ?_⟩
  rintro m owns z W g ez eW ⟨w, sinks, eg⟩ wide suits Φ flows rows shared count apart inf cell M Z ω c h r V j Λ 𝔸 image divides am eff vol o n reach β deep tune
  obtain ⟨⟨u, v, x, y, ⟨x0, y0, eu, ev⟩, legs, zeros, times, slants, owns⟩, _, test⟩ := And.intro (owns flows) (rooted large ez eW)
  obtain ⟨⟨t, owns⟩, _, suits⟩ := And.intro ((tendsto_add_atTop_nat 1).eventually (owns sinks eg wide ez eW)).exists
    (suits cell Λ.bed Λ.isLean_bot (S.positive s flows p narrow count apart inf) (Prime.Strong.below_floor flows)).exists
  have sum (t : ℕ) : (0 : ℝ) ≤ t * x ∧ (0 : ℝ) ≤ t * y ∧ (t • (u + v)).1 = (t * x : ℝ) • C.fast ∘ C.place 0 + (t * y : ℝ) • C.slow ∘ C.place 0 :=
    ⟨mul_nonneg t.cast_nonneg x0.le, mul_nonneg t.cast_nonneg y0.le, by rw [Submodule.coe_smul_of_tower, Submodule.coe_add, eu, ev]; module⟩
  obtain ⟨fast, slow⟩ := Summit.Near.Top.plus_legs C
  have both : Cvx (u + v).1 ∧ 0 ≤ (u + v).1 := by rw [Submodule.coe_add, eu, ev]; exact have k := (fast.smul x0.le).add (slow.smul y0.le); ⟨k.1, k.2⟩
  obtain ⟨⟨_, zero⟩, _, slant⟩ := And.intro (slants (zero_smul ℝ w ▸ sinks.smul le_rfl)) (slants sinks)
  obtain ⟨aim, l, l0, ⟨axes, rfl, rfl, eΦ, rfl⟩, ⟨low, high⟩, clears, own, least⟩ := Λ.exists_cleared test 𝔸 image divides am eff vol o reach cell (by omega) legs both.2
    zero (eg ▸ slant) t fun t => (suits (sum t).1 (sum t).2.1 (sum t).2.2).imp_left tune
  have unit : Cvx aim.Θ.z.1 ∧ 0 ≤ aim.Θ.z.1 := ez ▸ ⟨fast.1, fast.2⟩
  rw [← eΦ] at owns
  replace linear := linear aim.Ξ.D eW unit.1 unit.2 (Prime.Strong.seesOnly_top C k _ large unit.1 ez.ge) (fun m => ⟨_, aim.Ξ.on.kind m⟩) l0.ne' high
  rw [show (fun q => (C.pr (C.place k q)).det) = fun q => (C.pr (C.place 0 q)).det from funext fun _ => C.T.det_twin _ k 0] at linear
  obtain ⟨level, tied⟩ := owns _ deep a (some k) (D := aim.Ξ.D) (h := aim.Θ.𝔹.h) ((Summit.Generic.reach_pos _).trans_le reach) (by rw [aim.axes, aim.𝔸.deg]; exact am) aim.Ξ.on linear
  refine ⟨aim, l, ⟨axes, rfl, rfl, rfl⟩, ez, eW, ?_, l0, low.stretch lines, high, level,
    ⟨u, v, x, y, ⟨x0, y0, eu, ev⟩, legs, zeros, times, clears, own, tied count apart inf, fun _ l => owns _ (le_trans deep l)⟩,
    .of_le (c := x⁻¹ + y⁻¹) (both.2.trans least) (.of_nonneg (sub_nonneg.2 (le_trans (fun q => ?_) (smul_le_smul_of_nonneg_left least (add_pos (inv_pos.2 x0) (inv_pos.2 y0)).le)))),
    _, _, _, sum _, eΦ⟩
  · rw [eΦ, add_sub_cancel_left]; exact ⟨nsmul_mem (S := (Summit.convex _).Convex) both.1 _, le_add_of_nonneg_right (nsmul_nonneg both.2 _)⟩
  have key {x y a b : ℝ} (_ : 0 < x) (_ : 0 < y) (_ : 0 ≤ a) (_ : 0 ≤ b) : a + b ≤ (x⁻¹ + y⁻¹) * (x * a + y * b) :=
    (le_add_of_nonneg_right (show 0 ≤ y⁻¹ * (x * a) + x⁻¹ * (y * b) by positivity)).trans_eq (by field_simp; ring)
  rw [Submodule.coe_add, eu, ev, Main.Choices.poles, C.T.poles_eq_add]; exact key x0 y0 (fast.2 q) (slow.2 q)

end FormsAsCovers.Summit.Fibres.Finer
