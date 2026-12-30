import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Labels.ExactDivision
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.Exhaustion
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.EventualTermOfStage
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.CommonChoices
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.RayChoiceProperties
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Norm.ProfileIntegral
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.BaseDivisorRoot
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Labels.Constants
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Edge.TestCondition
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.LiftData.TermData
import Gln.GaussianModel.FormsAsCovers.MainTheorem.MainTheorem.ChoicesExist

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
noncomputable section
namespace FormsAsCovers.Summit.Main
open Filter Topology Choices GaussianFoundations.Laurent
open GaussianFoundations (Lin Site)
open Grand.Limit (IsConvex majorant)
open Fibres (polars)
open UltraPower (diag)
open Prime.Term (TestConstants Densities Stand Query groundConsts)

attribute [local instance] Prime.Settled.field

variable {G : Given} {C : Choices G} [C.HasGrids] {Q H} (F : C.Frame Q H)

variable (C) in
def Choices.IsTiedTower : Prop := C.tower.Obeys (Prime.IsTied C.L G.n) ∧ C.tower.Rises (Prime.AreTied C.L G.n)

def Choices.Frame.labels (a : Fin 2 → signs) : Densities F.frame C.tower.towerLevels.C where
  first S := F.solution a S (some 1)
  double S := F.solution a S none
  product M S j n E := F.solution a (S.add (Products.Lat.Dir.one.by 1)) (some 0) j n E - M.l • F.solution a S (some 0) j n E + M.ε • F.solution a S none j n E

variable (C) in
structure Choices.Offer where
  D : C.T.P → ℝ
  convex : IsConvex D
  L : ℝ → ℝ → ℝ → ℝ

variable (C) in
structure Choices.Wish where
  (y L₀ γ : ℝ)
  range : y ∈ Set.Ioc 0 1 ∧ 0 < L₀ ∧ γ ∈ Set.Ioc 0 1
  B : (Summit.convex (C.T.P × ℝ)).Convex

def Choices.Offer.terms (o : C.Offer) (w : C.Wish) (k : ℝ) : Prime.Term.Terms C.Top :=
  ⟨k⁻¹, w.L₀, w.γ, o.L w.y w.L₀ w.γ, w.y • o.D ∘ C.place 1, (· ∘ C.place 1) '' {u | u ∘ Prod.fst ∈ Deg w.B ∧ IsConvex u ∧ 0 ≤ u}⟩

structure Dials where
  (K N W : ℕ) (E : ℝ)

def dials : Filter Dials := atTop.bind fun K => atTop.bind fun N => atTop.bind fun W => atTop.map (⟨K, N, W, ·⟩)

theorem eventually_dials {p : Dials → Prop} : (∀ᶠ x in dials, p x) ↔ ∀ᶠ K in atTop, ∀ᶠ N in atTop, ∀ᶠ W in atTop, ∀ᶠ E in atTop, p ⟨K, N, W, E⟩ := by
  simp only [dials, eventually_bind, eventually_map]

instance : dials.NeBot := forall_mem_nonempty_iff_neBot.1 fun _ m =>
  let ⟨_, m⟩ := (eventually_dials.1 m).exists; let ⟨_, m⟩ := m.exists; let ⟨_, m⟩ := m.exists; let ⟨_, m⟩ := m.exists; ⟨_, m⟩

open Products.Steps (tick) in
structure Choices.Frame.IsPlaced {𝔼 : Products.Lat.Stage F.frame} {𝒬 : Query 𝔼} {π : Prime.Term.TestConstants C.dim F.frame.r₁} {x : 𝒬.Spot} (p : x.Place π) (W : ℕ) (m : ℝ) (k : ℕ) (o : F.ι → Deg H) : Prop where
  twist : letI 𝔥 n := F.frame.deg (tick .one π.q 1) n + p.e n; ∃ (k₀ k₁ : ℕ) (g : _), k₀ + k₁ = k ∧ p.offset = k₁ / π.q ∧ F.frame.Tiny g ∧
    ∀ n, IsConvex (g n).1 ∧ o n + g n = k₀ • 𝔥 n ∧ Transport.Dom (C.top.self.all.rich H) (m • 2 ^ π.Δ.i • 𝔥 n) (o n)
  room : k + (2 * C.dim + 2 + Prime.Term.labelCount C.dim) * 2 ^ π.Δ.i ≤ π.q
  start : ∀ j ∈ Finset.Icc 1 W, ∃ i, p.start i = j * 2 ^ π.Δ.i + k
  round : ∃ γ : ℕ → ℝ, (∀ L, 0 < γ L) ∧ ∀ᶠ n in F.frame.𝒰, IsConvex (2 ^ π.Δ.i • (F.frame.deg (tick .one π.q 1) n + p.e n) - γ (F.L n) • Tests.Space.polar H).1

variable {𝔸 : C.base.counted.Atlas} (g : 𝔸.model.Hom C.total C.base.pull)

abbrev Choices.ground : 𝔸.model.Lower C.top (C.base.pull · ∘ C.place 0) := g.lower.trans C.lower

structure AssembledFrameData (κ : Cardinal.{0}) (a : Fin 2 → signs) (π : TestConstants C.dim F.frame.r₁) (size letters : ℕ) (y K ε cost η : ℝ) where
  {𝔼 : Products.Lat.Stage F.frame}
  𝕊 : Prime.Settled (groundConsts (ground g)) κ 𝔼
  {i : Op (Grand.Far.Const C.L) →ₒ Prime.Yoneda.Up (UltraPower (UltraPower 𝕊.K Grand.Variety.late) Grand.Variety.late)}
  home : Prime.Yoneda.ClosureSquareData i
  𝒬 : Query 𝕊.stage
  (θ γ : ℝ)
  late : π.Late 𝒬.M size
  same (n) : (diag Grand.Variety.late).comp ((diag Grand.Variety.late).comp (Prime.Yoneda.baseConstsEmbedding (𝕊.Z n).base.flat (Prime.Yoneda.marked C.holds) (ground g))) = i
  margins : 𝒬.M.C = K ∧ 𝒬.M.ε = ε
  k₀ : Lin
  [ranked : GaussianFoundations.Ranked k₀]
  emb : GaussianFoundations.Emb k₀ home.k.lin
  decides (rows shared) : ∃ D, Prime.Yoneda.Decides C.surface.F k₀ (Fin letters) rows shared π.rows late.c θ γ late.ζ D

namespace AssembledFrameData
open Grand Grand.Variety GaussianFoundations QuaternionForms

variable {F g} {κ a π size letters y K ε cost η} (𝔅 : AssembledFrameData F g κ a π size letters y K ε cost η)

abbrev stand : Stand 𝔸 (C.base.pull · ∘ C.place 0) C.tower.towerLevels.C 𝔅.𝕊 :=
  { f := ground g, 𝔽 := C.surface.F, i := 𝔅.i, home := 𝔅.home, closed := 𝔅.home.closed, 𝒟 := F.labels a, π, 𝒬 := 𝔅.𝒬, size, letters, C := cost, η, θ := 𝔅.θ, γ := 𝔅.γ, y, late := 𝔅.late }

structure Placing (δ : Dials) (m : ℝ) where
  place (x : 𝔅.𝒬.Spot) : x.Place π
  k : 𝔅.𝒬.Spot → ℕ
  o : 𝔅.𝒬.Spot → F.ι → Deg H
  places (x) : F.IsPlaced (place x) δ.W m (k x) (o x)
  strict (x) : ∃ γ : ℕ → ℝ, ∀ n, 0 < γ (F.L n) ∧ γ (F.L n) • H.1 ≤ ((place x).e n).1
  early (x) : ∀ j ≤ δ.W, ∃ i, (place x).start i + j * 2 ^ π.Δ.i = k x
  slow (x) : ∃ K : ℕ → ℕ, ∀ n, (place x).β n ≤ K (F.L n)
  bounded (x n) : ∀ p, |(o x n).1 p| ≤ m * (2 ^ π.Δ.i • (F.frame.deg (Products.Steps.tick .one π.q 1) n + (place x).e n)).1 p
  terms : ℚ → Prime.Term.Terms C.Top
  depth : ℕ

variable {𝔅} {δ : Dials} {m : ℝ} (P : 𝔅.Placing δ m) (S : C.Shared 𝔸) (s : ℚ) (r : ℝ) (w : Prime.Weight C.Λ)

variable {w} in
set_option linter.unusedVariables false in
def Placing.Aimed {rows shared : Set Site} {count : (rows ∪ shared).Countable} {apart} [Algebra ℚ (Op (𝔅.home.tame w.zone count apart).L)]
    [∀ (c : (𝔅.home.ground w.zone count apart).Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] {x : Query.Task P.place} {R} (t : 𝔅.stand.TestedTerm w count apart x R) : Prop := ∃
  (flows : S.B.Flows (Y := (𝔅.𝕊.Z t.n).base) (fun r => (.log (r 0), .log (r 1))) t.Φ)
  (fits : t.Φ.Fits F.frame w.zone count apart t.inf S.B.C t.n t.steps ((P.place x.toSpot).β t.n) 𝔅.𝒬.L.f)
  (exact : Prime.Term.Floor.IsExact (Y := (𝔅.𝕊.Z t.n).base) F t.Φ t.n t.steps ((P.place x.toSpot).β t.n) 𝔅.𝒬.L.f)
  (degrees : t.T.degrees = S.B.C)
  (_ : NeZero δ.N)
  (aim : t.T.bed.AdaptedRay δ.N)
  (base : Deg H) (l : ℝ)
  (suits : (∃ u, Prime.Strong.Sinks C u ∧ base.1 = u ∘ C.place 0) ∧ (S.supportCondition s).Opens C.top (C.place 0) aim.Θ.z base ∧ (S.supportCondition s).Suits C.top (C.place 0) aim.Θ.z aim.Θ.W base)
  (aimed : Fibres.Finer.IsAimed (Y := (𝔅.𝕊.Z t.n).base) C s a 1 t.Φ w aim base (-P.o x.toSpot t.n) l)
  (ours : aim.PieceTestData t.T.V.poles (P.k x.toSpot) δ.W δ.K (18 * δ.K ^ 2 + 1) (π.k * δ.E / r * (F.N t.n ^ (C.factorParameters a (some 1)).lines.length * l)) (size + 2 : ℝ)⁻¹ δ.E t.loose.t)
  (low : t.T.IsLow x.g t.steps P.depth aim.Θ.z suits.2.1.choose aim.Θ.W aim.Θ.Φ aim.Θ.β)
  (gauged : ours.IsLargeOrder (C.chosenFactorData s 1 (a 1).1) ((Fibres.points (C.factorParameters a (some 1)).lines).rename ((F.N t.n : ℝ) • ·)) (-P.o x.toSpot t.n) (π.k * δ.E / r) (P.terms s)), True

def Placing.Decides : Prop := ∃ (rows shared : Set Site) (count : (rows ∪ shared).Countable) (apart : Disjoint rows shared), rows.Infinite ∧ shared.Infinite ∧
  ∃ (_ : Algebra ℚ (Op (𝔅.home.tame w.zone count apart).L)) (_ : ∀ (c : (𝔅.home.ground w.zone count apart).Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)),
  ∃ Ours : ∀ ⦃x : Query.Task P.place⦄ ⦃R⦄, 𝔅.stand.TestedTerm w count apart x R → Prop,
    (∀ x : Query.Task P.place, x.A ≤ cost → ∀ R, ∃ D b, ∀ᶠ n in F.frame.𝒰, ∃ t : 𝔅.stand.TestedTerm w count apart x R, (t.n = n ∧ t.D = D ∧ t.b = b) ∧ Ours t ∧ P.Aimed S s r t ∧ ∀ pos, t.IsSolved pos) ∧
    ∀ (x : ℕ → Query.Task P.place) (t : ∀ l, 𝔅.stand.TestedTerm w count apart (x l) l), (∀ l, Ours (t l)) → ∀ α ≥ π.α / 384, ∀ k s r,
      ∃ a : ℕ → Fin letters → Op (𝔅.home.tame w.zone count apart).L, (∀ l i, a l i ∈ ((t l).T.V.plain (t l).T.V.poles).ops ∧ Lies (rows ∪ shared) (a l i)) ∧
        Prime.Decide (𝔅.home.tame w.zone count apart) (fun l => (t l).T.V.plain (t l).T.V.poles) (t · |>.loose.t) a (2 * η) α k s r

def Placing.Lifts (B : ℝ) : Prop := ∀ {rows shared : Set Site} (count : (rows ∪ shared).Countable) (apart : Disjoint rows shared) [Algebra ℚ (Op (𝔅.home.tame w.zone count apart).L)]
  [∀ (c : (𝔅.home.ground w.zone count apart).Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)], rows.Infinite → shared.Infinite → ∀ x : Query.Task P.place, x.A ≤ cost → ∀ κ > 0, ∀ μ R D b j,
    (C.tower.towerLevels.C j).Carries w.ψ → ∀ᶠ n in F.frame.𝒰, ∀ (t : 𝔅.stand.TestedTerm w count apart x R) (fixed pos), t.n = n ∧ t.D = D ∧ t.b = b → P.Aimed S s r t →
      ∀ ⦃V⦄ ⦃σ : ℝ⦄, x.Rounds κ μ t.n V → |σ| = 1 → t.Lifts fixed pos j (fun N => 𝔅.stand.gap w B j N + t.loss j N - 3 * π.α / 32) (π.lift * σ) V

def Placing.IsRelatedToLabels (B : ℝ) : Prop := ∀ {rows shared : Set Site} (count : (rows ∪ shared).Countable) (apart : Disjoint rows shared) [Algebra ℚ (Op (𝔅.home.tame w.zone count apart).L)]
  [∀ (c : (𝔅.home.ground w.zone count apart).Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)], rows.Infinite → shared.Infinite → ∀ x : Query.Task P.place, x.A ≤ cost → ∀ κ > 0, ∀ μ R D b j,
    (C.tower.towerLevels.C j).Carries w.ψ → ∀ᶠ n in F.frame.𝒰, ∀ (t : 𝔅.stand.TestedTerm w count apart x R) (fixed pos), t.n = n ∧ t.D = D ∧ t.b = b → P.Aimed S s r t →
      ∀ ⦃V⦄, x.Whole κ μ t.n V → t.QuotientRoundingBound fixed pos j (𝔅.stand.gap w B j) V ∧ t.WholeQuotientBound pos j (𝔅.stand.gap w B j) V

end AssembledFrameData

variable (C) in
def Choices.Nearby (y s u : ℝ) (p : ℝ → Prime.Weight C.Λ → ℝ → Prop) : Prop := ∀ᶠ B in atTop, ∀ᶠ r in 𝓝[>] Fibres.cutoffAt G.n C.bandData.ρ s u, ∃ U ∈ 𝓝 u,
  ∀ w : Prime.Weight C.Λ, (FormsAsCovers.Close.flow C.Λ).pos '' tsupport w.ψ ⊆ U ∩ Set.Icc (-y) y → p r w B

end FormsAsCovers.Summit.Main
