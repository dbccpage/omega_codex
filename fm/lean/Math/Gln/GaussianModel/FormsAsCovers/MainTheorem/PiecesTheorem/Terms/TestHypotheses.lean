import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.DataFromHypotheses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.LevelFromTerm
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.ImageScore
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.WholeProfile
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TautTerms
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.SmallRelations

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
open FormsAsCovers.Close (flow)

structure TestConstants (d r : ℕ) where
  Δ : StepScaleParameters d (r + 1)
  (q count : ℕ) (k α Λ drift lift : ℝ)
  pos : 0 < k ∧ 0 < Λ ∧ α ∈ Set.Ioc 0 1
  fine : d < q
  sides : ℕ
  lift_mem : lift ∈ Set.Ioc 0 1

abbrev TestConstants.Offset {d r} (π : TestConstants d r) := {x : ℚ≥0 // x ≤ 1 ∧ π.drift * ((π.k + π.sides) * π.Λ * x) ≤ π.α}

abbrev TestConstants.rows {d r} (π : TestConstants d r) : ℕ := 2 ^ (d + 1) * (π.count + 2)

structure TestConstants.Late {d r} (π : TestConstants d r) (M : Margins) (s : ℕ) where
  (ζ : ℝ) (c t : ℕ)
  pos : 0 < ζ ∧ 0 < M.q
  margins : 1 ≤ M.C ∧ M.δ ∈ Set.Ioc 0 M.ε ∧ M.η ∈ Set.Icc 0 M.ε
  slope : M.l ∈ Set.Icc (3 * (d + 1) : ℝ)⁻¹ (3 * (d + 1))
  mesh : t * π.q = M.q
  finer : 0 < M.q' ∧ M.q ∣ M.q'
  card : (4 * Yoneda.size 1 c + 13) * π.rows = M.c + 1
  small : ∀ a ≥ (2 * π.rows : ℝ)⁻¹, 12 * ζ < M.ζ * a ∧ 8 * ζ ≤ M.ε * a ∧ (s + 2 : ℝ)⁻¹ ≤ M.ε * a

variable {P ι : Type} [Limit.Divisors P] {d : ℕ} [NeZero d] {X : Model P d} {H : (convex P).Convex} {F : Products.Lat.Frame ι X H} {E : Stage F}

variable (E) in
structure Query where
  ready : Ready E
  (ν ν' : Mult ι)
  p : Presented ((E.pow ν').pow ν)
  (L : Leg ι) (s t : ℚ≥0) (M : Margins) (q₂ : ℕ)

namespace Query
variable (𝒬 : Query E) (π : TestConstants d F.r₁)

abbrev stage := (𝒬.ready.stage.pow 𝒬.ν').pow 𝒬.ν

abbrev site (r : Presented ((E.pow 𝒬.ν').pow 𝒬.ν)) (g) := 𝒬.ready.site 𝒬.ν 𝒬.ν' 𝒬.p (relations (r.copy ((𝒬.ready.copy.pow 𝒬.ν').pow 𝒬.ν)) 𝒬.s 𝒬.t) g 𝒬.L

structure Spot where
  r : Presented ((E.pow 𝒬.ν').pow 𝒬.ν)
  (g : Products.Lat.Point) (m : ℝ)
  given : g.Pos ∧ g .slow = 1 ∧ r.e none = 0 ∧ r.Has (g + Dir.two.by 𝒬.t + Dir.one.by 𝒬.s)
  pos : 0 < m
  smooth : (𝒬.site r g).IsSmooth 𝒬.M m

variable {𝒬}

def Spot.Rounds (x : 𝒬.Spot) (κ μ : ℝ) (n) (Q : (𝒬.stage.Y n).Cx H) : Prop := Products.Rough.IsTame (F.deg 1 n) κ (μ * 𝒬.stage.unit n) Q ∧
  (𝒬.site x.r x.g).Rounds (fun a : Finset.Iic 𝒬.q₂ × Finset.Iio 𝒬.q₂ => grid 𝒬.q₂ a.1 a.2 0) (fun _ => (𝒬.site x.r x.g).rel) (𝒬.M.η * x.m) n Q

structure Spot.Place (x : 𝒬.Spot) where
  b : Fin 𝒬.M.q'
  start : Fin π.count → ℕ
  fits (i) : π.Δ.A * 2 ^ π.Δ.i ≤ start i ∧ start i + (π.Δ.A ⊔ (d + 1)) * 2 ^ π.Δ.i ≤ π.q
  total : Windows.total ⟨π.count, π.q, 2 ^ π.Δ.i, start⟩ (𝒬.site x.r (x.g + grid 𝒬.M.q' 0 b 0)) ∈ Set.Icc (x.m / π.Λ) (π.rows * x.m)
  side : Side E 𝒬.M.q'
  later : π.Offset := ⟨0, zero_le_one, by simpa using π.pos.2.2.1.le⟩
  offset : ℚ≥0
  near : offset ≤ 1 ∧ π.drift * π.k * π.Λ * offset ≤ π.α
  e : ι → Deg H
  tiny : F.Tiny e ∧ ∀ n, Cv (e n).1 ∧ 0 ≤ (e n).1
  ample (n) : ∃ δ > (0 : ℝ), Cv (e n - δ • Tests.Space.polar H).1
  β : ι → ℕ
  large : Tendsto β F.𝒰 atTop

variable {π} {size : ℕ} (late : π.Late 𝒬.M size) (place : ∀ x : 𝒬.Spot, x.Place π)

def Spot.kernel (x : 𝒬.Spot) (s : Side E 𝒬.M.q') : 𝒬.stage.Sub := (s.endo 𝒬.ready 𝒬.ν 𝒬.ν').pull (𝒬.site x.r x.g).N

set_option maxHeartbeats 800000 in
set_option genInjectivity false in
set_option genSizeOf false in
structure Task extends 𝒬.Spot where
  (𝒯 : Finset (ι → Transport.Test H)) (v : (ι → Transport.Test H) → ℝ) (A : ℝ)
  stable : (𝒬.site r (g + grid 𝒬.M.q' 0 (place toSpot).b 0)).IsStable 𝒬.M 𝒯 (𝒬.ready.stage.natural 𝒬.ν 𝒬.ν') m v
  label : ∃ τ ∈ 𝒯, -v τ ≤ A * m
  neutral (k) : letI s := (place toSpot).side; Neutral (𝒬.site r (g + grid 𝒬.M.q' 0 (s.row k) 0)) 𝒬.M (toSpot.kernel s) m

variable {place}

theorem Spot.Place.unit {x : 𝒬.Spot} (p : x.Place π) : letI a := Windows.total ⟨π.count, π.q, 2 ^ π.Δ.i, p.start⟩ (𝒬.site x.r (x.g + grid 𝒬.M.q' 0 p.b 0))
    0 < a ∧ (2 * π.rows : ℝ)⁻¹ ≤ x.m / (2 * a) ∧ 2 * x.m / a ≤ 2 * π.Λ := by
  obtain ⟨⟨lo, hi⟩, m0, -, Λ0, -⟩ := And.intro p.total (And.intro x.pos π.pos)
  generalize Windows.total _ (𝒬.site x.r _) = a at lo hi
  have a0 := (div_pos m0 Λ0).trans_le lo
  exact ⟨a0, by grw [hi]; exact le_of_eq (by field_simp), by grw [← lo]; exact le_of_eq (by field_simp)⟩

abbrev Task.job (x : Task place) : Job 𝒬.ready 𝒬.ν 𝒬.ν' := letI p := place x.toSpot
  .of (g := x.g + grid 𝒬.M.q' 0 p.b 0) (s := 𝒬.s) (t := 𝒬.t) 𝒬.ready 𝒬.ν 𝒬.ν' 𝒬.p x.r 𝒬.L ⟨x.given.1.add _, by simp [x.given.2.1, grid], x.given.2.2.1, ((x.given.1.add _).add _).add _,
    fun j i => (x.given.2.2.2.2 j i).trans_le (by simp only [Pi.add_apply]; gcongr; exact le_self_add)⟩ x.stable x.label ⟨π.count, π.q, 2 ^ π.Δ.i, p.start⟩ π.Δ (k := late.t) (c := late.c)
    ⟨x.pos, late.pos.1, late.pos.2, p.unit.1⟩ late.margins late.slope ⟨late.mesh, rfl⟩ p.fits late.card (late.small _ p.unit.2.1) p.tiny p.ample p.β p.large

end Query

variable {𝕃 : Lin} [World 𝕃] [Arith 𝕃] {n₀ : ℕ} [HasField n₀] [NeZero n₀] [IsPrincipalIdealRing (NumberField.RingOfIntegers (Fld n₀))] [FormsAsCovers.Graph.IsGauss (Fld n₀)] {Z : GaussianFoundations.Flow}
  {𝓦 : Integers.Cover (thetaCode 𝕃) Z} {Λ : LanglandsGroupTheory.Labels 𝓦 (Fld n₀)}

variable (F) in
structure Densities (C : ℕ → LieCover Λ) where
  first {W : Stage F} (S : Products.Generic.Site W) (j n) : (W.Y n).Cx H → flow (C j).labels → ℝ
  double {W : Stage F} (S : Products.Generic.Site W) (j n) : (W.Y n).Cx H → flow (C j).labels → ℝ
  product {W : Stage F} (M : Margins) (S : Products.Generic.Site W) (j n) : (W.Y n).Cx H → flow (C j).labels → ℝ

def Densities.moved {C : ℕ → LieCover Λ} (𝒟 : Densities F C) (M : Margins) (S : Products.Generic.Site E) (x : ℚ≥0) (j n) (Q : (E.Y n).Cx H) :=
  𝒟.product M S j n Q + M.ε • (𝒟.double (S.add (Dir.one.by x)) j n Q - 𝒟.double S j n Q)

variable {P₀ : Type} [FormsAsCovers.Graph.Meets 1 P₀] {W : Counted P₀} {A : W.Atlas} {pull : (P₀ → ℝ) → P → ℝ} {towerLevels : ℕ → LieCover Λ} {i₀ : Op (Far.Const 𝕃) →ₒ X.k} {κ₀} {S : Settled i₀ κ₀ E}

attribute [local instance] Settled.field

variable (A pull S towerLevels) in
structure Stand where
  f : A.model.Lower X pull
  𝔽 : CoverField 𝕃
  [cover : IsCover 𝔽]
  {i : Op (Far.Const 𝕃) →ₒ Yoneda.Up (UltraPower (UltraPower S.K Variety.late) Variety.late)}
  home : ClosureSquareData i
  closed : IsClosure home.k home.k
  𝒟 : Densities F towerLevels
  π : TestConstants d F.r₁
  𝒬 : Query S.stage
  (size letters : ℕ) (C η θ γ y : ℝ)
  late : π.Late 𝒬.M size

namespace Stand
variable (𝒮 : Stand A pull towerLevels S) {place : ∀ x : 𝒮.𝒬.Spot, x.Place 𝒮.π} (w : Weight Λ) {rows shared : Set Site} (count : (rows ∪ shared).Countable) (apart : Disjoint rows shared)

instance : IsCover 𝒮.𝔽 := 𝒮.cover

abbrev Fixed : Prop := (𝒮.home.hosts.action w.zone).fixedBy ((𝒮.home.hosts.action w.zone).fixing (square 𝒮.𝔽 𝒮.home.k 𝒮.home.σ)) = square 𝒮.𝔽 𝒮.home.k 𝒮.home.σ

set_option maxHeartbeats 1600000 in
structure TestedTerm (x : Query.Task place) (r : ℕ) where
  n : ι
  inf : rows.Infinite
  Φ : Floor (Y := S.stage.Y n) (i := 𝒮.i) H 𝒮.f 𝒮.home 𝒮.𝔽
  (D steps b : ℕ)
  T : (x.job 𝒮.late).Data w.zone count apart inf (Fin 𝒮.letters) 𝒮.θ 𝒮.γ D steps b n Φ
  dividingLine : T.V.StandardDividingLine T.degrees
  loose : (T.V.plain T.V.poles).Loose 𝒮.C (𝒮.size + 2 : ℝ)⁻¹
  decide : ∀ α ≥ 𝒮.π.α / 384, ∃ a : Fin 𝒮.letters → Op (𝒮.home.tame w.zone count apart).L, (∀ i, a i ∈ T.V.letters T.V.poles ∧ Lies (rows ∪ shared) (a i)) ∧
    Prime.Decide (𝒮.home.tame w.zone count apart) (fun _ : Unit => T.V.plain T.V.poles) (fun _ => loose.t) (fun _ => a) (2 * 𝒮.η) α ⌈𝒮.θ / 𝒮.γ⌉₊ {()} (r + (D + 1) + 2 / 𝒮.η)

namespace TestedTerm
variable {𝒮 w count apart} {x : Query.Task place} {r : ℕ} (t : 𝒮.TestedTerm w count apart x r) (fixed : 𝒮.Fixed w) (pos : 0 ≤ 𝒮.C) (j : ℕ) (gap : (ℕ → (𝒮.home.hosts.banded w.zone).ring → ℝ) → ℝ)

abbrev above := t.T.fair.over 𝒮.closed fixed (x.job 𝒮.late).slope

abbrev test := (t.T.V.termSharedConstants t.T.V.poles).test t.loose pos

set_option maxHeartbeats 1600000 in
def QuotientRoundingBound (V : (𝒮.𝒬.stage.Y t.n).Cx H) (row := (x.job 𝒮.late).site.add (Dir.one.by (place x.toSpot).offset)) (C := 𝒮.C * 2) (α := 𝒮.π.α / 8) :
    Prop := ∀ {c : (𝒮.home.ground w.zone count apart).Cell tripleUltrafilter}, c.Within r → c.IsPower → ∀ Y, ∃ dividingLine, ∀ g Q,
  letI J := x.job 𝒮.late; letI U := (t.above fixed).frame.j Y; (t.T.V.tuple t.T.V.poles).IsSub U → t.T.Rounds dividingLine U g Q →
    𝒮.π.k * t.T.m' * (w.mean 𝒮.home.hosts ((𝒮.𝒟.first row j t.n V - 𝒮.𝒟.first row j t.n Q) ∘ (towerLevels j).q) c.slow / x.m) ≤
      (t.test pos).val c U + C * (J.K * (t.T.V.excess J.M.l U + J.K * (J.M.ε * t.T.m'))) + α + gap c.slow

set_option maxHeartbeats 1600000 in
def WholeQuotientBound (V : (𝒮.𝒬.stage.Y t.n).Cx H) (row := (x.job 𝒮.late).site.add (Dir.one.by (place x.toSpot).offset)) (α := 𝒮.π.α / 16) : Prop :=
  ∀ ⦃c : (𝒮.home.ground w.zone count apart).Cell tripleUltrafilter⦄, c.Within r → c.IsPower → letI J := x.job 𝒮.late
    (t.test pos).val c ⊤ ≤ 𝒮.π.k * t.T.m' * (w.mean 𝒮.home.hosts (𝒮.𝒟.first row j t.n V ∘ (towerLevels j).q) c.slow / x.m) +
      𝒮.C * 4 * (J.K * (t.T.V.excess J.M.l ⊤ + J.K * (J.M.ε * t.T.m'))) + α + gap c.slow

def loss (N : ℕ → (𝒮.home.hosts.banded w.zone).ring → ℝ) : ℝ := 𝒮.π.sides * t.T.m' * ∑ k, |(x.neutral k).γ / 𝒮.𝒬.M.ε +
  w.mean 𝒮.home.hosts (𝒮.𝒟.first ((𝒮.𝒬.site x.r (x.g + grid 𝒮.𝒬.M.q' 0 ((place x.toSpot).side.row k) 0)).add (Dir.one.by (place x.toSpot).later))
    j t.n ((x.neutral k).Q t.n) ∘ (towerLevels j).q) N| / x.m

set_option maxHeartbeats 1600000 in
def Lifts (s : ℝ) (Q : (𝒮.𝒬.stage.Y t.n).Cx H) (D := 𝒮.𝒟.moved 𝒮.𝒬.M (𝒮.𝒬.site x.r x.g) (place x.toSpot).later j t.n Q) : Prop :=
  ∀ {I : Type} [Countable I] {𝒰 : Ultrafilter I} {π} (e : 𝒰.map π = tripleUltrafilter) (c : (𝒮.home.ground w.zone count apart).Cell 𝒰),
  (c.along π e).Within r → (c.along π e).IsPower → ∃ (c' : (𝒮.home.ground w.zone count apart).Cell 𝒰) (P : _), c.Embeds c' ∧ (t.T.V.tuple t.T.V.poles).IsLift c' e P ∧
    (t.above fixed).frame.tilt (c'.along π e) (Ground.Cell.limit P) + t.T.m' / x.m * s * w.mean 𝒮.home.hosts (D ∘ (towerLevels j).q) c.slow +
      (x.job 𝒮.late).ε (𝒮.C * 4) 𝒮.π.k * ((t.test pos).t (c'.along π e) ⊥ P - 𝒮.π.α / 8 - gap c.slow) ≤
        (t.T.V.excess 𝒮.𝒬.M.l ⊤ + (x.job 𝒮.late).ε (𝒮.C * 4) 𝒮.π.k * (t.test pos).val (c.along π e) ⊤)⁺

end TestedTerm

def _root_.FormsAsCovers.Summit.Prime.Term.Query.Task.Whole {𝒬 : Query E} {π} {place : ∀ x : 𝒬.Spot, x.Place π} (x : Query.Task place) (κ μ : ℝ) (n) (V : (𝒬.stage.Y n).Cx H) : Prop :=
  letI S := 𝒬.site x.r (x.g + grid 𝒬.M.q' 0 (place x.toSpot).b 0)
  Products.Rough.IsTame (F.deg 1 n) κ (μ * 𝒬.stage.unit n) V ∧ S.Rounds (fun a : Finset.Iic 𝒬.M.q => tick .one 𝒬.M.q a) (fun _ => S.rel) (𝒬.M.η * x.m) n V

set_option maxHeartbeats 1600000 in
variable (place) in
def Serves : Prop := ∀ u : ℝ, ∃ U ∈ 𝓝 u, ∀ (w : Weight Λ) (fixed : 𝒮.Fixed w) (pos : 0 ≤ 𝒮.C) (j : ℕ → ℕ) (x : ℕ → Query.Task place) (V Q : ℕ → ∀ n, (𝒮.𝒬.stage.Y n).Cx H) (sign : ℕ → ℝ)
  (late : ℕ → ℕ → Set ι), (flow Λ).pos '' tsupport w.ψ ⊆ U ∩ Set.Icc (-𝒮.y) 𝒮.y → (∀ l, l ≤ j l ∧ (towerLevels (j l)).Carries w.ψ ∧ |sign l| = 1 ∧ ∀ b, late l b ∈ F.𝒰) →
    (∀ l, (x l).A ≤ 𝒮.C) → (∀ l, ∃ κ > 0, ∃ μ, ∀ᶠ n in F.𝒰, (x l).Whole κ μ n (V l n)) → (∀ l, ∃ κ > 0, ∃ μ, ∀ᶠ n in F.𝒰, (x l).Rounds κ μ n (Q l n)) →
    ∃ (rows shared : Set Site) (count : (rows ∪ shared).Countable) (apart : Disjoint rows shared) (t : ∀ l, 𝒮.TestedTerm w count apart (x l) l) (gap : ℕ → _ → ℝ),
      (∀ l, (t l).n ∈ late l (t l).b ∧ (t l).QuotientRoundingBound fixed pos (j l) (gap l) (V l _) ∧ (t l).WholeQuotientBound pos (j l) (gap l) (V l _) ∧
        (t l).Lifts fixed pos (j l) (fun N => gap l N + (t l).loss (j l) N - 3 * 𝒮.π.α / 32) (𝒮.π.lift * sign l) (Q l _)) ∧
      (∀ c : (𝒮.home.ground w.zone count apart).Cell tripleUltrafilter, (∀ l, 0 ≤ gap l c.slow) ∧ Tendsto (gap · c.slow) atTop (𝓝 0)) ∧
      (∀ α ≥ 𝒮.π.α / 384, ∀ k s r, ∃ a : ℕ → Fin 𝒮.letters → Op (𝒮.home.tame w.zone count apart).L, (∀ l i, a l i ∈ ((t l).T.V.plain (t l).T.V.poles).ops ∧ Lies (rows ∪ shared) (a l i)) ∧
        Prime.Decide (𝒮.home.tame w.zone count apart) (fun l => (t l).T.V.plain (t l).T.V.poles) (t · |>.loose.t) a (2 * 𝒮.η) α k s r) ∧
      (haveI := (tames 𝒮.home.hosts w.zone count apart 𝒮.closed tripleUltrafilter).isNormal; 
        Exhaust (A := 𝒮.home.tame w.zone count apart) (V := fun l : ℕ => (t l).T.V.tuple (t l).T.V.poles) (fun l => ((t l).above fixed).closure) (fun l : ℕ => (t l).test pos) (𝒮.π.α / 4))

end Stand
end FormsAsCovers.Summit.Prime.Term
