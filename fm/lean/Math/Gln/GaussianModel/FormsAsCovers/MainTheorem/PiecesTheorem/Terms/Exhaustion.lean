import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.TestHypotheses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Solutions.GeometricTerms

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace FormsAsCovers.Summit.Prime.Term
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

variable {G : Main.Given} {C : Main.Choices G} {P ι P₀ : Type} [Limit.Divisors P] {d : ℕ} [NeZero d] {X : Model P d} {H : (convex P).Convex} {F : Products.Lat.Frame ι X H} {E : Stage F}
  [FormsAsCovers.Graph.Meets 1 P₀] {W : Counted P₀} {A : W.Atlas} {pull : (P₀ → ℝ) → P → ℝ} {i₀ : Op (Far.Const C.L) →ₒ X.k} {κ₀} {S : Settled i₀ κ₀ E}

attribute [local instance] Settled.field

namespace Stand
variable {𝒮 : Stand A pull C.tower.towerLevels.C S} {place : ∀ x : 𝒮.𝒬.Spot, x.Place 𝒮.π} {w : Weight C.Λ} {rows shared : Set Site} {count : (rows ∪ shared).Countable}
  {apart : Disjoint rows shared} (fixed : 𝒮.Fixed w) (pos : 0 ≤ 𝒮.C)

def TestedTerm.IsSolved {x : Query.Task place} {r} (t : 𝒮.TestedTerm w count apart x r) : Prop := ∀ [(𝒮.home.tame w.zone count apart).IsNormal] (D : LieCover C.Λ) (U cl),
  (t.T.V.tuple t.T.V.poles).IsSub U → 𝒮.home.hosts.isGeneric.algebraic 𝒮.𝔽 tripleUltrafilter cl ((𝒮.home.hosts.isGeneric.whole tripleUltrafilter).incl U) →
    (𝒮.home.tame w.zone count apart).Fixes (w.group 𝒮.home.hosts D ⊓ (t.T.V.tuple t.T.V.poles).group) U → w.Solved C.Fr 𝒮.home.hosts C.recurrence (t.test pos) (𝒮.π.α / 4) U

theorem exhaust {Q} (obeys : C.tower.Obeys Q) (same : 𝒮.𝔽 = C.surface.F) {x : ℕ → Query.Task place} (t : ∀ l, 𝒮.TestedTerm w count apart (x l) l) (solved : ∀ l, (t l).IsSolved pos) :
    haveI := (tames 𝒮.home.hosts w.zone count apart 𝒮.closed tripleUltrafilter).isNormal
    Exhaust (A := 𝒮.home.tame w.zone count apart) (V := fun l : ℕ => (t l).T.V.tuple (t l).T.V.poles) (fun l => ((t l).above fixed).closure) (fun l : ℕ => (t l).test pos) (𝒮.π.α / 4) := by
  cases 𝒮; dsimp only at same; subst same
  exact exhaust_of w obeys _ (fun l => (t l).above fixed) (fun _ => Piece.group_eq ..) ((t 0).Φ.sites w.zone count apart (t 0).inf).splits (by positivity) fun l => @solved l

end Stand
end FormsAsCovers.Summit.Prime.Term
