import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Solutions.Exhaustion
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.BaseAtlas

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent QuaternionForms Grand Filter Powers FormsAsCovers.Near.Diagonal Prime.Yoneda FibreRefinement
open Grand.Limit (Divisors IsConvex units)
open Far.Wild.Base (chained)
open scoped Grand.Volume
open FibreRefinement (LocalTestData)
open FormsAsCovers.Summit.Prime.Term (Floor Footing)

variable {G : Main.Given} {C : Main.Scene G} {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {A : C.base.counted.Atlas} {pull} {f : A.model.Lower X pull}
  {H : (Summit.convex P).Convex}

structure _root_.FormsAsCovers.Summit.Prime.Term.Floor.IsLevel {Y : X.Over} {i : Laurent.Op (Far.Const C.L) →ₒ Y.C} {home : ClosureSquareData i} (Φ : Floor H f home C.surface.F) (p : Prime.Weight C.Λ)
    (D : Summit.Generic.Scale ℕ (Y.all.rich H)) (h Ψ : Deg H) : Prop where
  agrees : ∃ U : ℕ → Main.Upper C, (∀ E : LieCover C.Λ, ∀ᶠ k in atTop, E.cover.field ≤ (U k).surface.F.field) ∧ ∀ {rows shared : Set Site} (count apart inf) (cell),
    AreLevel p (M := home) (rows := rows) (shared := shared) (count := count) (apart := apart) cell →
      ∀ j, Agrees (Φ.sites p.zone count apart inf) (home.inner (U j).surface.F p.zone count apart) cell D h
  clears : Φ.baseComparison₃.Clears
  ray : ∃ (Θ z z' : Deg H) (e : ℝ) (t : ℕ), (z.1 = pull (zerosOf Φ.flowed (1, 0)) ∧ z'.1 = pull (zerosOf Φ.flowed (0, 1))) ∧
    FibreRefinement.Slant X Θ.1 z.1 z'.1 e ∧ Ψ = Θ + t • (z + z')

end FormsAsCovers.Summit.Fibres.Finer
