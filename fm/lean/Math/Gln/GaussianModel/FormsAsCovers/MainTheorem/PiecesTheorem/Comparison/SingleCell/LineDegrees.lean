import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.SingleCell.LineDivisibility
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.TupleOverCover

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Prime.Term
open QuaternionForms hiding len img
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Variety Filter Powers FormsAsCovers.Near Model Model.Over FormsAsCovers.Tuples
open Grand.Limit (Divisors)
open Yoneda hiding stack blocks along
open Closed
variable {P : Type} [Divisors P] {d n : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {o h u : Deg H} {M : Y.Mod H} {Z : Products.GradedSubmodules M} {ω : Windows}
namespace Piece
variable {P₀ : Type} {d₀ : ℕ} [FormsAsCovers.Graph.Meets d₀ P₀] {L : Lin} [World L] [Arith L] {W : Counted P₀} {A : W.Atlas} {pull : (P₀ → ℝ) → P → ℝ} {i : Op (Far.Const L) →ₒ Y.C}
  {f : A.model.Lower X pull} {home : ClosureSquareData i} {F : CoverField L} [IsCover F] {Φ : Floor H f home F} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  {z : Zone (Weil L) G} {rows shared : Set Site} {count : (rows ∪ shared).Countable} {apart : Disjoint rows shared} {inf : rows.Infinite}
  {V : Piece (Φ.sites z count apart inf) Z ω o h n} {p : V.inner.Poles (Φ.sites z count apart inf).splits} (fair : V.HasAdmissiblePoles p) {l : ℝ}
variable {Ω' : Type} [OpField Ω'] {ψ : Φ.U.F →ₒ Ω'} {plane : Yoneda.Plane Φ.Λ.exchange ψ Φ.baseComparison₃.reserved} {line : Standard Φ.Λ.exchange ψ Φ.baseComparison₃.reserved}

theorem jets_dividingLine (𝒪 : Yoneda.Order Y.C Φ.U.F) (flat : ∃ Z : X.Over, Z.flat = Y) (two : d₀ + 1 = 2) (fixes : ∀ s, Yoneda.Fixes Φ.B s) (own : plane.IsLine (T := Φ.baseComparison₃) line) (D : ℕ) (u : ℕ × ℕ × ℕ → Φ.U.F)
    (near : Filter.Tendsto ((Φ.U.along _ Φ.same).ι <| u ·) tripleUltrafilter ((f.under Y).nearby (Yoneda.poles (Yoneda.marked Φ.holds) (D, D)))) (off : Lies Φ.baseComparison₃.reservedᶜ u) :
    ∃ z, line.Jets D (Yoneda.up ψ (FormsAsCovers.Summit.mk₃ u)) z := by
  obtain ⟨Z, rfl⟩ := flat
  exact own.jets D (IsBase.hasRatios Φ.U Φ.Λ two fixes Φ.line.base Φ.same 𝒪 D near) off

variable (V) in
abbrev dividingLineOf [IsChain Y (ω.deg d h)] (flat : ∃ Z : X.Over, Z.flat = Y) (two : d₀ + 1 = 2) (fixes : ∀ s, Yoneda.Fixes Φ.B s) (own : plane.IsLine (T := Φ.baseComparison₃) line) {C : ℕ → ℕ}
    (within : (Φ.sites z count apart inf).Within (home.inner F z count apart)) (div : ∀ k : ℕ, Yoneda.Divides Φ.holds A (1 / (k + 1)) (C k)) : V.StandardDividingLine C :=
  letI jets (D u a b) (m : (Φ.sites z count apart inf).Φ (FormsAsCovers.Summit.mk₃ u) ∈ Set.range (home.inner F z count apart).ι) :=
    (jets_dividingLine (Φ.sites z count apart inf).order flat two fixes own D u a b).imp fun _ k => (Standard.jets_bounded within).2 ⟨k, m⟩
  ⟨line.bounded within, fun k _ p _ _ => IsBase.isFrac_dividingLine V.G Φ.line _ jets (div k) p, fun _ => IsBase.constant_dividingLine V.G _ jets within⟩

end Piece
end FormsAsCovers.Summit.Prime.Term
