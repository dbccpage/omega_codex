import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.FibreData
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.FrameMultiple

noncomputable section
namespace SteinbergForms.Filling.Stokes
open GaussianFoundations Maass RankTwoForms ValuedField MeasureTheory MulOpposite Filter Topology Set
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Setting Pt Roots)
open Limit (Common Outline Level)
open scoped Pointwise
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G ι κ : Type} [Group Γ] [Group G] [Fintype ι] [Fintype κ]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G} [m.AtLeastTwo] {X : Region L} {K' : Lin} [Tensor K'] [ValuedField K']

structure ActsAt {C : Common L} {P : Outline} (N : Level C P) (D : κ → Divisor (m + 1)) (E : ι → Divisor (m + 1)) (q : ι → κ → G × Pt (m + 1) → Bop K)
    (Y : Set (G × Pt (m + 1))) (U : Set G) (r θ ε : ℝ) (u : κ → Bop K) (A : Matrix ι κ (Bop K)) : Prop where
  trim (j) : Deep 0 (u j) ∧ N.copies * (1 - u j).rank ≤ ε
  deep (i j) : Deep (-ε) (A i j)
  top (i j) : (N.sec (1, 0) (E i) (E i)).top * A i j = A i j ∧ A i j * (N.sec (1, 0) (D j) (D j)).top = A i j
  low (i j) : ∀ x ∈ Y, ‖x.2.base - P.area.centre‖ ≤ r → ∃ c, Nearly (C.room 4) ε c ∧
    Cells.Low (L.left c (L.left (q i j x) (op (u j) • N.frame (D j)) - op (A i j * u j) • N.frame (E i))) (x.1 • U)
      {z | Cells.apart x.2 z ≤ r ∧ z.base ∈ P.disc N.depth} θ

variable (X) in
def Region.Staged {ν : Type} [Finite ν] (𝒴 : ℕ → Filter (Roots ℂ_[ℓ])) (W : Walls m) (D : κ → Divisor (m + 1)) (E : ι → Divisor (m + 1)) (q : ι → κ → X.forms)
    (M : K'.Mod ν) (v : ℝ) : Prop := (∃ N ∈ 𝓝 1, X.Z.O * N ⊆ L.window) ∧
  ∃ C : Common L, C.unit = listUnit L ∧ C.room 4 ⊆ L.sites ∪ X.sites ∧ ∃ R < (1 : ℝ), ∃ μ > 0,
  ∀ (θ : ℝ) (s : Finset ℝ), ∀ ε > 0, ∃ (U : ℕ → Set G) (r : ℕ → ℝ), (∀ k, U k ∈ 𝓝 1 ∧ 0 < r k) ∧ ∀ Q, ∀ᶠ k in X.𝒦, ∀ᶠ y in 𝒴 k,
    y ∈ X.A.set μ ∧ ∃ P : Outline, P.area.centre = y ∧ P.slack ≤ ε ∧ Metric.closedBall y (r k) ⊆ P.area.set 1 ∧
      ∀ p, Level.Eventually C P p → ∃ N, p N ∧ (∀ j, ∀ z ∈ (N.list (1, 0)).piece j, ‖z.entry‖ ≤ R) ∧
        ∃ u A, ActsAt N D E (fun i j => (q i j).1 k) (X.Z.O ×ˢ region X.A W Q) (U k) (r k) θ ε u A ∧
          ∀ t ∈ s, |N.copies * len ((Bop.toMap A).act (ball 0)) (ball t) - len M (ball t) / v| ≤ ε

def Region.Restriction.Staged {Y : Fibre (m + 1) K'} (ρ : X.Restriction Y) (𝒴 : ℕ → Filter (Roots ℂ_[ℓ])) : Prop :=
  ∀ (a : X.ring.Matrix) (q : a.ι → a.κ → X.forms), (∀ i j, X.incl (q i j) = a.entry i j) →
    (∀ i j, q i j = 0 ∨ ∃ F ∈ poles (coords m), F ≤ a.target i - a.source j ∧ X.AnnulusValuationGe (q i j).1 (low ·.2 F)) → ∀ (W : Walls m) [Fence W],
      (∀ D ∈ a.divisors, D.Ample ∧ D ∈ poles W) → X.Staged 𝒴 W a.source a.target q ((Y.matrix a.source a.target (a.entry.map ρ.res)).act (ball 0)) Y.unit

end SteinbergForms.Filling.Stokes
