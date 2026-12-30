import Gln.GaussianModel.SteinbergRankThree.GaussPoints.MultiplicityLaws
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.PointTypes.Defs

noncomputable section
namespace SteinbergRankThree.Gauss
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField Hodge
open scoped ENNReal NNReal

variable {F : Lin} [Tensor F] {k : SubField F} {I : Type*}

def Fibre.HasPackings (B : Fibre k) : Prop :=
  ∀ (ι : Type) [Finite ι] [Nonempty ι], ∃ Φ : F.Sub (ι ⊕ Unit), IsPacking Φ ∧ k Φ ∧ IsPacking (B.c Φ)

def Fibre.Isolated (B : Fibre k) (a b : Letters F) (s : Finset I) (g : I → B.Arc → ℝ≥0∞) : Prop := ∃ (e : _) (G : I → B.Arc → ℝ≥0∞),
  B.Order a e ∧ (s : Set I).Pairwise (fun i j => G i ⊓ G j = 0) ∧ ∀ i ∈ s, B.Order b (G i) ∧ g i ≤ e ∧ ∀ w, g i w ≠ 0 → e w ≤ G i w

def Fibre.Triangular (B : Fibre k) (a : Letters F) (r : ℕ) (g : ℕ → B.Arc → ℝ≥0∞) : Prop :=
  ∀ i < r, ∃ h, B.Order a h ∧ h ⊓ g i = 0 ∧ ∀ j < i, g j ≤ h

variable [Complete F] {V : Hodge.Variety F} (M : Multiplicity V)

structure Multiplicity.HasCells : Prop where
  dense : Dense {A : F.Sub Unit | V.Finite (sys ⊤ A)}
  cell (s : Finset (F.Sub Unit)) {η : ℝ} : 0 < η → ∃ Δ : Cell F, ∃ m > 0, Δ.Valid V.toPolarised ∧ M.Fills Δ m ∧
    ∀ (B : Fibre V.const) (y : B.Rat) (w), ∀ A ∈ s, Δ.order y w ≤ w.ord η A (y.x A)

variable {B : Fibre V.const} (l : Filter B.Rat) (A : F.Sub Unit) (δ : ℝ)

variable (B) in
structure Multiplicity.Thick (a : Letters F) (Γ : Cell F) (m : ℝ) : Prop where
  valid : Γ.Valid V.toPolarised
  le : Γ.letters ≤ a
  fills : M.Fills Γ m
  tube (y : B.Rat) (w) : Γ.order y w ≠ 0 → w.centre.gap y A ≤ δ

def Multiplicity.Sharp : Prop := ∃ (Γ Δ m m' : _) (r : ℕ) (a b : Letters F), M.Thick B A δ a Γ m ∧ M.Thick B A δ a Δ m' ∧ a.Finite V ∧
  b + Δ.letters ≤ a ∧ a.cls V ⬝ a.cls V < r * m' + m ∧ ∀ S ∈ l, ∃ y : ℕ → B.Rat, (∀ i < r, y i ∈ S) ∧ B.Triangular b r fun i => Δ.order (y i)

end SteinbergRankThree.Gauss
