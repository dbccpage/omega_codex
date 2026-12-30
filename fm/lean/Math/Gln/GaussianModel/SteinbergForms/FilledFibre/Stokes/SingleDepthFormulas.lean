import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.MatrixImages

noncomputable section
namespace SteinbergForms.Filling.Annulus
open GaussianFoundations Maass RankTwoForms ValuedField Finset Filter
variable [SteinbergRankThree.Datum] {n : ℕ} {K : Fin 2 → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {Y : ∀ i, Fibre n (K i)} (A : Annulus Y)

def Near (a : A.Matrix) (i : Fin 2) (X : (K i).Sub (Σ k, Fin ((Y i).dim (a.target k)))) (θ η : ℝ) : Prop :=
  ValuedField.len ((A.map a i).act (ball 0)) (lat X ⊔ ball θ) + ValuedField.len (lat X) ((A.map a i).act (ball 0) ⊔ ball θ) ≤ η * θ * (Y i).unit

structure Pair where
  thin : A.Matrix
  κ : Type
  [cols : Fintype κ]
  source : κ → Divisor n
  entry : _root_.Matrix thin.ι κ A.B
  source_primitive (j) : (source j).Primitive
  mem (i j) : entry i j ∈ A.sec (thin.target i - source j)

attribute [instance] Pair.cols

variable {A} in
abbrev Pair.deep (a : A.Pair) : A.Matrix := ⟨a.thin.ι, a.κ, a.source, a.thin.target, a.entry, a.source_primitive, a.thin.target_primitive, a.mem⟩

def DeepStokes : Prop := ∀ (J : Type) [Finite J], ∀ ε > (0 : ℝ), ∃ η > 0, ∀ θ > 0, ∀ s : Set A.Matrix, s.Finite → ∀ δ > 0, ∀ᶠ L : ℕ in atTop,
  ∀ (a : J → A.Pair), ∀ v > 0, (∀ j, (a j).thin ∈ s ∧ (a j).thin.size ≤ v ∧ (a j).deep.size ≤ v ∧
      ∀ i, ∃ X, A.Near (a j).thin i X θ (η * v) ∧ A.Near (a j).deep i X (L * θ) (η * v)) →
    ∃ Q m, Q.steps = L ∧ A.Layers Q m θ δ s ∧ ∀ p j,
      Q.len (a j).deep p 0 L ≤ ∑ k ∈ range L, Q.len (a j).thin p k (k + 1) + ε * v * θ * (L * m) ∧
      ∑ k ∈ range L, ValuedField.len ((a j).thin.image Q.value (Q.step p k))
        ((a j).deep.image Q.value (Q.step p 0) ⊔ (a j).thin.goal (Q.step p (k + 1))) ≤ ε * v * θ * (L * m)

end SteinbergForms.Filling.Annulus
