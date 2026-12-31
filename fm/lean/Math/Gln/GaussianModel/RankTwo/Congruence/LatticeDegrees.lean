import Gln.GaussianModel.RankTwo.Congruence.Rows.Witness
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Rank

noncomputable section
namespace RankTwoForms.Congruence
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField

structure Block (K : Lin) [Tensor K] (P : Type) where
  kernel : P → K.Sub Unit
  [hasLim : HasLim kernel]
  (rank degree : ℝ)
  (θ e : ℝ)

attribute [instance] Block.hasLim

variable {K : Lin} [Tensor K] {P ι : Type} [Fintype ι] (w : Weight P) (cell : P → ι) (V : Block K P) (Λ : ℝ)

namespace Block

def sys : Samp K P := sampledSystem₂ ⊤ V.kernel

def steps : ℝ := Λ / (V.degree * V.rank) + 1

structure Fine : Prop where
  rank_pos : 0 < V.rank
  degree_pos : 0 < V.degree
  hasRank : V.sys.HasRank w V.rank
  e_pos : 0 < V.e
  e_le : V.e * Λ ^ V.steps Λ ≤ V.θ

def Gains [ValuedField K] (r : ℝ) (M : K.Mod Unit) (A : P → K.Sub Unit) (a : ℝ) : Prop :=
  Witnessed w M A V.kernel V.θ V.e (V.steps Λ) (a * r / V.degree)

end Block

variable [ValuedField K] (B : ι → Set (Block K P × Block K P)) (r : ℝ)

def RowDegree (M : K.Mod Unit) (A : P → K.Sub Unit) (i : ι) (a : ℝ) : Prop := ∃ X ∈ B i, X.1.Gains (w.restrict (cell ⁻¹' {i})) Λ r M A a

def ColumnDegree (M : K.Mod Unit) (A : P → K.Sub Unit) (i : ι) (b : ℝ) : Prop :=
  ∃ X ∈ B i, X.2.Gains (w.restrict (cell ⁻¹' {i})) Λ (r * X.1.rank) M (fun z => A z ⊔ X.1.kernel z) b

def Bounds (R : Bool → ι → ℝ → Prop) (n : ℝ) (u : ι → ℝ) : Prop :=
  ∀ (χ : ι → Bool) (a : ι → ℝ), (∀ i, R (χ i) i (a i)) → ∑ i, a i ≤ n + ∑ i with χ i, u i

def Compares (M : Bool → K.Mod Unit) (A : P → K.Sub Unit) (ψ : ι → ℝ) (η : ℝ) : Prop := ∃ x y : ι → ℝ, (∀ i, 0 ≤ x i * y i) ∧ ∑ i, (x i + y i) ≤ η ∧
  Bounds (fun j => RowDegree w cell Λ B r (M j) A) (1 + η) (x - ψ) ∧ Bounds (fun j => ColumnDegree w cell Λ B r (M j) A) (1 + η) (y + ψ)

end RankTwoForms.Congruence
