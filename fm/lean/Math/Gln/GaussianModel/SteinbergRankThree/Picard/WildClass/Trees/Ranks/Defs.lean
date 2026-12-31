import Gln.GaussianModel.SteinbergRankThree.Lamination.Diagonals.Weights
import Gln.GaussianModel.SteinbergRankThree.Lamination.FrameRank.FundamentalDomain

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half MeasureTheory Finset

structure Rooted (ι : Type) where
  root : ι
  up : ι → ι
  depth : ι → ℕ
  depth_lt {b} : b ≠ root → depth (up b) < depth b

namespace Rooted

variable {ι : Type} [Fintype ι] [DecidableEq ι] (F : Rooted ι)

def edges : Finset ι := univ.erase F.root

@[simp] theorem mem_edges {b} : b ∈ F.edges ↔ b ≠ F.root := by simp [edges]

def load (p : ι → ℝ) : ι → ℝ := ∑ b ∈ F.edges, (Pi.single (F.up b) (p b) + Pi.single b (p b))

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] (L : Label K (ι → Hs) (ι → Γ) (ι → G)) (ψ : ι → Gt → ℝ)

def Bears (p : ι → ℝ) : Prop := ∀ b ≠ F.root, IsEdge (ψ b) ∧ ∀ u, ψ b u ≤ p b

def ideal (S : Finset ι) (w : ι → ℝ) : L.Sub :=
  L.T (.pi fun b => canonical (w b)) ((piWeight fun b => metric (w b)) * ∏ b ∈ S, graphWeight (F.up b) b (ψ b))

def rank (w : ι → ℝ) : ℝ := realModuleDim₂ (L.sections (.pi fun b => canonical (w b))) - realModuleDim₂ (⨆ b ∈ F.edges, F.ideal L ψ {b} w)

def lead : ℝ := L.unit * (haarRatio / 2) ^ Fintype.card ι * rate ^ 2 * ∏ b ∈ F.edges, ∫ u, ψ b u ^ 2

end Rooted

end SteinbergRankThree.Lam
