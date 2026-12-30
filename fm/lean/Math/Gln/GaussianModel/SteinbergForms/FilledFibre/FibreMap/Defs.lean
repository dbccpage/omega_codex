import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.SpannedSections

noncomputable section

namespace SteinbergForms.Filling
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filter
open SteinbergRankThree (Bop)
open SteinbergRankThree.Datum (ℓ)
open scoped MatrixGroups

variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] {Ω Ω₀ K : Lin} [Tensor Ω] [Tensor Ω₀] [Tensor K] [ValuedField K] {Y : Fibre n K} {G ι : Type} [Group G] [Fintype ι]

namespace Fibre.Toric
variable (T : Y.Toric G) (φ : Y.Pt → SitedFieldEmbedding Ω K)

def Spanned (w ε : ℝ) (A : Y.Pt → K.Sub ι) : Prop := ∃ (κ : Type) (_ : Fintype κ) (f : Y.Pt → K.Map κ ι), Y.IsMatrix (w • .std n 1) f ∧
  ∀ b r g, ((T.vertex b r).mean fun y => dist (f (T.move g y)).range (A (T.move g y))) ≤ ε

structure IsMap (act : G × SL(n, ℚ_[ℓ]) → SitedFieldEmbedding Ω Ω) : Prop where
  near {ι : Type} [Fintype ι] (X : Ω.Sub ι) : ∀ ε > 0, ∃ w > 0, T.Spanned w ε (φ · X)
  move (b r g) : ∀ᶠ y in (T.vertex b r).mean.ae, φ (T.move g y) = (φ y).comp (act g)

def Scales (flow : ℝ → SitedFieldEmbedding Ω₀ Ω) : Prop :=
  ∀ {ι : Type} [Fintype ι] (X : Ω₀.Sub ι), ∀ ε > 0, ∃ w > 0, ∀ s, T.Spanned (Real.exp s * w) ε (φ · (flow s X))

end Fibre.Toric

variable (Y) in
def Fibre.Kills (C : ℝ) : Prop := ∀ {A B : Y.Pt → K.Sub Unit} {D : Divisor n} {τ δ : ℝ},
  (∀ ε > 0, ∃ E, Y.gauss.Spanned E ε A) → (∀ ε > 0, ∃ E, Y.gauss.Spanned E ε B) → D.Ample → 0 < τ → 0 < δ →
    ∃ c ∈ Y.forms D, 1 - Y.gauss.rank c ≤ C * (Y.gauss.mean fun y => dist (A y) (B y)) / τ + δ ∧
      Y.gauss.mean ({y | τ ≤ dist (A y) (B y)}.indicator fun y => (c y).rank) ≤ δ

end SteinbergForms.Filling
