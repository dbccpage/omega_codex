import Gln.GaussianModel.SteinbergForms.HodgeMetric.Lengths.Defs

noncomputable section
namespace SteinbergForms.Crossing.Diagonal
open GaussianFoundations Maass RankTwoForms ValuedField Filling
open SteinbergRankThree (Bop)

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {P : Type} {G : DimGroup} [MulAction G P] (Y : Fibre n K)
  (V : Variety K G P) (pt : Y.Pt → P)

def IsRatio (ε : ℝ) (p q : Y.Pt → Bop K) : Prop :=
  ∃ (k : ℕ) (T : Fin k → Frame K G P) (ψ : Fin k → Cell G) (R : K.Sub (Fin k × Unit ⊕ Unit ⊕ Unit)), (∀ i, V.Fits (T i) (ψ i)) ∧
    (Y.gauss.mean fun y => letI A := R.relImage (Frame.block T ψ (pt y)); exc ((Bop.val (p y)).pair (Bop.val (q y))).range A + rk (A.relImage ⊥)) ≤ ε

open Classical in
def HasLabel (S : Set Y.Pt) (θ : ℝ) : Prop := ∀ ε > 0, ∃ w p q, Y.Integral (.std n w) p ∧ Y.Integral (.std n w) q ∧ IsRatio Y V pt ε p q ∧
  (Y.gauss.mean fun y => len (ball 0) ((p y).lattice ⊔ ball θ) + if y ∈ S then len (ball 0) ((q y).lattice ⊔ ball θ) else lenIn 0 θ (q y)) ≤ ε

def Labelled (Z : Y.Pt → Bool) (θ : ℝ) : Prop := ∃ w, ∃ e : Bool → Y.Pt → Bop K, (∀ i, Y.Integral (.std n w) (e i)) ∧
  ∀ᶠ y in Y.gauss.mean.ae, (e (!Z y) y).lattice ≤ ball θ ∧ (e true y + e false y).lattice = ball 0

end SteinbergForms.Crossing.Diagonal
