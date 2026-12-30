import Gln.GaussianModel.Foundations.Statement.Tripods

namespace GaussianFoundations.Lines
open Galois Flags
variable {Ω : Lin} [Tensor Ω] [Complete Ω]

def Flags.HasChar (A : Flags Ω) (p : ℕ) : Prop := p.Prime ∧ HasGraph A (A.rescale p)

variable (Ω) in
structure TheoryIn : Prop where
  unique {A A' : Flags Ω} {L L'} : A.IsTripod → A'.IsTripod → IsGraph A A' L → IsGraph A A' L' → L = L'
  hasGraph_map {A A' : Flags Ω} {Ω' : Lin} [Tensor Ω'] [Complete Ω'] (j : SitedFieldEmbedding Ω Ω') : A.IsTripod → A'.IsTripod →
    (HasGraph (A.map j) (A'.map j) ↔ HasGraph A A')
  isLine_map {A : Flags Ω} {Ω' : Lin} [Tensor Ω'] [Complete Ω'] (j : SitedFieldEmbedding Ω Ω') : (A.map j).IsLine ↔ A.IsLine
  isLine_rescale (A : Flags Ω) [A.IsLine] {q : ℝ} : 0 < q → (A.rescale q).IsLine
  hasGraph_rescale {A A' : Flags Ω} [A.IsLine] [A'.IsLine] {q : ℝ} : 0 < q → HasGraph A A' → HasGraph (A.rescale q) (A'.rescale q)
  times (A : Flags Ω) [A.IsLine] {S : Space Ω} : S.IsSpectator → (A.times S).IsLine ∧ HasGraph (A.times S) A
  straight {A A' : Flags Ω} [A.IsLine] [A'.IsLine] {L} : IsGraph A A' L → IsStraightGraph A A' L
  symm {A A' : Flags Ω} [A.IsLine] [A'.IsLine] : HasGraph A A' → HasGraph A' A
  trans {A A' A'' : Flags Ω} [A.IsLine] [A'.IsLine] [A''.IsLine] : HasGraph A A' → HasGraph A' A'' → HasGraph A A''
  of_isomorphic {A A' : Flags Ω} [A.IsLine] [A'.IsLine] : Isomorphic A A' → HasGraph A A'
  isomorphic {A A' : Flags Ω} [A.IsLine] [A'.IsLine] : (⊤ : SubField Ω).Rich → HasGraph A A' → Isomorphic A A'
  period {A : Flags Ω} [A.IsLine] {q : ℝ} : 1 < q → HasGraph A (A.rescale q) → ∃ p n : ℕ, A.HasChar p ∧ q = p ^ n
  char_unique {A : Flags Ω} [A.IsLine] {p p'} : A.HasChar p → A.HasChar p' → p = p'
  same {A A' : Flags Ω} [A.IsLine] [A'.IsLine] {p} : A.HasChar p → A'.HasChar p → ∃ q > 0, HasGraph A (A'.rescale q)
  points {A : Flags Ω} [A.IsLine] {p} : A.HasChar p → ∃ P : ZMod p ↪ A.Point, (P 0).step = A.x ∧ (P 1).step = A.m ∧ ∀ a ≠ 0, ∀ b,
    (A.about (P b).step (P (a + b)).step).IsLine ∧
      ∃ L, IsStraightGraph (A.about (P b).step (P (a + b)).step) A L ∧ (∀ z, Flags.Box L (P (a * z + b)).step (P z).step) ∧
        ∀ z z', z ≠ z' → IsGraph (A.about (P (a * z + b)).step (P (a * z' + b)).step) (A.about (P z).step (P z').step) L

class Theory : Prop where
  out (Ω : Lin) [Tensor Ω] [Complete Ω] : TheoryIn Ω

end GaussianFoundations.Lines
