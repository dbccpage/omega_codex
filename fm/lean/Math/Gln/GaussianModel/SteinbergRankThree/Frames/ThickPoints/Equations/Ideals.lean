import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Equations.Isotropy
import Gln.GaussianModel.SteinbergRankThree.Frames.RationalField

namespace SteinbergRankThree.Surface.Var.Symmetries
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P}
  {v : S.Var} {Φ : Type} [Group Φ] [TopologicalSpace Φ] (R : v.Symmetries Φ)

structure Holds (s : Set ℝ) (t ε : ℝ) (Y A : Ω.Sub Unit) : Prop where
  left : R.field Y
  right : R.field A
  le (φ) : (R.scaling φ).scale ∈ s → ∀ᶠ ψ in plateau G ((R.scaling φ).scale * t), v.acts ψ (R.act φ Y) (R.act φ A) ≤ ε

def HasIdeals : Prop := ∀ {s : Set ℝ} {t T : ℝ}, s.Finite → 0 < t → t < T → ∀ ε > 0, ∃ Y A, 0 < exc ⊤ A ∧ R.Holds s t (ε * exc ⊤ A) Y A ∧
  ∀ᶠ E in plateau G T, v.leaves E Y A ≤ ((t / T) ^ 2 + ε) * exc ⊤ A

end SteinbergRankThree.Surface.Var.Symmetries
