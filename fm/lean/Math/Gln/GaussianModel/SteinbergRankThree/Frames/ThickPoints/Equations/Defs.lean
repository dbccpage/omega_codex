import Gln.GaussianModel.SteinbergRankThree.Frames.RationalField

noncomputable section

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P}
  {v : S.Var} {Φ : Type} [Group Φ] [TopologicalSpace Φ]

variable (v) in
structure IsEquation (δ : ℝ) (ψ Ψ : Profile G) (Y A : Ω.Sub Unit) : Prop where
  pos : 0 < exc ⊤ A
  holds : v.acts ψ Y A ≤ δ * exc ⊤ A
  cuts : (exc ⊤ A - v.acts Ψ Y A) * Ψ.area ≤ (1 + δ) * exc ⊤ A * ψ.area

def Symmetries.HasEquations (R : v.Symmetries Φ) : Prop := ∀ (s : Finset Φ) (Ψ : Profile G),
  (∀ φ ∈ s, tsupport ((R.scaling φ).app Ψ) ⊆ S.nhd) → ∀ t > 0, ∀ δ > 0, ∀ᶠ ψ in plateau G t, ∃ Y A, R.field Y ∧ R.field A ∧
    ∀ φ ∈ s, v.IsEquation δ ((R.scaling φ).app ψ) ((R.scaling φ).app Ψ) (R.act φ Y) (R.act φ A)

end SteinbergRankThree.Surface.Var
