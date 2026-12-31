import Gln.GaussianModel.SteinbergRankThree.Surface.Defs

namespace SteinbergRankThree
open GaussianFoundations Maass

def HasConnectedFamily {Ω : Lin} [Tensor Ω] {G : HaarGroup} {P : Type} [MulAction G P] (s : Set (Frame Ω G P)) : Prop :=
  ∃ T : ℝ → Frame Ω G P, (∀ w > 0, T w ∈ s ∧ (T w).width = w) ∧ ∀ {ψ : Profile G}, ψ ≠ 0 → ∃ c : ℝ, ∀ w > 0, ∀ x, (T w).K x ((c * w) • ψ) = ⊥

end SteinbergRankThree
