import Gln.GaussianModel.SteinbergRankThree.Surface.GroundField

noncomputable section
namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P}

def _root_.Maass.Divisor.Lipschitz (ψ : Profile G) : Prop := ∃ (ι : Type) (_ : Fintype ι) (f : G → ι → ℝ), ∃ V ∈ 𝓝 (1 : G), ContinuousOn f V ∧
  ∀ x ∈ V, ∀ y ∈ V, ∀ u, ψ (u * x) ≤ ψ (u * y) + dist (f x) (f y)

class HasBumps (G : HaarGroup) : Prop where
  out : ∀ V ∈ 𝓝 (1 : G), ∃ ψ : Profile G, ψ.Lipschitz ∧ ψ 1 = 1 ∧ ψ.peak = 1 ∧ tsupport ψ ⊆ V

namespace Surface.Var
variable (v : S.Var)

def Completes (T : Frame Ω G P) (ψ : Profile G) (Y : Ω.Sub Unit) : Prop := ∃ Q, v.const Q ∧ IsCompl T.space Q ∧ T.K v.pt ψ ⊔ Q = Y

def Member (Y : Ω.Sub Unit) : Prop := ∃ T ∈ v.frames, ∃ ψ, S.Fits T ψ ∧ ψ ≠ 0 ∧ ψ.Lipschitz ∧ v.Completes T ψ Y

def Ample (s : Set (Ω.Sub Unit)) : Prop := ∀ V ∈ 𝓝 (1 : G), ∃ ψ : Profile G, ψ 1 = 1 ∧ ψ.peak = 1 ∧ tsupport ψ ⊆ V ∧
  ∀ t w : ℚ, 0 < t → S.bound * t ≤ w → ∃ T ∈ v.frames, T.width = w ∧ ∃ Y ∈ s, v.Completes T ((t : ℝ) • ψ) Y

end Surface.Var
end SteinbergRankThree
