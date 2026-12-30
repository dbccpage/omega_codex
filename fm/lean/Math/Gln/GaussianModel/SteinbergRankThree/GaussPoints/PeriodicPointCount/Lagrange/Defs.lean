import Gln.GaussianModel.SteinbergRankThree.Surface.GroundField

noncomputable section
namespace SteinbergRankThree.Gauss.Count
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P}

structure Lagrange (v : S.Var) (T : Frame Ω G P) (α Ψ : Profile G) (W : Set G) (ε : ℝ) where
  T' : Frame Ω G P
  mem : T' ∈ v.frames
  sites : Disjoint T.sites T'.sites
  β : Profile G
  fits : S.Fits T' β
  ne_zero : β ≠ 0
  n : ℕ
  g : Fin n → G
  Z : Fin n → Ω.Sub Unit
  const (j) : v.const (Z j)
  le (j) : Z j ≤ T.space ⊓ T'.space
  V : Set G
  nhds : V ∈ 𝓝 1
  η : ℝ
  pos : 0 < η
  thin (γ) : Ψ γ + η ≤ ε
  cover {γ} : γ ∈ tsupport Ψ → ∃ j E, γ * (g j)⁻¹ ∈ W ∧ S.Fits T' E ∧
    (1 - ε) * (T.unit * α.area * (T'.unit * β.area)) ≤ exc (Z j) (T.K (γ • v.pt) α ⊓ T'.space ⊔ T.space ⊓ T'.K v.pt β) ∧
    (∀ i ≠ j, Z i ≤ T.K (γ • v.pt) α ⊓ T'.space ⊔ T.space ⊓ T'.K v.pt E) ∧
    ∀ χ : Profile G, tsupport χ ⊆ V → (∀ u, χ u ≤ 1) → Margin β ((Ψ γ + η) • χ) E

end SteinbergRankThree.Gauss.Count
