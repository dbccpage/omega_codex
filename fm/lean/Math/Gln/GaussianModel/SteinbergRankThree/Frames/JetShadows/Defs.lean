import Gln.GaussianModel.SteinbergRankThree.Surface.Jets
import Gln.GaussianModel.MaassForms.RichFields.Stack
import Gln.GaussianModel.MaassForms.RichFields.SupermodularMaximisers

noncomputable section

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {ι : Type} [Finite ι]

variable (G) in
def plateau (t : ℝ) : Filter (Profile G) :=
  comap (fun ψ => tsupport ψ) (𝓝 (1 : G)).smallSets ⊓ 𝓟 {ψ | ψ ≠ 0 ∧ ∀ g, ψ g ≤ t} ⊓
    comap (fun ψ : Profile G => volume.real {g | ψ g = t} / volume.real (tsupport ψ)) (𝓝 1)

namespace Surface.Var
variable (v : S.Var) (E : Profile G)

@[irreducible] def acts (Y A : Ω.Sub ι) : ℝ :=
  ⨆ T : {T // T ∈ v.frames ∧ S.Fits T E ∧ On T.sitesᶜ Y ∧ On T.sitesᶜ A}, exc (Y ⊓ T.1.space.pow ι) (v.jets T.1 E A) / (T.1.unit * E.area)

@[irreducible] def shade (τ : ℝ) (A : Ω.Sub ι) : Ω.Sub ι := greatestMax (fun Y => v.field Y) fun Y => τ * rk Y - v.acts E Y A

def IsJets (A B : Ω.Sub ι) : Prop := ∃ u : Label Ω ℝ, u.IsUniform ∧ u.In v.const.toClass ∧ u.HasIntegral (v.shade E · A) B

end Surface.Var
end SteinbergRankThree
