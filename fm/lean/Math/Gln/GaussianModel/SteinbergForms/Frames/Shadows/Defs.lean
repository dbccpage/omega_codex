import Gln.GaussianModel.SteinbergForms.Variety.Jets
import Gln.GaussianModel.SteinbergRankThree.Frames.JetShadows.Plateau
import Gln.GaussianModel.MaassForms.RichFields.Stack
import Gln.GaussianModel.MaassForms.RichFields.SupermodularMaximisers

noncomputable section

namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} {ι : Type} [Finite ι]

def DimGroup.plateau (G : DimGroup) (t : Width) : Filter (Cell G) := (SteinbergRankThree.plateau G 1).map (t • Cell.cube ·)

namespace Variety.Var
variable (v : S.Var) (E : Cell G)

@[irreducible] def acts (Y A : Ω.Sub ι) : ℝ :=
  ⨆ T : {T // T ∈ v.frames ∧ S.Fits T E ∧ On T.sitesᶜ Y ∧ On T.sitesᶜ A}, exc (Y ⊓ T.1.space.pow ι) (v.jets T.1 E A) / (T.1.unit * E.area)

@[irreducible] def shade (τ : ℝ) (A : Ω.Sub ι) : Ω.Sub ι := greatestMax (fun Y => v.field Y) fun Y => τ * rk Y - v.acts E Y A

def IsJets (A B : Ω.Sub ι) : Prop := ∃ u : Label Ω ℝ, u.IsUniform ∧ u.In v.const.toClass ∧ u.HasIntegral (v.shade E · A) B

end Variety.Var
end SteinbergForms
