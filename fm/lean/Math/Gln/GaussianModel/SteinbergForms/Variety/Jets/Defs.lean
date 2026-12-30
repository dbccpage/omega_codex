import Gln.GaussianModel.SteinbergForms.Variety.FunctionField
import Gln.GaussianModel.SteinbergForms.Variety.Frames
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations
noncomputable section
namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Cell

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P : Type} [MulAction G P] {ι : Type} [Finite ι] {S : Variety Ω G P}

def Frame.mark (T : Frame Ω G P) (x : P) (E : Cell G) (A : Ω.Sub ι) : Ω.Sub ι := (T.K x E).pow ι ⊔ A ⊓ T.space.pow ι

namespace Variety.Var
variable (v : S.Var) (T : Frame Ω G P)

def dom : Class Ω := v.field.toClass ⊓ On T.sitesᶜ

structure IsSection (Y A : Ω.Sub ι) : Prop where
  const : v.const Y
  le : Y ≤ T.space.pow ι
  thin {ε : ℝ} : 0 < ε → ∀ᶠ α in G.thin, exc Y (T.mark v.pt α A) ≤ ε * α.area

@[irreducible] def Γ (A : Ω.Sub ι) : Ω.Sub ι := sSup {Y | v.IsSection T Y A}

def deficit (A : Ω.Sub ι) : ℝ := rk A - rk (v.Γ T A) / rk T.space

variable [IsRich Ω]

structure Spans (Z B : Ω.Sub ι) : Prop extends v.IsSection T Z B where
  dom : v.dom T B
  layers {ε : ℝ} : 0 < ε → ∃ B', v.dom T B' ∧ exc B B' ≤ ε ∧ ∀ᶠ α : Cell G in G.thin, ∀ (u : G) (A C), S.Fits T C →
    C - A ≤ α.about u → v.act u B' ⊓ (T.K v.pt A).pow ι ≤ Z ⊔ (T.K v.pt C).pow ι

def reads (E : Cell G) : Set (Ω.Sub ι × Ω.Sub ι) := {p | ∃ (κ : Type) (_ : Finite κ) (f : Mat ι κ) (Z B : Ω.Sub κ), v.Spans T Z B ∧
  p = (B.comap f, (Z ⊔ (T.K v.pt E).pow κ).comap f ⊓ T.space.pow ι)}

@[irreducible] def jets (E : Cell G) (A : Ω.Sub ι) : Ω.Sub ι := T.mark v.pt E (sSup {Y | (A, Y) ∈ closure (v.reads T E)})

end Variety.Var
end SteinbergForms
