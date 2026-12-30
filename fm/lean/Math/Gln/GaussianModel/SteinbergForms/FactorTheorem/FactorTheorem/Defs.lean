import Gln.GaussianModel.SteinbergForms.FactorTheorem.Defs
import Gln.GaussianModel.SteinbergForms.Variety.FunctionField

namespace SteinbergForms.Variety.Var

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P ι : Type} [MulAction G P] [Finite ι] {S : Variety Ω G P} (v : S.Var)

def NearShape {n : ℕ} (w : Fin n → Width) (ψ : Fin n → Cell G) (t : Width) (ε : ℝ) (B : Ω.Sub ι) : Prop :=
  ∃ (T : Fin n → Frame Ω G P) (R : Ω.Sub (Fin n × Unit ⊕ ι)), (∀ i, T i ∈ v.frames ∧ S.Fits (T i) (t • ψ i) ∧ (T i).width = t * w i) ∧
    v.const R ∧ dist B (R.relImage (Frame.block T (t • ψ ·) v.pt)) ≤ ε

def Varies (𝔽 : SubField Ω) (H : Set G) : Prop := ∃ (ι : Type) (_ : Finite ι), ∃ c > 0, ∀ ε > 0, ∃ (n : ℕ) (w : Fin n → Width) (ψ : _),
  ∃ᶠ t : Width in 𝓝 0, t.Pos ∧ ∃ B : Ω.Sub ι, v.field B ∧ (∀ u ∈ H, 𝔽 (v.act u B)) ∧ v.NearShape w ψ t ε B ∧ ∃ g, c ≤ dist B (v.act g B)

end SteinbergForms.Variety.Var
