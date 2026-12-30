import Gln.GaussianModel.SteinbergForms.Variety.FunctionField
import Gln.GaussianModel.SteinbergForms.Variety.Copies
import Gln.GaussianModel.SteinbergForms.Variety.Extension.Ultraproduct
noncomputable section
namespace SteinbergForms.Variety.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P}

structure RationalField (v : S.Var) (Φ : Type) [Group Φ] [TopologicalSpace Φ] where
  const : SubField Ω
  field : SubField Ω
  le : const ≤ field
  const_le : const ≤ v.const
  field_le : field ≤ v.field
  rich : const.Rich
  swaps : const.Swaps field
  act : PAction Φ field
  act_const {ι : Type} [Finite ι] (φ) {X : Ω.Sub ι} : const X → const (act φ X)
  scaling : Φ → Scaling G
  scale_mul (φ φ') : (scaling (φ * φ')).scale = (scaling φ).scale * (scaling φ').scale
  aut_mul (φ φ' g) : (scaling (φ * φ')).aut g = (scaling φ').aut ((scaling φ).aut g)
  flow {t : Width} : t.Pos → ∃ φ, (scaling φ).scale = t ∧ ∀ g, (scaling φ).aut g = g

namespace RationalField
variable {v : S.Var} {Φ : Type} [Group Φ] [TopologicalSpace Φ] (R : v.RationalField Φ)

def NearFrames : Prop := ∃ (w : Width) (T : Φ → Frame Ω G P), (∀ φ, T φ ∈ v.frames ∧ (T φ).width = (R.scaling φ).scale * w) ∧
  ∃ small ∈ G.thin,
  ∀ (t : Finset Φ) (n : ℕ) (ψ : Fin n → Cell G), (∀ i, ψ i ∈ small) → ∀ ε > 0, ∃ (N : Ω.Sub Unit) (A : Fin n → Ω.Sub Unit),
    R.const N ∧ (∀ i, R.field (A i) ∧ A i ≤ N) ∧ ∀ φ ∈ t,
      NearIso v.const ε (T φ).space (fun i => (T φ).K v.pt ((R.scaling φ).app (ψ i))) (R.act φ N) fun i => R.act φ (A i)

end RationalField
end SteinbergForms.Variety.Var
