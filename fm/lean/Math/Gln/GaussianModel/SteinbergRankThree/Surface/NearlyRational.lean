import Gln.GaussianModel.SteinbergRankThree.Surface.FunctionField
import Gln.GaussianModel.SteinbergRankThree.Surface.Copies
import Gln.GaussianModel.SteinbergRankThree.Surface.Extension.Ultralimit
noncomputable section
namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P}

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
  flow {t : ℝ} : 0 < t → ∃ φ, (scaling φ).scale = t ∧ ∀ g, (scaling φ).aut g = g

namespace RationalField
variable {v : S.Var} {Φ : Type} [Group Φ] [TopologicalSpace Φ] (R : v.RationalField Φ)

def NearFrames : Prop := ∃ (w : ℝ) (T : Φ → Frame Ω G P), (∀ φ, T φ ∈ v.frames ∧ (T φ).width = (R.scaling φ).scale * w) ∧
  IsConnected (Set.range T) ∧ ∃ small ∈ thin G,
  ∀ (t : Finset Φ) (n : ℕ) (ψ : Fin n → Profile G), (∀ i, ψ i ∈ small) → ∀ ε > 0, ∃ (N : Ω.Sub Unit) (A : Fin n → Ω.Sub Unit),
    R.const N ∧ (∀ i, R.field (A i) ∧ A i ≤ N) ∧ ∀ φ ∈ t,
      NearIso v.const ε (T φ).space (fun i => (T φ).K v.pt ((R.scaling φ).app (ψ i))) (R.act φ N) fun i => R.act φ (A i)

def Moves (φ : Φ) (x x' : P) : Prop := ∀ (ι : Type) [Finite ι] (A : Ω.Sub ι) (Y Y'), R.field A → v.Values A Y → v.Values (R.act φ A) Y' →
  ∀ s ∈ S.generic, ∀ ε > 0, ∃ (g : G) (C : Ω.Sub ι), R.const C ∧ g • x ∈ s ∧ (R.scaling φ).aut g • x' ∈ s ∧
    dist (Y (g • x)) C ≤ ε ∧ dist (Y' ((R.scaling φ).aut g • x')) (R.act φ C) ≤ ε

end RationalField
end SteinbergRankThree.Surface.Var
