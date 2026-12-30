import Gln.GaussianModel.SteinbergRankThree.Surface.NearlyRational
import Gln.GaussianModel.SteinbergRankThree.Surface.Extension.Ultralimit
noncomputable section
namespace SteinbergRankThree.Surface
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P}

def NearlyIn {ι : Type} [Finite ι] (k : SubField Ω) (l : Filter P) (f : P → Ω.Sub ι) : Prop := ∀ ε > 0, ∀ᶠ x in l, ∃ C, k C ∧ dist (f x) C ≤ ε

namespace Var

structure Copy (v : S.Var) (T U : Frame Ω G P) : Prop where
  copy : T.IsCopy U
  space : U.space = ⊤
  values (ψ) : v.Values (U.K v.pt ψ) (U.K · ψ)

namespace RationalField
variable {v : S.Var} {Φ : Type} [Group Φ] [TopologicalSpace Φ] (R : v.RationalField Φ)

structure Regular : Prop where
  act_mem {ι : Type} [Finite ι] (g) {X : Ω.Sub ι} : R.field X → R.field (v.act g X)
  act_act {ι : Type} [Finite ι] (φ g) {X : Ω.Sub ι} : R.field X → R.act φ (v.act g X) = v.act ((R.scaling φ).aut g) (R.act φ X)
  points : ∃ l ≤ S.generic, l.NeBot ∧ ∀ {ι : Type} [Finite ι] {A : Ω.Sub ι} {Y}, R.field A → v.Values A Y → NearlyIn R.const l Y

structure IsOrbit (U : Φ → Frame Ω G P) : Prop where
  mem (φ) : U φ ∈ S.full.frames
  space (φ) : (U φ).space = ⊤
  width (φ) : (U φ).width = (R.scaling φ).scale * (U 1).width
  sites (φ) : (U φ).sites = (U 1).sites
  values (φ ψ) : v.Values ((U φ).K v.pt ψ) ((U φ).K · ψ)
  connected : IsConnected (Set.range U)
  thin : ∀ᶠ α in thin G, R.field ((U 1).K v.pt α) ∧ ∀ φ, R.act φ ((U 1).K v.pt α) = (U φ).K v.pt ((R.scaling φ).app α)

structure IsGround (F : S.full.Ground) : Prop where
  const_eq : F.const = R.const
  generic : F.Generic v.pt
  field_K {T} : T ∈ F.frames → ∀ ψ, R.field (T.K v.pt ψ)
  values {T} : T ∈ F.frames → ∀ ψ, v.Values (T.K v.pt ψ) (T.K · ψ)

structure Symmetric (F : S.full.Ground) extends R.IsGround F where
  connected : IsConnected F.frames
  sym (φ : Φ) : F.Hom F (R.scaling φ)
  sym_emb {ι : Type} [Finite ι] (φ) {X : Ω.Sub ι} : F.const X → (sym φ).emb X = R.act φ X
  act_K {T} (φ) : T ∈ F.frames → ∀ ψ, R.act φ (T.K v.pt ψ) = ((sym φ).frame T).K v.pt ((R.scaling φ).app ψ)

end RationalField
end Var
end SteinbergRankThree.Surface
