import Gln.GaussianModel.SteinbergRankThree.Surface.Polarisation.Defs
import Gln.GaussianModel.SteinbergRankThree.Surface.Jets

noncomputable section

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {Ω : Lin} [Tensor Ω]

def Into (k : SubField Ω) (ε : ℝ) (X Y : Sys Ω) : Prop :=
  ∃ (Q Q' N A N' A' : _) (f : Ω.Map Unit Unit), k Q ∧ k Q' ∧ Q ≠ ⊥ ∧ Q' ≠ ⊥ ∧ sys N A = X * sys Q ⊥ ∧ sys N' A' = Y * sys Q' ⊥ ∧
    k f.graph ∧ f.image N ≤ N' ∧ exc N A = exc N' A' ∧ dist (N ⊓ A) (N ⊓ f.preimage A') ≤ ε * exc N A

variable [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P}

structure Surface.Var.Has (v : S.Var) (ε w : ℝ) (α : Profile G) (X : Sys Ω) : Prop where
  «over» : X.Over v.const v.field
  ne_zero : α ≠ 0
  into : ∀ δ > ε, ∃ T ∈ v.frames, T.width = w ∧ S.Fits T α ∧ Into v.const δ (v.pad T α) X

end SteinbergRankThree
