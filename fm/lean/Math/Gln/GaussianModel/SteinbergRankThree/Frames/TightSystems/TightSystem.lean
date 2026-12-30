import Gln.GaussianModel.SteinbergRankThree.Frames.TightSystems.Defs
import Gln.GaussianModel.SteinbergRankThree.Frames.Defs

noncomputable section

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var}
  {T T' : Frame Ω G P} {E E' α β ψ : Profile G} {N A B : Ω.Sub Unit} {X Y Z X' Y' Z' : Sys Ω} {ε δ w : ℝ}
  {Φ : Type} [Group Φ] [TopologicalSpace Φ] [v.Pointed]

variable (v) in
def IsFree (ε d : ℝ) (β : Profile G) (Y : Sys Ω) : Prop :=
  ∃ T ∈ v.frames, ∃ Z, S.Fits T β ∧ v.DegLe Z (d - T.width) ∧ Into v.const ε Y (v.bundle T β Z)

structure Symmetries.IsTight (R : v.Symmetries Φ) (t : Finset Φ) (ε w d : ℝ) (β : Profile G) (Y : Sys Ω) : Prop extends R.Has t ε w β Y where
  free {φ} : φ ∈ t → v.IsFree ε ((R.scaling φ).scale * d) ((R.scaling φ).app β) (R.conj φ Y)

end SteinbergRankThree.Surface.Var
