import Gln.GaussianModel.SteinbergRankThree.Frames.Inclusions.Basic
import Gln.GaussianModel.SteinbergRankThree.Frames.JetShadows.Basic

noncomputable section

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} (v : S.Var)

def IsJetSys (E : Profile G) (X Y : Sys Ω) : Prop := ∃ N A B, sys N A = X ∧ v.IsJets E (N ⊓ A) B ∧ sys N B = Y

@[irreducible] def bundle (T : Frame Ω G P) (E : Profile G) (Z : Sys Ω) : Sys Ω :=
  let g := Classical.epsilon fun g => On T.sitesᶜ (perm g Z.source) ∧ On T.sitesᶜ (perm g Z.kernel)
  sys (perm g Z.source ⊓ T.space) (v.jets T E (perm g Z.kernel))

def jetHull (E : Profile G) (Λ : ℝ) (X : Sys Ω) : ℝ := (⨅ Y, exc X.source Y + Λ * v.acts E Y X.kernel) / X.rank

def jetEnt (E : Profile G) (X : Sys Ω) : ℝ := ∫ τ in 0..1, v.jetHull E τ⁻¹ X

def jetVar (E : Profile G) (X : Sys Ω) : ℝ := v.acts E (X.source ⊓ X.kernel) X.kernel / X.rank

end SteinbergRankThree.Surface.Var
