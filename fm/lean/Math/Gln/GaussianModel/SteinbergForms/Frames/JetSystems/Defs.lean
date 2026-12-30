import Gln.GaussianModel.SteinbergForms.Frames.FrameInclusion
import Gln.GaussianModel.SteinbergForms.Frames.Shadows.Basic

noncomputable section

namespace SteinbergForms.Variety.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Cell

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} (v : S.Var)

def IsJetSys (E : Cell G) (X Y : Sys Ω) : Prop := ∃ N A B, sys N A = X ∧ v.IsJets E (N ⊓ A) B ∧ sys N B = Y

@[irreducible] def bundle (T : Frame Ω G P) (E : Cell G) (Z : Sys Ω) : Sys Ω :=
  let g := Classical.epsilon fun g => On T.sitesᶜ (perm g Z.source) ∧ On T.sitesᶜ (perm g Z.kernel)
  sys (perm g Z.source ⊓ T.space) (v.jets T E (perm g Z.kernel))

def jetHull (E : Cell G) (Λ : ℝ) (X : Sys Ω) : ℝ := (⨅ Y, exc X.source Y + Λ * v.acts E Y X.kernel) / X.rank

def jetEnt (E : Cell G) (X : Sys Ω) : ℝ := ∫ τ in 0..1, v.jetHull E τ⁻¹ X

def jetVar (E : Cell G) (X : Sys Ω) : ℝ := v.acts E (X.source ⊓ X.kernel) X.kernel / X.rank

end SteinbergForms.Variety.Var
