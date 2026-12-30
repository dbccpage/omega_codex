import Gln.GaussianModel.SteinbergRankThree.Frames.PolynomialGrowth.Defs
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.SubadditiveMeasures

namespace SteinbergRankThree.Surface.Var.Symmetries
open GaussianFoundations GaussianFoundations.Galois Maass Real

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {ι : Type} [Finite ι]
  {Φ : Type} [Group Φ] [TopologicalSpace Φ] {v : S.Var} (R : v.Symmetries Φ)

structure Steady (B : Ω.Sub ι) : Prop where
  mem : R.field B
  degree (φ) {𝒦 : Set G} : IsCompact 𝒦 → ∃ C, ∀ g ∈ 𝒦, ∀ s, (v.degreeGauge 0).IsBoundedOnFrames (R.act (φ * R.Fr s) (v.act g B)) (C * exp s)
  holder : v.HolderAlong B

def HasDenseSteady : Prop := ∀ {A : Ω.Sub Unit}, R.field A → ∀ ε > 0, ∃ B, R.Steady B ∧ dist A B ≤ ε

end SteinbergRankThree.Surface.Var.Symmetries
