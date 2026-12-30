import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.Tree

namespace SteinbergRankThree.Picard.Modules

open GaussianFoundations Maass Filter Topology

def HasRules {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] (𝒯 : Set (Frame Ω G P)) : Prop :=
  ∀ᶠ N in (𝓝 (1 : G)).smallSets, ∀ᶠ b in atTop, (Frames.mk 𝒯 b N).Trees ∧ (Frames.mk 𝒯 b N).Remainders

end SteinbergRankThree.Picard.Modules
