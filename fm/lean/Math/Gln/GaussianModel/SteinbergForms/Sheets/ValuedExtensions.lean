import Gln.GaussianModel.RankTwo.SecondReduction.Eigenvalues.Defs

namespace SteinbergForms.Sheets
open GaussianFoundations GaussianFoundations.Galois RankTwoForms ValuedField

structure WeakValuedExtension (K : Lin) [Tensor K] [ValuedField K] where
  Ω : Lin
  [tensor : Tensor Ω]
  [valued : ValuedField Ω]
  emb : SitedFieldEmbedding K Ω
  test_eq {ι κ : Type} [Finite ι] [Finite κ] {θ : ℝ} (f : Mat ι κ) (X : K.Sub ι) : 0 < θ → test θ f (emb X) = test θ f X

attribute [instance] WeakValuedExtension.tensor WeakValuedExtension.valued

end SteinbergForms.Sheets
