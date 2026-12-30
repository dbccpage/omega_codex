import Gln.GaussianModel.MaassForms.RichFields.UltraproductSubfields

namespace SteinbergRankThree.Descent
open GaussianFoundations GaussianFoundations.Galois Maass

structure OrderedCopies {K F : Lin} [Tensor K] [Tensor F] (e : SitedFieldEmbedding K F) (n : ℕ) where
  A : Lin
  [tensor : Tensor A]
  [complete : Complete A]
  field : ℕ → SubField A
  mono : Monotone field
  rich : ∀ j ≤ n, (field j).Rich
  high : ℕ → SitedFieldEmbedding F A
  low_mem : ∀ j < n, ∀ {ι : Type} [Finite ι] (X : K.Sub ι), field 0 (high j (e X))
  high_mem : ∀ j < n, ∀ {ι : Type} [Finite ι] (X : F.Sub ι), field (j + 1) (high j X)
  view : ∀ j < n, ∃ (I : Type) (𝒰 : Ultrafilter I) (σ : PartialFieldEmb (field (j + 1)) (FieldUltrapower 𝒰 F)),
    (∀ {ι : Type} [Finite ι] (X : F.Sub ι), σ (high j X) = udiag 𝒰 F X) ∧
      ∀ {ι : Type} [Finite ι] {X : A.Sub ι}, field j X → ∃ Y, e.upow 𝒰 Y = σ X

attribute [instance] OrderedCopies.tensor OrderedCopies.complete

end SteinbergRankThree.Descent
