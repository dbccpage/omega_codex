import Gln.GaussianModel.SteinbergForms.AbsoluteConstants.ValuedFields.Compositum

namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField
open Maass.Adic (Scalars)

variable {F k : Lin} [Tensor F] [Complete F] [Tensor k] [Complete k] [IsRich k]

theorem AbsoluteOver.exists_valued (v : Prevaluation F) {e : PartialFieldEmb v.const k} (h : AbsoluteOver e) :
    ∃ (K : Lin) (_ : Tensor K) (_ : ValuedField K) (x : Point F K) (j : SitedFieldEmbedding k K), IsTrivialValuationOn j ∧
      (∀ ⦃θ : ℝ⦄, 0 < θ → ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (f : GaussianFoundations.Mat ι κ) (X : F.Sub ι), test θ f (x X) = v.test θ f X) ∧
      (∀ ⦃ι : Type⦄ [Finite ι] ⦃X : F.Sub ι⦄, v.const X → x X = j (e X)) ∧ ∀ s, scalarGraph s = x (Scalars.val (v.power s)).graph :=
  let ⟨K, a, b, x, j, _, r⟩ := Absolute.Valued.exists_valued v h; ⟨K, a, b, x, j, r⟩

end SteinbergForms
