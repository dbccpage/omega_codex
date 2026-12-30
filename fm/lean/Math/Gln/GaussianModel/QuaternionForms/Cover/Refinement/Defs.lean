import Gln.GaussianModel.QuaternionForms.Disc.PowerSeries.Defs

namespace QuaternionForms
open GaussianFoundations.Laurent MeasureTheory
open scoped PowerSeries

variable {F D D' : Type} [VField F] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D]
  [Group D'] [TopologicalSpace D'] [MeasurableSpace D'] [Scaled D']

structure SeriesSpace.Coarse (T : SeriesSpace F) (S : Scaling F D') (π : ScaledHom D' D) (K : Profile D → RIdeal (𝒪 F)⟦X⟧) : Prop where
  surjective : Function.Surjective π
  isKernel (P) : T.IsKernel (K P)
  measure (P) : T.measure (K P) = (P.comap π).measure.map fun σ => ((S.move σ (.id F)).pair (.id F)).pt
  anti : Antitone K
  shift (τ : D') (P) : RIdeal.push (S.int τ).series (K P) = K (P.shift (π τ))
  adj (P) {i j : Fin 2} : i ≠ j → T.ideal (K P) i (.var j : Arg 2 (𝒪.ofConst F)) = T.ideal (K P.adj) j (.var i : Arg 2 (𝒪.ofConst F))
  binomial {B C P : Profile D} (A) {i j : Fin 2} : i ≠ j → B.Fits C P → T.ideal (K P) i (.pt (.id F)) ⊓ T.ideal (K A) j (.pt (.id F)) ≤
    T.ideal (K B) i (.var j : Arg 2 (𝒪.ofConst F)) ⊔ T.ideal (K (A + C)) j (.pt (.id F))

end QuaternionForms
