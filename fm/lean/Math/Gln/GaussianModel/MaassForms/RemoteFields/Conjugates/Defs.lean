import Gln.GaussianModel.MaassForms.RichFields.UltraproductSubfields
import Gln.GaussianModel.Foundations.Statement.Nullstellensatz.Constants
import Gln.GaussianModel.Foundations.Galois.Defs

noncomputable section
namespace Maass.Remote
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Filter Topology MeasureTheory
variable {K F E : Lin} [Tensor K] [Tensor F] [Tensor E]

structure Over (K : Lin) [Tensor K] where
  Ω : Lin
  [tensor : Tensor Ω]
  [complete : Complete Ω]
  [rich : IsRich Ω]
  j : SitedFieldEmbedding K Ω

attribute [instance] Over.tensor Over.complete Over.rich

structure IsInvariant (f : SitedFieldEmbedding K F) (d : ∀ {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω], SitedFieldEmbedding F Ω → SitedFieldEmbedding F Ω → ℝ) : Prop where
  euclidean : ∃ n : ℕ, ∀ M : Over K, ∃ p : SitedFieldEmbedding F M.Ω → EuclideanSpace ℝ (Fin n),
    ∀ τ, τ.comp f = M.j → ‖p τ‖ ≤ 1 ∧ ∀ τ', τ'.comp f = M.j → d τ τ' = dist (p τ) (p τ')
  comp {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] [Tensor Ω'] [Complete Ω'] [IsRich Ω'] (σ : SitedFieldEmbedding Ω Ω') {τ τ' : SitedFieldEmbedding F Ω} :
    τ.comp f = τ'.comp f → d (σ.comp τ) (σ.comp τ') = d τ τ'
  tendsto {I : Type} (𝒰 : Ultrafilter I) {Ω : I → Lin} [∀ i, Tensor (Ω i)] [∀ i, Complete (Ω i)] [∀ i, IsRich (Ω i)] {τ τ' : ∀ i, SitedFieldEmbedding F (Ω i)} :
    (∀ i, (τ i).comp f = (τ' i).comp f) → Tendsto (fun i => d (τ i) (τ' i)) 𝒰 (𝓝 (d (.ulim 𝒰 τ) (.ulim 𝒰 τ')))

class OneClass : Prop where
  out {K F : Lin} [Tensor K] [Complete K] [IsRich K] [Tensor F] [Complete F] {f : SitedFieldEmbedding K F} {d} : IsClosure (⊤ : SubField K) ⊤ → FlatExt f →
    HasNoNewConstants f → IsInvariant f d → ∀ {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {τ τ' : SitedFieldEmbedding F Ω}, τ.comp f = τ'.comp f → d τ τ' = 0

class Mixtures : Prop where
  out {K F E : Lin} [Tensor K] [Complete K] [IsRich K] [Tensor F] [Complete F] [Tensor E] [Complete E] [IsRich E] {f : SitedFieldEmbedding K F} (e : SitedFieldEmbedding K E)
    {I : Type} {𝒰 : Ultrafilter I} {R : Set Site} (φ : Imitation f (udiag 𝒰 K) R) : HasNoNewConstants f →
    ∃ (T : Type) (_ : MeasurableSpace T) (μ : Measure T) (_ : IsProbabilityMeasure μ) (M : T → Over E) (τ : ∀ t, SitedFieldEmbedding F (M t).Ω),
      (∀ t, (τ t).comp f = (M t).j.comp e) ∧ ∀ {ι : Type} [Finite ι] {Y : F.Sub ι} {Z : E.Sub ι}, On Rᶜ Y → On Rᶜ Z →
        Integrable (fun t => rk (τ t Y ⊓ (M t).j Z)) μ ∧ rk (e.upow 𝒰 (φ Y) ⊓ udiag 𝒰 E Z) ≤ ∫ t, rk (τ t Y ⊓ (M t).j Z) ∂μ

end Maass.Remote
