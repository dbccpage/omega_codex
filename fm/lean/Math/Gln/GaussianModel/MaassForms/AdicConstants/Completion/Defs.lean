import Gln.GaussianModel.MaassForms.AdicConstants.LargeMatrices.Defs
import Gln.GaussianModel.MaassForms.AdicConstants.QuadraticField
import Gln.GaussianModel.MaassForms.RichFields.Basic
import Gln.GaussianModel.Foundations.Slopes.Height
import Gln.GaussianModel.Foundations.Nullstellensatz.Ultraproducts

noncomputable section
namespace Maass.Adic
open Filter Topology GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz

variable {τ : Scale} {𝒱 : Ultrafilter ℕ} {L Ω : Lin} [World L] [Tensor Ω]

structure Completion (𝓦 : Wide τ ℚ L) (Λ : SitedUltraproduct 𝒱 (fun _ => L) Ω) (E : Type) [NormedField E] where
  k : Lin
  [tensor : Tensor k]
  [complete : Complete k]
  [rich : IsRich k]
  hat : Point Ω k
  emb : SitedFieldEmbedding L k
  hat_const {α : Type} [Finite α] (X : L.Sub α) : hat (Λ.lim fun _ => X) = emb X
  adic : Adic (τ.outer 𝒱) E k
  hat_act {F : Type} [Field F] [NumberField F] [Normal ℚ F] (𝓜 : Matrices τ F Admissible L) :
    𝓜.Extends 𝓦.toMatrices (algebraMap ℚ F) → Nonempty (F →+* E) → ∃ f : F →+* E,
      ∀ {ι : τ.outer 𝒱 → Type} (R : Chart ι) (a : ∀ i, Matrix (ι i) (ι i) F), (∀ m, Admissible fun i => a (m, i)) → (Bounded fun i => (a i).map f) →
        hat (Λ.lim fun m => (𝓜.act ((R.slice m).kernel fun i => a (m, i))).graph) = (adic.op R fun i => (a i).map f).graph

def HasRoots (𝓦 : Wide τ ℚ L) : Prop := ∀ q : ℚ, ∃ (F : Type) (_ : Field F) (_ : NumberField F) (𝓜 : Matrices τ F Admissible L),
  𝓜.Extends 𝓦.toMatrices (algebraMap ℚ F) ∧ IsSquare (q : F)

class Completions : Prop where
  out {τ : Scale} {𝒱 : Ultrafilter ℕ} {L Ω : Lin} [World L] [Tensor Ω] [Complete Ω] (𝓦 : Wide τ ℚ L) (Λ : SitedUltraproduct 𝒱 (fun _ => L) Ω) [Λ.Termwise]
    (ℓ : ℕ) [Fact ℓ.Prime] : (𝒱 : Filter ℕ) ≤ atTop → (Neutral : Class L).HasSwaps → HasRoots 𝓦 → Nonempty (Completion 𝓦 Λ (quadratic ℓ))

end Maass.Adic
