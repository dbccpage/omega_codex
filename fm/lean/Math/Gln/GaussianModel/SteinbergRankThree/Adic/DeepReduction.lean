import Gln.GaussianModel.SteinbergRankThree.Adic.Defs
import Gln.GaussianModel.MaassForms.AdicConstants.Completion.PadicMatrices
import Gln.GaussianModel.MaassForms.AdicConstants.LargeMatrices.AllNumberFields

noncomputable section

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Maass Half Filter
open GaussianFoundations.Motives (Qbar)

variable [Datum] {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) (𝒱 : Ultrafilter ℕ) (K : Lin) [Tensor K] [AdicAction (τ.outer 𝒱) K]

structure Deep where
  free : (𝒱 : Filter ℕ) ≤ atTop
  hat : Point (FieldUltrapower 𝒱 L) K
  hat_sup {α : Type} [Finite α] {X Y : L.Sub α} : Neutral X → Neutral Y → hat (udiag 𝒱 L (X ⊔ Y)) = hat (udiag 𝒱 L X) ⊔ hat (udiag 𝒱 L Y)
  num : Qbar →+* Cl
  hat_act {F : Type} [Field F] [NumberField F] (j : F →+* Qbar) {ι : τ.outer 𝒱 → Type} (R : Chart ι) (a : ∀ i, Matrix (ι i) (ι i) F) :
    (∀ m, Adic.Admissible fun i => a (m, i)) → (Adic.Bounded fun i => (a i).map (num.comp j)) →
      hat (ulim 𝒱 fun m => ((W.wide j).act ((R.slice m).kernel fun i => a (m, i))).graph) = (ordMap K R fun i => (a i).map (num.comp j)).graph

structure Faithful extends Deep W 𝒱 K where
  emb : SitedFieldEmbedding L K
  hat_const {α : Type} [Finite α] (X : L.Sub α) : hat (udiag 𝒱 L X) = emb X

end SteinbergRankThree
