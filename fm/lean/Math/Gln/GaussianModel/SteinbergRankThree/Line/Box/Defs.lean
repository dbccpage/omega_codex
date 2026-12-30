import Gln.GaussianModel.MaassForms.TwoLegs.Boxes.Defs
import Gln.GaussianModel.SteinbergRankThree.Shimura.WeilGroup.ArtinMap

noncomputable section
namespace SteinbergRankThree.Line
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Maass.Legs Filter
open scoped Classical

class Boxes : Prop where
  isBox {τ : Scale} {F : Type} [Field F] [NumberField F] {L : Lin} [World L] (𝓦 : Wide τ F L) (u : Dial L)
    (P : Legs.Pattern L (NumberField.mixedEmbedding.mixedSpace F)) {z} :
    (∀ y, On u.sitesᶜ (P y)) → P.mark z = ⊤ → IsBox (fun 𝔭 => 𝓦.div (some 𝔭)) (P.box 𝓦.toMatrices u z)
  near {τ : Scale} {F : Type} [Field F] [NumberField F] {L : Lin} [World L] (𝓦 : Wide τ F L) (u : Dial L)
    (P : Legs.Pattern L (NumberField.mixedEmbedding.mixedSpace F)) :
    (∀ y, On u.sitesᶜ (P y)) → ∀ ε > 0, ∃ δ > 0, ∀ᶠ c in fine F, ∀ z z', P.mark z = ⊤ → P.mark z' = ⊤ → z' - z ∈ Ideles.small F 1 δ → ∀ s > 0,
      dist (P.box 𝓦.toMatrices u z c s) (P.box 𝓦.toMatrices u z' c s) ≤ ε

class Scales : Prop where
  out {τ : Scale} {F : Type} [Field F] [NumberField F] {L : Lin} [World L] (𝓦 : Wide τ F L) (X : Marked F L) {s : ℝ} (D) :
    0 < s → count 𝓦.toMatrices X s (s * D) = s * count 𝓦.toMatrices X 1 D

structure Flows {L : Lin} [World L] {Θ : Integers.Theta L} {Z : Flow} {ι : Type} (N : Cover Θ Z) (Z₁ : Subgroup Z) (V : ι → ℝ → L.Sub Unit) : Prop where
  mem (i) : ∀ s > 0, N.field (V i s)
  act : ∀ z ∈ Z₁, ∀ i, ∀ s > 0, N.act z (V i s) = V i (Z.exp z * s)

class HasFlows : Prop where
  out {τ : Scale} {F : Type} [Field F] [NumberField F] {L : Lin} [World L] [Sheaves L] [Places L] [Integers.Large L] (Θ : Integers.Theta L)
    (𝓦 : Wide τ F L) (u : Dial L) {ι : Type} (X : ι → Marked F L) : (Set.range X).Countable → (∀ i, X i 0 = ⊤ ∧ ∀ a, On u.sitesᶜ (X i a)) →
      ∀ᶠ N in covers Θ, ∀ A : Artin N.1 F, (A.IsTrue N.2 fun 𝔭 => 𝓦.div (some 𝔭)) → Flows N.2 A.group fun i s => value 𝓦.toMatrices u (X i) s 0

end SteinbergRankThree.Line
