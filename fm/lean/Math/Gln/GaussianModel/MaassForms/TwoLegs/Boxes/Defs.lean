import Gln.GaussianModel.MaassForms.TwoLegs.ExactSolutions.Defs
import Gln.GaussianModel.MaassForms.TwoLegs.Covers.Defs
import Gln.GaussianModel.Foundations.Ideles.Boxes

noncomputable section
namespace Maass.Legs
open GaussianFoundations GaussianFoundations.Galois Filter Topology Finset MeasureTheory NumberField NumberField.mixedEmbedding
open GaussianFoundations.Ideles (Place Idele Adele arch site)
open scoped Classical

variable {τ : Scale} {F : Type} [Field F] [NumberField F] {L : Lin} [World L] {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]

variable (L E) in
structure Pattern where
  toFun : E → L.Sub Unit
  finite : (Set.range toFun).Finite
  neutral (z) : Neutral (toFun z)
  bounded : Bornology.IsBounded {z | toFun z ≠ ⊤}
  steady : ∀ᵐ z, ∀ᶠ z' in 𝓝 z, toFun z' = toFun z
  pos : ∃ᵐ z, toFun z ≠ ⊤

instance : CoeFun (Pattern L E) fun _ => E → L.Sub Unit := ⟨Pattern.toFun⟩

def square : Set (Fin 2 → ℝ) := .pi .univ fun _ => .Ico 0 1

namespace Pattern

@[simps] def comap [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [MeasureSpace E']
    [BorelSpace E'] [(volume : Measure E').IsAddHaarMeasure] (P : Pattern L E) (g : E' ≃L[ℝ] E) : Pattern L E' where
  toFun z := P (g z)
  finite := P.finite.subset (Set.range_comp_subset_range g P.toFun)
  neutral _ := P.neutral _
  bounded := g.antilipschitz.isBounded_preimage P.bounded
  steady := (ae_of_ae_map g.continuous.aemeasurable (Measure.absolutelyContinuous_isAddHaarMeasure _ volume P.steady)).mono
    fun _ h => g.continuous.continuousAt.eventually h
  pos h := P.pos (Measure.absolutelyContinuous_isAddHaarMeasure volume (volume.map g) (g.toHomeomorph.measurableEmbedding.ae_map_iff.2 h))

structure Balanced (P : Pattern L (Fin 2 → ℝ)) (δ : ℝ) : Prop where
  eq_top : ∀ u ∉ square, P u = ⊤
  rk_eq : ∀ u ∈ square, rk (P u) = 1 / 2
  le {Ω : Lin} [Tensor Ω] (j : SitedFieldEmbedding L Ω) (Y : Ω.Sub Unit) : ∫ u in square, rk (Y ⊓ j (P u)) ≤ rk Y / 2 + δ

variable (P : Pattern L (mixedSpace F))

def mark (z : Adele F) : L.Sub Unit := if z ∈ Ideles.integral F then P (arch z) else ⊤

theorem exists_cube : ∃ r, ∀ z, P.mark z ≠ ⊤ → z ∈ Ideles.cube F r := P.bounded.exists_norm_le.imp fun _ h z n => by
  obtain ⟨i, n⟩ := Classical.not_imp.1 (mt ite_eq_right_iff.2 n)
  exact ⟨h _ n, i⟩

@[simps] def line (x : Idele F) (z : Adele F) : Marked F L where
  toFun a := P.mark (site x z a)
  finite := let ⟨r, h⟩ := P.exists_cube; (Ideles.finite_sites (Ideles.isCompact_cube (r := r)) x z).subset fun _ => h _
  neutral a := by unfold mark; split; exacts [P.neutral _, Class.top _]

def box (𝓜 : Matrices τ F Adic.Admissible L) (u : Dial L) (z : Adele F) (c : Cl F) (s : ℝ) : L.Sub Unit := value 𝓜 u (P.line c.out z) s 0

end Pattern

class Boxes : Prop where
  isBox {τ : Scale} {F : Type} [Field F] [NumberField F] {L : Lin} [World L] (𝓦 : Wide τ F L) (u : Dial L) (P : Pattern L (mixedSpace F)) {z} :
    Module.finrank ℚ F = 2 → (∀ y, On u.sitesᶜ (P y)) → P.mark z = ⊤ → IsBox (fun 𝔭 => 𝓦.div (some 𝔭)) (P.box 𝓦.toMatrices u z)
  near {τ : Scale} {F : Type} [Field F] [NumberField F] {L : Lin} [World L] (𝓦 : Wide τ F L) (u : Dial L) (P : Pattern L (mixedSpace F)) :
    (∀ y, On u.sitesᶜ (P y)) → ∀ ε > 0, ∃ δ > 0, ∀ᶠ c in fine F, ∀ z z', P.mark z = ⊤ → P.mark z' = ⊤ → z' - z ∈ Ideles.small F 1 δ → ∀ s > 0,
      dist (P.box 𝓦.toMatrices u z c s) (P.box 𝓦.toMatrices u z' c s) ≤ ε

class Scales : Prop where
  out {τ : Scale} {F : Type} [Field F] [NumberField F] {L : Lin} [World L] (𝓦 : Wide τ F L) (X : Marked F L) {s : ℝ} (D) :
    Module.finrank ℚ F = 2 → 0 < s → count 𝓦.toMatrices X s (s * D) = s * count 𝓦.toMatrices X 1 D

class HasFlows : Prop where
  out {τ : Scale} {F : Type} [Field F] [NumberField F] {L : Lin} [World L] [Sheaves L] [Places L] [Integers.Large L] (Θ : Integers.Theta L)
    (𝓦 : Wide τ F L) (u : Dial L) {ι : Type} (X : ι → Marked F L) : Module.finrank ℚ F = 2 → (Factors Θ.primes fun 𝔭 => 𝓦.div (some 𝔭)) →
    (Set.range X).Countable → (∀ i, X i 0 = ⊤ ∧ ∀ a, On u.sitesᶜ (X i a)) →
      ∀ᶠ N in covers Θ, ∃ Z₁, Flows F N.2 Z₁ fun i s => value 𝓦.toMatrices u (X i) s 0

variable (L) in
def HasPatterns : Prop := ∃ c > 0, ∀ δ > 0, ∀ R : ℕ, ∃ P : Pattern L (Fin 2 → ℝ), P.Balanced δ ∧
  ∀ u₀ u₁ u₂, ∃ Y, Neutral Y ∧ ∀ i j : ℤ, |i| ≤ R → |j| ≤ R → rk Y / 2 + c ≤ rk (Y ⊓ P (u₀ + i • u₁ + j • u₂))

class Unstable : Prop where
  out {τ : Scale} {F : Type} [Field F] [NumberField F] {L : Lin} [World L] (𝓦 : Wide τ F L) : Module.finrank ℚ F = 2 → HasPatterns L →
    ∃ c > 0, ∀ δ > 0, ∀ G : Set (mixedSpace F →L[ℝ] Fin 2 → ℝ), IsCompact G → (∀ g ∈ G, Function.Bijective g) → ∃ P : Pattern L _, P.Balanced δ ∧
      ∀ g : mixedSpace F ≃L[ℝ] _, ↑g ∈ G → ∀ᶠ x in Ideles.fine F, ∀ z, ∀ s > 0,
        let X := (P.comap g).line x z
        c * (s * #X.support) ≤ count 𝓦.toMatrices X s (s * #X.support / 2)

end Maass.Legs
