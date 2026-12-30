import Gln.GaussianModel.MaassForms.TwoLegs.Boxes.Defs
import Gln.GaussianModel.Foundations.Motives.Readings.Defs

noncomputable section
namespace SteinbergRankThree.Line
open GaussianFoundations GaussianFoundations.Galois Maass Filter Finset MeasureTheory NumberField.mixedEmbedding
open Maass.Legs hiding HasPatterns Unstable
open scoped Classical
variable {L : Lin} [World L] {d : ℕ}

variable (d) in
def unitCube : Set (Fin d → ℝ) := .pi .univ fun _ => .Ico 0 1

theorem measurableSet_unitCube : MeasurableSet (unitCube d) := .univ_pi fun _ => measurableSet_Ico
@[simp] theorem volume_unitCube : volume (unitCube d) = 1 := by simp [unitCube, Real.volume_pi_Ico]
theorem unitCube_subset : unitCube d ⊆ .Icc 0 1 := fun _ h => ⟨fun i => (h i trivial).1, fun i => (h i trivial).2.le⟩
instance : IsProbabilityMeasure (volume.restrict (unitCube d)) := ⟨by simp⟩

structure Balanced (P : Pattern L (Fin d → ℝ)) (δ : ℝ) (ρ : ℝ := 1 / 2) : Prop where
  eq_top : ∀ u ∉ unitCube d, P u = ⊤
  rk_eq : ∀ u ∈ unitCube d, rk (P u) = ρ
  le_of_mem {Ω : Lin} [Ranked Ω] {C : Class L} (j : PartialRankEmbedding C Ω) (Y : Ω.Sub Unit) : (∀ u, C (P u)) → ∫ u in unitCube d, rk (Y ⊓ j (P u)) ≤ rk Y * ρ + δ

theorem Balanced.le {P : Pattern L (Fin d → ℝ)} {δ ρ} (b : Balanced P δ ρ) {Ω : Lin} [Tensor Ω] (j : SitedFieldEmbedding L Ω) (Y : Ω.Sub Unit) :
    ∫ u in unitCube d, rk (Y ⊓ j (P u)) ≤ rk Y * ρ + δ := b.le_of_mem (j.toPartialRankEmbedding ⊤) Y fun _ => trivial

variable (L) in
def HasPatterns : Prop := ∀ d > 0, ∀ r : ℕ, ∀ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ ε > 0, ∃ c > 0, ∀ δ > 0, ∀ R : ℕ, ∃ P : Pattern L (Fin d → ℝ), Balanced P δ ρ ∧
  ∀ u₀ (u : Fin r → Fin d → ℝ), ∃ Y, Neutral Y ∧ rk Y = c ∧ ∀ m : Fin r → ℤ, (∀ i, |m i| ≤ R) → exc Y (P (u₀ + ∑ i, m i • u i)) ≤ ε * c

class Unstable : Prop where
  out {τ : Scale} {F : Type} [Field F] [NumberField F] {L : Lin} [World L] (𝓦 : Wide τ F L) {d : ℕ} (g : mixedSpace F ≃L[ℝ] Fin d → ℝ) : HasPatterns L →
    ∀ C : Class L, (∀ s : Set (L.Sub Unit), s.Finite → ∃ φ : Emb L L, (∀ X : L.Sub Unit, Neutral X → Neutral (φ X)) ∧ ∀ X ∈ s, C (φ X)) →
    ∃ c > 0, ∀ δ > 0, ∃ P : Pattern L _, Balanced P δ ∧ (∀ u, C (P u)) ∧ ∀ᶠ x in Ideles.fine F, ∀ z, ∀ s > 0,
      let X := (P.comap g).line x z
      c * (s * #X.support) ≤ count 𝓦.toMatrices X s (s * #X.support / 2)

end SteinbergRankThree.Line
