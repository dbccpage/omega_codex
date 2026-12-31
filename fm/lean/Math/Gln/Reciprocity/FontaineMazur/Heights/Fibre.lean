import Gln.Reciprocity.FontaineMazur.Heights.Absorption
import Gln.Reciprocity.FontaineMazur.Heights.Profiles
import Gln.GaussianModel.AbcAndZeta.Zeta.HeightUpperBound.HarmonicFibre
import Gln.Reciprocity.FontaineMazur.Heights.Fibre.Descent

open Finset Filter Topology NumberField Discrete CatZeroCone EuclideanCone ModP FiltrationCone
open scoped NNReal RealInnerProductSpace Matrix
noncomputable section
namespace FontaineMazurTheory.Heights

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F} {ι κ Γ Δ : Type} [Fintype ι]
  [Fintype κ] [Finite Γ] [Nonempty Γ] [Finite Δ] [Nonempty Δ]

open ParabolicBundle HeightUpperBound

theorem absorbs_fibre {Δ : Type} [Fintype Δ] [Nonempty Δ] {I : 𝓞 F} (sq : (I : F) ^ 2 = -1) {r : ℝ≥0}
    {n lo hi : ℝ} (pos : 0 < r) (low : 0 < lo) {K : ℕ} (hK : 0 < K) {a c : ℝ → ℕ} (ha : IsCount n lo hi a)
    (hc : IsCount n lo hi c) {φ : Δ → Fin (K + 1) → ℤ} {x : Fin 4 → CenteredFamily X Δ}
    (hx : ∀ v, Absorbs (flag K (digits a) (digits (a + c))) (fun d => jets K v *ᵥ φ d) (x v)) :
    (∀ b : DigitProfile, (∀ j μ, (b j μ : ℝ) ≤ gain r K a c K j μ) →
      Absorbs (fun _ => b) φ (fibre (fourthRoots sq) (r * K) x 0)) ∧
    ∀ (w : CenteredFamily X Δ) (β : Fin (K + 1) → DigitProfile),
      Absorbs (fun l : Fin (K + 1) => (2 * l.1 / K : ℝ≥0) • (1 : DigitProfile)) φ w →
      (∀ l, (β l).IsCompactlySupported) → (∀ l j μ, (β l j μ : ℝ) ≤ gain r K a c l j μ + 2 * l.1 / K) →
      Absorbs β φ (fibre (fourthRoots sq) (r * K) x 0 ∔ w) := by
  refine ⟨fun b hb => ?_, fun w β hw _ hβ => ?_⟩
  · simpa [EuclideanCone.zero_smul] using FibreDescentReading.absorbs_fibre_coneAdd sq low hK ha hc pos hx (t := fun _ => 0)
      (β := fun _ => b) monotone_const (absorbs_one (c := 0) le_rfl) fun _ l _ j μ => by
        simpa using (hb j μ).trans (sub_nonneg.1 (FibreDescentReading.gain_sub_mem hK (r := r) pos l.is_le j μ).1)
  · refine FibreDescentReading.absorbs_fibre_coneAdd sq low hK ha hc pos hx (fun l l' (le : l.1 ≤ l'.1) => by gcongr) hw
      fun l l' le j μ => ?_
    push_cast
    linear_combination hβ l j μ + (FibreDescentReading.gain_sub_mem hK (a := a) (c := c) (r := r) pos (Fin.le_def.1 le) j μ).2

end FontaineMazurTheory.Heights
