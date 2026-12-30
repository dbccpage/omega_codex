import Gln.Motives.AbelianVarieties.Covers.Curve.Basic

noncomputable section
namespace AbelianMotives.Cloth
open GaussianFoundations GaussianFoundations.Rules GaussianFoundations.Crossings GaussianFoundations.Graphs GaussianFoundations.Places MeasureTheory Set Filter
open GaussianFoundations.Motives (Onto constIndicatorProfile GalQ Qbar)
open GaussianFoundations.Flag (extendedHeight)
open ShtukaTheory.Positive.Cover (CompositumGroupData URep Embeds HasCoords)
variable {L : Lin} [World L] [Sheaves L] [Places L] {𝒵 𝒵' : Flow} {c : Curve L 𝒵} [MovingDivisors c] [Graphs c] [GraphBoxes c]
  {G₀ : QGroup} {Γ : Type} [Group Γ]

variable {B K K' X : L.Sub Unit} {σ : ℝ}

theorem Flat.inf (k : Flat B σ K) (k' : Flat B σ K') : Flat B σ (K ⊓ K') := by
  have step {K Y : L.Sub Unit} (k : Flat B σ K) (y : Bdl Y) (l : Y ≤ B) : ht (Y ⊓ K) - ht Y ≤ σ * (rk Y - rk (Y ⊓ K)) := by
    linear_combination k.slope _ (Bdl.sup y k.isBundleFlat) le_sup_right (sup_le l k.le) + ht_sup_add_inf y k.isBundleFlat + σ * rk_sup_add_inf Y K
  refine ⟨Bdl.inf k.isBundleFlat k'.isBundleFlat, inf_le_left.trans k.le, fun Y y le l => ?_⟩
  have := step k' (Bdl.inf y k.isBundleFlat) (inf_le_left.trans l)
  rw [inf_assoc, inf_of_le_right le] at this
  linarith [step k y l]

theorem exists_flat (b : Bdl B) (x : Bdl X) (le : X ≤ B) (σ : ℝ) :
    ∃ K, Flat B σ K ∧ X ≤ K ∧ σ * (rk K - rk X) ≤ ht X - ht K :=
  have s : IsSubbundlePair X B := ⟨x, b, le⟩
  ⟨step X B σ, ⟨bundle_step s σ, step_le s σ, slopesLe_zero.1 (slopesLe_step s σ)⟩, le_step s σ, by linarith [ht_step_le_left s σ]⟩

end AbelianMotives.Cloth
