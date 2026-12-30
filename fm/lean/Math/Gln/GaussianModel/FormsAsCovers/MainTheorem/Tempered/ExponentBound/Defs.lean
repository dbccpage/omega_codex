import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Resonant.HarishChandra.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.Defs

namespace FormsAsCovers.Summit.Tempered

open NumberField GaussianFoundations.Ideles RamanujanBound.Cusp RamanujanBound.Change Infinity.Capelli Infinity.True.ResonantSeries
open scoped MatrixGroups

variable {n : ℕ} {E : Type} [Field E] [NumberField E]

def IsBelow (ι : GL (Fin n) ℂ ≃ₜ* GL (Fin n) (mixedEmbedding.mixedSpace E)) (σ : ℝ) (φ : GA n E → ℂ) : Prop :=
  ∃ K : ℕ, ∀ D ∈ envelope n, ∀ ψ, Takes ι D φ ψ → ∀ b, IsKernel K b → ∃ C, ∀ w, IsVector w → ∀ z ≠ (0 : ℂ), ∀ γ : SL(n, ℂ),
    ‖∫ y, ψ (y * (lift ι (z * γ · ·))⁻¹) * (∫ m, b m * w (y * lift ι m)) ∂vol n E‖ ≤ C * harish σ (γ · ·)

end FormsAsCovers.Summit.Tempered
