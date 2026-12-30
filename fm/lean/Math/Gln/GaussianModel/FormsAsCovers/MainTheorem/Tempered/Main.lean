import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.Projector.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.Means.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.NewtonSeries.AllEigenforms

namespace FormsAsCovers.Summit.Tempered

open NumberField
open FormsAsCovers.Infinity.True (IsSmoothCusp IsAllowed)
open scoped Classical

theorem projects {k : ℕ} {σ : ℝ} (h : σ ∈ Set.Ico 0 4⁻¹) (μ) : Projects (k := k) σ μ := Leaf.projects h.1 h.2 (separates h.1 h.2 μ)

variable {n N : ℕ} {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {ι : GL (Fin n) ℂ ≃ₜ* GL (Fin n) (mixedEmbedding.mixedSpace E)}

theorem KnownAtInfinity.isAllowed (H : KnownAtInfinity) (two : Module.finrank ℚ E = 2) (e : ∀ w g a b, (ι g a b).2 w = g a b) (pos : N ≠ 0) {μ φ S α}
    (h : IsSmoothCusp ι N μ φ) (form : Grand.Cusp.IsForm S α φ) (ne : φ ≠ 0) : IsAllowed ι μ φ := Series.isAllowed (fun _ _ => projects) H two e pos h form ne

end FormsAsCovers.Summit.Tempered
