import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.NewtonSeries.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.ExponentBound.Main
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Resonant.HarishChandra.TemperedTest

namespace FormsAsCovers.Summit.Tempered.Series

open NumberField
open FormsAsCovers.Infinity.True (IsSmoothCusp IsAllowed)
open scoped Classical

variable {n N : ℕ} {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {ι : GL (Fin n) ℂ ≃ₜ* GL (Fin n) (mixedEmbedding.mixedSpace E)}

theorem isAllowed (projects : ∀ k, ∀ σ ∈ Set.Ico 0 4⁻¹, ∀ μ, Projects (k := k) σ μ) (H : KnownAtInfinity) (two : Module.finrank ℚ E = 2)
    (e : ∀ w g a b, (ι g a b).2 w = g a b) (pos : N ≠ 0) {μ φ S α} (h : IsSmoothCusp ι N μ φ) (form : Grand.Cusp.IsForm S α φ) (ne : φ ≠ 0) : IsAllowed ι μ φ := by
  obtain small | big := le_or_gt n 1
  · exact .inl fun _ _ a b j _ => by rw [show a = b by omega, sub_self]; exact (Nat.cast_ne_zero.2 j.succ_ne_zero).symm
  obtain ⟨⟨k, rfl⟩, M, dvd, level⟩ := And.intro (Nat.exists_eq_add_of_le' (m := 2) big) h.level
  replace pos := ne_zero_of_dvd_ne_zero pos dvd
  obtain ⟨σ, m, below⟩ := H.exists_isBelow two e form ne pos ⟨h.cusp, level⟩ h.derivatives
  exact .inr (isTempered e pos below ⟨h.cusp, level⟩ (projects k σ m μ) m h.character h.derivatives)

end FormsAsCovers.Summit.Tempered.Series
