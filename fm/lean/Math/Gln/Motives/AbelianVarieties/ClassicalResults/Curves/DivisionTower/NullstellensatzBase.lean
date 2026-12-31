import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.Defs

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Curves
open ShtukaTheory.Abelian Matrix Polynomial Filter Topology Real

variable (ℓ : ℕ) [Fact ℓ.Prime] (g : ℕ)

theorem lCover : LCover ℓ g := by
  intro X h
  by_contra ne
  obtain ⟨m, hm, le⟩ := Ideal.exists_le_maximal _ ne
  obtain ⟨x, rfl⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal Qbar hm
  obtain ⟨P, hP, hx⟩ := h x fun f hf => le (Ideal.mem_sup_left hf) x rfl
  exact hx.2 (le (Ideal.mem_sup_right (Ideal.subset_span ⟨P, hP, rfl⟩)) x rfl)

end AbelianMotives.ClassicalResults₂.Curves
