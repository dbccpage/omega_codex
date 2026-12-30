import Gln.GaussianModel.Ramanujan.Descent.Cone
import Gln.GaussianModel.Ramanujan.Module.ProductOfLines.Beilinson.Defs

namespace RamanujanBound.Descent

open CategoryTheory Limits Axes Axes.Large Lines

variable {r : ℕ} {R : Type} [Ring R] [BigLength R] {X Y Z : (lines r).Large R} {c m : ℤ}

theorem eq_zero_of_hrank (f : X ⟶ Y) (le : BoxCohomologyVanishesAbove c m X) (ge : BoxCohomologyVanishesBelow c m Y) (z : ∀ a ∈ box r c, hrank f a m = 0) : f = 0 := by
  obtain ⟨F, p, t⟩ := IsTri.cocone f
  obtain ⟨A, V, u, _, t', l, g⟩ := exists_trunc c m F
  obtain ⟨w, v, o, -, e⟩ := t'.exists_octahedron t (tri_cone _)
  obtain ⟨d, k⟩ := (tri_cone (u ≫ p)).rot
  have : BoxCohomologyVanishesAbove c (m - 1) (cone (u ≫ p)) := fun a b n h => by
    rw [cohomologyLength_eq_hrank_add k, ← nonpos_iff_eq_zero]
    grw [hrank_le_tgt d, cohomologyLength_shift₂, l a b _ (by omega), add_zero]
    obtain rfl | h : m = n ∨ m < n := by omega
    · grw [hrank_le_comp_add o, e, z a b, hrank_le_src w, g a b _ (by omega), add_zero]
    · grw [hrank_le_src, le a b n h]
  rw [← e, this.perp ge (by omega) v, comp_zero]

def VanishesIntoDegreesAbove (c m : ℤ) (f : X ⟶ Y) : Prop := ∀ V (g : Y ⟶ V), BoxCohomologyVanishesBelow c (m + 1) V → f ≫ g = 0

theorem VanishesIntoDegreesAbove.of_source (h : BoxCohomologyVanishesAbove c m X) (f : X ⟶ Y) : VanishesIntoDegreesAbove c m f := fun _ _ g => h.perp g (by omega) _

theorem VanishesIntoDegreesAbove.comp {f : X ⟶ Y} (h : VanishesIntoDegreesAbove c m f) {g : Y ⟶ Z} (z : ∀ a ∈ box r c, hrank g a m = 0) : VanishesIntoDegreesAbove c (m - 1) (f ≫ g) := fun V q ge => by
  obtain ⟨A, W, u, p, t, l, k⟩ := exists_trunc c m Y
  obtain ⟨v, rfl⟩ := t.lift f (h W p k)
  rw [Category.assoc, Category.assoc, eq_zero_of_hrank (u ≫ g ≫ q) l (by simpa using ge), comp_zero]
  exact fun a b => nonpos_iff_eq_zero.1 (((hrank_comp_le_right ..).trans (hrank_comp_le_left ..)).trans (z a b).le)

end RamanujanBound.Descent
