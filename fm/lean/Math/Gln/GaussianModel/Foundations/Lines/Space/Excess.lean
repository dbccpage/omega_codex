import Mathlib

namespace GaussianFoundations.Lines
open ENNReal
variable {α : Type*} [CompleteLattice α] {σ : Sort*}

structure IsExcess (e : α → α → ℝ≥0∞) : Prop where
  eq_zero {X Y} : e X Y = 0 ↔ X ≤ Y
  sup_left (X Y) : e (X ⊔ Y) Y = e X Y
  inf_right (X Y) : e X (X ⊓ Y) = e X Y
  add {X Y Z} : Y ≤ X → Z ≤ Y → e X Z = e X Y + e Y Z
  sSup {s : Set α} (Y) : DirectedOn (· ≤ ·) s → e (sSup s) Y = ⨆ X ∈ s, e X Y
  sInf {s : Set α} (X) : DirectedOn (· ≥ ·) s → e X (sInf s) = ⨆ Y ∈ s, e X Y

namespace IsExcess
variable {e : α → α → ℝ≥0∞} (h : IsExcess e) {X Y X' Y' Z : α}
include h

theorem of_le (l : X ≤ Y) : e X Y = 0 := h.eq_zero.2 l

theorem mono (l : X ≤ X') (l' : Y' ≤ Y) : e X Y ≤ e X' Y' := by
  trans e X' Y
  · rw [← h.sup_left X, ← h.sup_left X', h.add (sup_le_sup_right l Y) le_sup_right]; exact le_add_self
  · rw [← h.inf_right X' Y, ← h.inf_right X' Y', h.add inf_le_left (inf_le_inf_left X' l')]; exact le_self_add

theorem split (X : α) (l : Z ≤ Y) : e X Z = e X Y + e (X ⊓ Y) Z := by
  rw [← h.inf_right X Z, h.add inf_le_left (inf_le_inf_left X l), h.inf_right, ← h.inf_right _ Z, inf_assoc, inf_eq_right.2 l]

theorem triangle (X Y Z : α) : e X Z ≤ e X Y + e Y Z := by
  rw [h.split X (le_sup_right : Z ≤ Y ⊔ Z), ← h.sup_left Y Z]
  exact add_le_add (h.mono le_rfl le_sup_left) (h.mono inf_le_right le_rfl)

theorem sup_eq (X Y Z : α) : e (X ⊔ Y) Z = e X (Y ⊔ Z) + e Y Z := by
  rw [← h.sup_left, sup_assoc, h.add le_sup_right le_sup_right, h.sup_left, h.sup_left]

theorem sup_le (X Y Z : α) : e (X ⊔ Y) Z ≤ e X Z + e Y Z := by
  rw [h.sup_eq]; exact add_le_add (h.mono le_rfl le_sup_right) le_rfl

theorem inf_le (X Y Z : α) : e X (Y ⊓ Z) ≤ e X Y + e X Z := by
  rw [h.split X inf_le_left, ← h.inf_right (X ⊓ Y), ← inf_assoc, inf_right_idem, h.inf_right]
  exact add_le_add le_rfl (h.mono inf_le_left le_rfl)

theorem sup_sup (X Y X' Y' : α) : e (X ⊔ Y) (X' ⊔ Y') ≤ e X X' + e Y Y' :=
  (h.sup_le ..).trans (add_le_add (h.mono le_rfl le_sup_left) (h.mono le_rfl le_sup_right))

theorem inf_inf (X Y X' Y' : α) : e (X ⊓ Y) (X' ⊓ Y') ≤ e X X' + e Y Y' :=
  (h.inf_le ..).trans (add_le_add (h.mono inf_le_left le_rfl) (h.mono inf_le_right le_rfl))

theorem iSup {X : σ → α} (d : Directed (· ≤ ·) X) (Y) : e (⨆ a, X a) Y = ⨆ a, e (X a) Y :=
  (h.sSup Y d.directedOn_range).trans iSup_range

theorem iInf {Y : σ → α} (d : Directed (· ≥ ·) Y) (X) : e X (⨅ a, Y a) = ⨆ a, e X (Y a) :=
  (h.sInf X d.directedOn_range).trans iSup_range

theorem eq_of_rank_le (l : X ≤ Y) (r : e Y ⊥ ≤ e X ⊥) (f : e X ⊥ ≠ ∞) : X = Y := by
  rw [h.add l bot_le] at r
  exact l.antisymm (h.eq_zero.1 (nonpos_iff_eq_zero.1 (ENNReal.le_of_add_le_add_right f (by rwa [zero_add]))))

theorem eq_of_corank_le (l : X ≤ Y) (r : e ⊤ X ≤ e ⊤ Y) (f : e ⊤ Y ≠ ∞) : X = Y := by
  rw [h.add le_top l] at r
  exact l.antisymm (h.eq_zero.1 (nonpos_iff_eq_zero.1 (ENNReal.le_of_add_le_add_left f (by rwa [add_zero]))))

end IsExcess
end GaussianFoundations.Lines
