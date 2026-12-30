import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.HalfTwist.Defs

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.HalfTwist₂

theorem mem_fix {C : Type} [Field C] {c : Set C} {σ : RingAut C} : σ ∈ fix c ↔ ∀ x ∈ c, σ x = x :=
  mem_fixingSubgroup_iff (RingAut C)

theorem fix_anti {C : Type} [Field C] {c c' : Set C} (h : c ⊆ c') : fix c' ≤ fix c :=
  fun _ hσ => mem_fix.2 fun x hx => mem_fix.1 hσ x (h hx)

theorem stLarge : StLarge := by
  intro C _
  classical
  have k (H : Subgroup (RingAut C)) (c c' : Set C) (h : c ⊆ c') (hc : H.relIndex (fix c) ≠ 0) : H.relIndex (fix c') ≠ 0 :=
    fun h0 => hc (Subgroup.relIndex_eq_zero_of_le_right (fix_anti h) h0)
  refine ⟨fun c => ⟨c, by rw [Subgroup.relIndex_self]; exact one_ne_zero⟩, ?_, k⟩
  rintro H H' ⟨c, hc⟩ ⟨c', hc'⟩
  exact ⟨c ∪ c', Subgroup.relIndex_inf_ne_zero (k _ _ _ (by simp) hc) (k _ _ _ (by simp) hc')⟩

end AbelianMotives.ClassicalResults₂.HalfTwist₂
