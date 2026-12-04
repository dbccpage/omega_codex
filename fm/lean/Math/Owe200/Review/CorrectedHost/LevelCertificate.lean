import SortTranslation

namespace Owe200.SortTranslation

open Lean Lean4Lean

/-- A finite proof object for a fragment of universe conversion on Lean's own
    level syntax. Each leaf records the algebraic rule that justifies a step. -/
inductive LevelConversion : Level → Level → Prop where
  | refl (a) : LevelConversion a a
  | symm : LevelConversion a b → LevelConversion b a
  | trans : LevelConversion a b → LevelConversion b c → LevelConversion a c
  | succ : LevelConversion a a' → LevelConversion (.succ a) (.succ a')
  | max : LevelConversion a a' → LevelConversion b b' → LevelConversion (.max a b) (.max a' b')
  | imax : LevelConversion a a' → LevelConversion b b' → LevelConversion (.imax a b) (.imax a' b')
  | maxZero (a) : LevelConversion (.max a .zero) a
  | maxSelf (a) : LevelConversion (.max a a) a
  | maxComm (a b) : LevelConversion (.max a b) (.max b a)
  | maxAssoc (a b c) : LevelConversion (.max (.max a b) c) (.max a (.max b c))
  | succMax (a b) : LevelConversion (.succ (.max a b)) (.max (.succ a) (.succ b))
  | imaxZero (a) : LevelConversion (.imax a .zero) .zero
  | imaxSucc (a b) : LevelConversion (.imax a (.succ b)) (.max a (.succ b))
  | imaxMax (a b c) :
    LevelConversion (.imax a (.max b c)) (.max (.imax a b) (.imax a c))

private theorem imax_mono (a : Nat) {b c : Nat} (h : b ≤ c) :
    Lean.Nat.imax a b ≤ Lean.Nat.imax a c := by
  cases b with
  | zero => exact Nat.zero_le _
  | succ b =>
    cases c with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ c => exact Nat.max_le.mpr ⟨Nat.le_max_left .., Nat.le_trans h (Nat.le_max_right ..)⟩

private theorem imax_distrib (a b c : Nat) :
    Lean.Nat.imax a (max b c) = max (Lean.Nat.imax a b) (Lean.Nat.imax a c) := by
  rcases Nat.le_total b c with h | h
  · rw [Nat.max_eq_right h, Nat.max_eq_right (imax_mono a h)]
  · rw [Nat.max_eq_left h, Nat.max_eq_left (imax_mono a h)]

theorem LevelConversion.eval {l r : Level} (d : LevelConversion l r)
    (ρ : Name → Nat) (μ : LMVarId → Nat) : namedValue ρ μ l = namedValue ρ μ r := by
  induction d with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | succ _ ih => exact congrArg Nat.succ ih
  | max _ _ ih₁ ih₂ => simp only [namedValue, ih₁, ih₂]
  | imax _ _ ih₁ ih₂ => simp only [namedValue, ih₁, ih₂]
  | maxZero => exact Nat.max_zero ..
  | maxSelf => exact Nat.max_self ..
  | maxComm => exact Nat.max_comm ..
  | maxAssoc => exact Nat.max_assoc ..
  | succMax => exact (Nat.succ_max_succ ..).symm
  | imaxZero => rfl
  | imaxSucc => rfl
  | imaxMax => exact imax_distrib ..

/-- Every certified, scoped universe conversion produces a derivation in the
    pinned Lean4Lean judgment, at the specified type and in any context. -/
theorem certified_sort_conversion (E : VEnv) (P : List Name) (Γ : List VExpr)
    {l r : Level} (hl : Scoped P l) (hr : Scoped P r) (d : LevelConversion l r) :
    ∃ l' r', VLevel.ofLevel P l = some l' ∧ VLevel.ofLevel P r = some r' ∧
      E.IsDefEq P.length Γ (.sort l') (.sort r') (.sort (.succ l')) :=
  sort_conversion E P Γ hl hr (fun ρ => d.eval ρ _)

theorem imax_reordered (u v : Level) :
    LevelConversion (.imax u (.max .zero (.succ v))) (.max (.succ v) u) :=
  .trans (.imax (.refl u) (.trans (.maxComm ..) (.maxZero _)))
    (.trans (.imaxSucc u v) (.maxComm ..))

theorem imax_reordered_typed (E : VEnv) (P : List Name) (Γ : List VExpr)
    {u v : Level} (hu : Scoped P u) (hv : Scoped P v) :
    ∃ l' r', VLevel.ofLevel P (.imax u (.max .zero (.succ v))) = some l' ∧
      VLevel.ofLevel P (.max (.succ v) u) = some r' ∧
      E.IsDefEq P.length Γ (.sort l') (.sort r') (.sort (.succ l')) :=
  certified_sort_conversion E P Γ ⟨hu, trivial, hv⟩ ⟨hv, hu⟩ (imax_reordered u v)

#print axioms LevelConversion.eval
#print axioms certified_sort_conversion
#print axioms imax_reordered
#print axioms imax_reordered_typed

end Owe200.SortTranslation
