import SortTranslation
import Lean4Lean.Verify.LevelStd

namespace Owe200.SortTranslation

open Lean Lean4Lean

/-- This corollary uses the pinned Lean4Lean assumptions about Lean library
operations. The C++ kernel's own level comparison is a separate operation. -/
theorem library_sort_conversion (E : VEnv) (P : List Name) (Γ : List VExpr)
    {l r : Level} (hl : Scoped P l) (hr : Scoped P r)
    (accepted : Level.isEquiv l r = true) :
    ∃ l' r', VLevel.ofLevel P l = some l' ∧ VLevel.ofLevel P r = some r' ∧
      E.IsDefEq P.length Γ (.sort l') (.sort r') (.sort (.succ l')) := by
  obtain ⟨l', tl⟩ := translate_scoped hl
  obtain ⟨r', tr⟩ := translate_scoped hr
  exact ⟨l', r', tl, tr, .sortDF (.of_ofLevel tl) (.of_ofLevel tr)
    (Level.isEquiv_wf accepted tl tr)⟩

#print axioms library_sort_conversion

end Owe200.SortTranslation
