import Gln.Reciprocity.LocalLanglands.Compatibility.Main
import Gln.Reciprocity.LocalLanglands.Compatibility.Prerequisites

theorem LocalLanglandsTheory.localGlobal : LocalLanglandsTheory.LocalGlobal := LocalLanglandsTheory.localGlobal_of LocalLanglandsTheory.compatibilityPrerequisites_holds
theorem LocalLanglandsTheory.ofInterface (h : LocalLanglandsTheory.LanglandsGroup) : (∃ D : LocalLanglandsTheory.Datum, D.IsLanglands ∧ LocalLanglandsTheory.Compatibility D ∧ LocalLanglandsTheory.Correspondence D) ∧ LocalLanglandsTheory.Consequences :=
  h.elim fun D hD => have r := LocalLanglandsTheory.localGlobal.2 D hD; ⟨⟨D, hD, r.1, r.2.1⟩, r.2.2⟩
