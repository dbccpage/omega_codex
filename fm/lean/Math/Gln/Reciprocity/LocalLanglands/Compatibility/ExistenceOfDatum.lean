import Gln.Reciprocity.LocalLanglands.Compatibility.LocalGlobal
import Gln.Reciprocity.LocalLanglands.Compatibility.InterfaceLaws

theorem LocalLanglandsTheory.ofClaim (h : GeneralLinearForms.CompletedLFunctionComparison.Claim) : (∃ D : LocalLanglandsTheory.Datum, D.IsLanglands ∧ LocalLanglandsTheory.Compatibility D ∧ LocalLanglandsTheory.Correspondence D) ∧ LocalLanglandsTheory.Consequences :=
  LocalLanglandsTheory.ofInterface (LocalLanglandsTheory.LanglandsGroupFromClaim.langlandsGroup_of_lFunctionComparison h)
