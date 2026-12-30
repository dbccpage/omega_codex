import Gln.AutomorphicForms.GeneralLinear.BridgeLanglandsGroup.Equivalence
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.SatakeParameterComparison
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Adeles.HaarMeasure
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Averages.Main
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.AdelicGroup.CuspForms

namespace LocalLanglandsTheory.LanglandsGroupFromClaim
open GeneralLinearForms.RamanujanBridge.Top

theorem cusps : GeneralLinearForms.AdelicTransferComparison.Cusps :=
  have mu := GeneralLinearForms.Proofs₂.AdeleHaarMeasure.main adele_basic_properties adelic_box adelic_strong_approximation₂
  have av := GeneralLinearForms.Proofs₂.AdelicAverages.main adele_basic_properties adelic_box adelic_strong_approximation₂ mu
  have cu := GeneralLinearForms.Proofs₂.AdelicCuspForms.main adelic_strong_approximation₂ mu av
  ⟨av, cu, fun _ _ _ _ _ => GeneralLinearForms.Main.SatakeParameterComparison.isCuspForm s_Ra_adelesLocallyCompact adelic_box adelic_strong_approximation₂ av cu⟩

theorem langlandsGroup_of_lFunctionComparison (h : GeneralLinearForms.CompletedLFunctionComparison.Claim) : LocalLanglandsTheory.LanglandsGroup := GeneralLinearForms.CompletedLFunctionComparison.ofClaim cusps h

open GeneralLinearForms.RamanujanBridge GeneralLinearForms.QuarticTwistFamilies GeneralLinearForms.CompletedLFunctionComparison in
theorem of_claim_at {C Ω Z : Type} [CommRing C] [CommRing Ω] [TopologicalSpace C] [Fn C] [Sp C] [Group Z] [TopologicalSpace Z] {y : Fin 2 → C}
    (hC : IsComplexWithPiAndGamma y) (hΩ : IsQbar Ω) (N : GeneralLinearForms.CompletedLFunctionComparison.Datum C Ω Z) : ∃ (Ψ : C ≃+* ℂ) (Θ : Ω ≃+* LocalLanglandsTheory.Qb) (k : Dic' Ψ),
      Match Θ k.toDic (ofWords Θ k.toDic N) N ∧ (N.IsLanglands ↔ (ofWords Θ k.toDic N).IsLanglands) := ofWords_iff cusps hC hΩ N

end LocalLanglandsTheory.LanglandsGroupFromClaim
