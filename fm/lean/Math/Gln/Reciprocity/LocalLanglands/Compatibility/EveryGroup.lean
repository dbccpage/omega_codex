import Gln.Reciprocity.LocalLanglands.Compatibility.ExistenceOfDatum

open GeneralLinearForms.RamanujanBridge GeneralLinearForms.QuarticTwistFamilies GeneralLinearForms.CompletedLFunctionComparison in
theorem LocalLanglandsTheory.ofClaimAt {C Ω Z : Type} [CommRing C] [CommRing Ω] [TopologicalSpace C] [Fn C] [Sp C] [Group Z] [TopologicalSpace Z] {y : Fin 2 → C}
    (hC : IsComplexWithPiAndGamma y) (hΩ : IsQbar Ω) (N : GeneralLinearForms.CompletedLFunctionComparison.Datum C Ω Z) (h : N.IsLanglands) : ∃ (Ψ : C ≃+* ℂ) (Θ : Ω ≃+* LocalLanglandsTheory.Qb) (k : Dic' Ψ),
      Match Θ k.toDic (ofWords Θ k.toDic N) N ∧ LocalLanglandsTheory.Compatibility (ofWords Θ k.toDic N) ∧ LocalLanglandsTheory.Correspondence (ofWords Θ k.toDic N) :=
  let ⟨Ψ, Θ, k, m, e⟩ := LocalLanglandsTheory.LanglandsGroupFromClaim.of_claim_at hC hΩ N
  have r := LocalLanglandsTheory.localGlobal.2 _ (e.1 h)
  ⟨Ψ, Θ, k, m, r.1, r.2.1⟩
