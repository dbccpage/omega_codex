import Gln.Results.Clauses.AbelianVarieties.Assembly.Chebotarev
import Gln.Results.Clauses.AbelianVarieties.Parts.Central

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open NumberField Filter
open scoped Classical

theorem determinant_type (h : St_product_formula) {K : Type} [Field K] [NumberField K] (π : WeightForm K) : DeterminantType π.α fun τ => (π.l τ).count (-1 / 2) := by
  obtain ⟨ω, hω⟩ := Central.hecke_character π
  exact h K ω π.α π.f.n (fun τ => (π.l τ).count (-1 / 2)) (π.sat.mono fun _ hv => hv.1) hω

theorem join_infinity (hF : CorrespondenceFiniteAllNumberFields) (hI : Infinity) (hA : GeneralLinearForms.Reciprocity.AlmostEverywhere) : CorrespondenceAllNumberFields := fun K _ _ =>
  { toCorrespondenceFinite := hF K
    realPlace := fun P π d τ hτ h hd => by
      obtain ⟨c, κ, h₁, h₂⟩ := hI.1 K τ hτ
      exact ⟨(hI.2.1 K P π.α π.f.n d c h ((forms (K := K) hA).weight π).2 hd ⟨κ, h₂⟩).1, c, κ, h₁, h₂⟩
    real := fun P π d c h hd hc => hI.2.1 K P π.α π.f.n d c h ((forms (K := K) hA).weight π).2 hd hc
    hodge := fun P π d τ h hd => hI.2.2.1 K P π.α (fun τ => (π.l τ).count (-1 / 2)) d τ h hd (determinant_type hI.2.2.2 π) }

theorem theorem1_of_realStructure_shimuraTaniyama (hi : InfinityFromPremises) (hc : CoreFromPremises) (hd : St_decompose) (hb : St_block_sum) :
    GeneralLinearForms.AdelicTransferComparison.Transfers → CitedAbelianVarietyFacts → Weil → ClassicalFacts → TheoremB 2 → RealStructure → ShimuraTaniyamaFormula → CorrespondenceAllNumberFields := fun t h₁ h₂ h₃ h₄ h₅ h₆ =>
  have h := dense numberFieldArithmeticProperties_holds MainClauses.IntegralRep.places
  have hC : Core := hc h₁ h₂ h₃ h₄ (determines h hd hb MainClauses.IntegralRep.split_unique) h
  join_infinity (join hC (GeneralLinearForms.MainTheorems₃.everything t).2.2) (hi h₁ h₂ h₃ hC h₅ h₆) (GeneralLinearForms.MainTheorems₃.everything t).2.2

end MainClauses.AbelianCuspForms
