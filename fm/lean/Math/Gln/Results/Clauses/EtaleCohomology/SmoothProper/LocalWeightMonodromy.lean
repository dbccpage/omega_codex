import Gln.Results.Clauses.EtaleCohomology.SmoothProper.PuritySteps

set_option autoImplicit false

namespace MainClauses.ArithmeticGeometry.Proper

theorem overPAdic (summand : St_Summand) (away : St_Away) (projective : ReciprocityAllWeights.EtaleCohomologyOfVarieties.OverPAdicFields) : WeightMonodromyOverPadicFields := by
  intro p ℓ _ _ ne F _ X f d hf i
  have : IsAlgClosure F (PadicAlgCl p) := ⟨inferInstance, inferInstance⟩
  obtain ⟨Y, g, hg, h⟩ := summand F f d hf.1 hf.2
  obtain ⟨⟨r', ρ', hρ'⟩, pure⟩ := projective p ℓ ne F Y g d hg i
  obtain ⟨ex, sub⟩ := h _ ℓ i r' ρ' hρ'
  exact ⟨ex, fun r ρ hρ => away p ℓ r r' i F ρ ρ' (sub r ρ hρ) (pure r' ρ' hρ')⟩

theorem jannsen (summand : St_Summand) (atP : PadicPurityOfSummands) (projective : ReciprocityAllWeights.EtaleCohomologyOfVarieties.JannsenOverPAdicFields) (semistable : ReciprocityAllWeights.EtaleCohomologyOfVarieties.PotentiallySemistableOverPadicFields) :
    JannsenWeightMonodromyPadic := by
  intro p _ F _ X f d hf i
  have : IsAlgClosure F (PadicAlgCl p) := ⟨inferInstance, inferInstance⟩
  obtain ⟨Y, g, hg, h⟩ := summand F f d hf.1 hf.2
  obtain ⟨⟨r', ρ', L', hρ', hL'⟩, pure⟩ := projective p F Y g d hg i
  obtain ⟨⟨r, ρ, hρ⟩, sub⟩ := h _ p i r' ρ' hρ'
  refine ⟨⟨r, ρ, Function.extend (AlgEquiv.restrictScalars ℚ_[p]) ρ 1, hρ, (AlgEquiv.restrictScalars_injective ℚ_[p]).extend_apply ρ 1⟩,
    fun r ρ L hρ hL => ?_⟩
  obtain ⟨S, T, one, comm⟩ := sub r ρ hρ
  have on (H) (le : H ≤ F.fixingSubgroup) : IsSummandOn H L L' := ⟨S, T, one, fun γ hγ => by
    obtain ⟨σ, rfl⟩ : ∃ σ : Gal(PadicAlgCl p/F), σ.restrictScalars ℚ_[p] = γ := ⟨F.fixingSubgroupEquiv ⟨γ, le hγ⟩, rfl⟩
    rw [hL, hL']
    exact comm σ⟩
  obtain ⟨H, le, hH⟩ := semistable p F Y g d hg i r' ρ' L' hρ' hL'
  exact ⟨(atP p r r' _ L L' (on _ le_rfl)).2 i (pure r' ρ' L' hρ' hL'), H, le, (atP p r r' H L L' (on H le)).1 hH⟩

end MainClauses.ArithmeticGeometry.Proper
