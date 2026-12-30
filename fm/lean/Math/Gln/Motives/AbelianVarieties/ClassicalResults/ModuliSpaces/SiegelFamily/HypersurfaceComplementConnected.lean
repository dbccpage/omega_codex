import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.Defs

noncomputable section
namespace AbelianMotives.ClassicalResults₂.SiegelFamily
open Filter Topology Set Metric

namespace ComplexIdentityTheorem
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {U : Set V} {f : V → ℂ}

theorem eq_zero_of_convex (ho : IsOpen U) (hc : Convex ℝ U) (hf : DifferentiableOn ℂ f U) {p q : V} (hp : p ∈ U)
    (hq : q ∈ U) (h : f =ᶠ[𝓝 p] 0) : f q = 0 := by
  let l : ℂ → V := fun t => p + t • (q - p)
  have dl : Differentiable ℂ l := by fun_prop
  have l0 : l 0 = p := by simp [l]
  have l1 : l 1 = q := by simp [l]
  have cv : Convex ℝ (l ⁻¹' U) := by
    intro s hs t ht a b ha hb hab
    have e : l (a • s + b • t) = a • l s + b • l t := by
      simp only [l, smul_add, add_smul, smul_assoc]
      rw [add_add_add_comm, ← add_smul, hab, one_smul]
    rw [mem_preimage, e]
    exact hc hs ht ha hb hab
  have an : AnalyticOnNhd ℂ (f ∘ l) (l ⁻¹' U) :=
    (hf.comp dl.differentiableOn fun _ h => h).analyticOnNhd (ho.preimage dl.continuous)
  have t : Tendsto l (𝓝 0) (𝓝 p) := l0 ▸ dl.continuous.tendsto 0
  have := an.eqOn_zero_of_preconnected_of_eventuallyEq_zero cv.isPreconnected (z₀ := 0) (by rwa [mem_preimage, l0])
    (t.eventually h) (show 1 ∈ l ⁻¹' U by rwa [mem_preimage, l1])
  simpa [l1] using this

theorem eq_zero (ho : IsOpen U) (hc : IsPreconnected U) (hf : DifferentiableOn ℂ f U) {p q : V} (hp : p ∈ U)
    (hq : q ∈ U) (h : f =ᶠ[𝓝 p] 0) : f q = 0 := by
  have sub : U ⊆ {v | ∀ᶠ u in 𝓝 v, f u = 0} := by
    refine hc.subset_of_closure_inter_subset isOpen_setOfPred_eventually_nhds ⟨p, hp, h⟩ ?_
    rintro v ⟨hv, hU⟩
    obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.1 ho v hU
    obtain ⟨w, hw, hw'⟩ := mem_closure_iff_nhds.1 hv _ (ball_mem_nhds v r0)
    filter_upwards [ball_mem_nhds v r0] with u hu
    exact eq_zero_of_convex isOpen_ball (convex_ball v r) (hf.mono hr) hw hu hw'
  exact (sub hq).self_of_nhds
end ComplexIdentityTheorem

theorem conn : StConn := by
  intro V _ _ U h ho hc an A B hA hB cov ⟨p, ⟨pU, p0⟩, pA⟩ ⟨q, ⟨qU, q0⟩, qB⟩
  by_contra ne
  let f : V → ℂ := A.indicator fun v => h v * h v
  have onB (v) (vU : v ∈ U) (vB : v ∈ B) : f =ᶠ[𝓝 v] 0 := by
    filter_upwards [ho.mem_nhds vU, hB.mem_nhds vB] with u uU uB
    by_cases u0 : h u = 0
    · by_cases uA : u ∈ A <;> simp [f, uA, u0]
    · exact indicator_of_notMem (fun uA => ne ⟨u, ⟨uU, u0⟩, uA, uB⟩) _
  have df : DifferentiableOn ℂ f U := by
    intro v vU
    have dh := (an v vU).differentiableAt
    refine DifferentiableAt.differentiableWithinAt ?_
    by_cases v0 : h v = 0
    · have d2 : HasFDerivAt (fun v => h v * h v) (0 : V →L[ℂ] ℂ) v := by
        have := dh.hasFDerivAt.fun_mul dh.hasFDerivAt
        rwa [v0, zero_smul, add_zero] at this
      have fv : f v = 0 := by by_cases vA : v ∈ A <;> simp [f, vA, v0]
      refine HasFDerivAt.differentiableAt (f' := 0) (hasFDerivAt_iff_isLittleO.2 ?_)
      refine Asymptotics.IsBigO.trans_isLittleO (.of_norm_le fun u => ?_) (hasFDerivAt_iff_isLittleO.1 d2).norm_left
      simp only [fv, v0, mul_zero, sub_zero, zero_apply]
      exact norm_indicator_le_norm_self _ _
    · rcases cov ⟨vU, v0⟩ with vA | vB
      · refine (dh.fun_mul dh).congr_of_eventuallyEq ?_
        filter_upwards [hA.mem_nhds vA] with u uA using indicator_of_mem uA _
      · exact (differentiableAt_const 0).congr_of_eventuallyEq (onB v vU vB)
  have := ComplexIdentityTheorem.eq_zero ho hc df qU pU (onB q qU qB)
  rw [show f p = h p * h p from indicator_of_mem pA _] at this
  exact p0 (mul_self_eq_zero.1 this)

end AbelianMotives.ClassicalResults₂.SiegelFamily
