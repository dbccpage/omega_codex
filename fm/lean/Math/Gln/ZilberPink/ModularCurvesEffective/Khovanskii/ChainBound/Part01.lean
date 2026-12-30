import Mathlib
import Gln.ZilberPink.ModularCurvesEffective.Khovanskii.Defs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularCurvesEffective.K

open Metric Set Filter Topology

theorem K4a_of : K4a := by
  rintro X V _ _ _ _ _ _ U H ⟨hU, hH, hb⟩
  have := FiniteDimensional.complete ℝ X
  have h1 : ∀ x ∈ U, ∃ (e : OpenPartialHomeomorph X V) (L : V →L[ℝ] X), H = e ∧ x ∈ e.source ∧
      HasFDerivAt e.symm L (H x) ∧ ∀ d, fderiv ℝ H x (L d) = d := fun x hx => by
    let L := (LinearEquiv.ofBijective (fderiv ℝ H x).toLinearMap (hb x hx)).toContinuousLinearEquiv
    have h : HasStrictFDerivAt H (L : X →L[ℝ] V) x :=
      (hH.contDiffAt (hU.mem_nhds hx)).hasStrictFDerivAt one_ne_zero
    exact ⟨_, _, rfl, h.mem_toOpenPartialHomeomorph_source, h.to_localInverse.hasFDerivAt, L.apply_symm_apply⟩
  refine ⟨fun a b σ σ' h2 h3 h4 ⟨s, hs, h5⟩ t ht => ?_, fun v d a b σ h2 t ht => ?_, fun Kc hK hKU => ?_⟩
  · have := Subtype.preconnectedSpace (isPreconnected_Icc (a := a) (b := b))
    refine congrArg Subtype.val (congrFun ((T2Space.isSeparatedMap (U.restrict H)).eq_of_comp_eq (fun x => ?_)
      (h2.restrict.subtype_mk fun t => (h4 t t.2).1) (h3.restrict.subtype_mk fun t => (h4 t t.2).2.1)
      (funext fun t => (h4 t t.2).2.2) ⟨s, hs⟩ (Subtype.ext h5)) ⟨t, ht⟩)
    obtain ⟨e, -, rfl, h6, -⟩ := h1 x x.2
    exact ⟨_, e.open_source.preimage continuous_subtype_val, h6, fun y hy z hz h =>
      Subtype.ext (e.injOn hy hz h)⟩
  · have h3 := Icc_mem_nhds ht.1 ht.2
    obtain ⟨h4, h5⟩ := h2.2 t (Ioo_subset_Icc_self ht)
    obtain ⟨e, L, rfl, h6, h7, h8⟩ := h1 _ h4
    refine ⟨L ((1 : ℝ) • d), ((h5 ▸ h7).comp_hasDerivAt t (((hasDerivAt_id t).smul_const d).const_add
      v)).congr_of_eventuallyEq ?_, by rw [h8, one_smul]⟩
    filter_upwards [h3, h2.1.continuousAt h3 (e.open_source.mem_nhds h6)] with s h9 h10
    exact (e.left_inv h10).symm.trans (congrArg _ (h2.2 s h9).2)
  · have m : ∀ {ε ε' : ℝ} {x}, ε' ≤ ε → (∃ s : V → X, ContinuousOn s (ball (H x) ε) ∧ s (H x) = x ∧
        ∀ v ∈ ball (H x) ε, s v ∈ U ∧ H (s v) = v) → ∃ s : V → X, ContinuousOn s (ball (H x) ε') ∧
        s (H x) = x ∧ ∀ v ∈ ball (H x) ε', s v ∈ U ∧ H (s v) = v := fun h ⟨s, h2, h3, h4⟩ =>
      ⟨s, h2.mono (ball_subset_ball h), h3, fun v hv => h4 v (ball_subset_ball h hv)⟩
    refine hK.induction_on ⟨1, one_pos, by simp⟩ (fun s t h ⟨ε, h2, h3⟩ => ⟨ε, h2, fun x hx => h3 x (h hx)⟩)
      (fun s t ⟨ε, h2, h3⟩ ⟨ε', h4, h5⟩ => ⟨_, lt_min h2 h4, fun x hx => hx.elim
        (fun h => m (min_le_left _ _) (h3 x h)) fun h => m (min_le_right _ _) (h5 x h)⟩) fun x hx => ?_
    obtain ⟨e, L, rfl, h2, -⟩ := h1 x (hKU hx)
    obtain ⟨r, hr, h3⟩ := Metric.isOpen_iff.1 (e.isOpen_inter_preimage_symm hU) (e x)
      ⟨e.map_source h2, by rw [mem_preimage, e.left_inv h2]; exact hKU hx⟩
    refine ⟨_, mem_nhdsWithin_of_mem_nhds ((e.isOpen_inter_preimage isOpen_ball).mem_nhds
      ⟨h2, mem_ball_self (half_pos hr)⟩), r / 2, half_pos hr, fun y hy => ?_⟩
    have h4 := (ball_half_subset _ hy.2).trans h3
    exact ⟨e.symm, e.continuousOn_symm.mono fun v hv => (h4 hv).1, e.left_inv hy.1,
      fun v hv => ⟨(h4 hv).2, e.right_inv (h4 hv).1⟩⟩

end ModularCurvesEffective.K
