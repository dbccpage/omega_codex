import Mathlib

namespace AutomorphicGLn.Family.Calculus
open NormedSpace Topology Filter

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] {f : R → ℂ}

theorem hasFDerivAt_step {D : R → ℂ} {X : R} {c : R → R} (l : R →L[ℝ] ℝ) (hc : ContinuousAt c 0) (one : c 0 = 1)
    (hD : ContinuousAt D 1) (der : ∀ x (t : ℝ), HasDerivAt (fun t : ℝ => f (c x * exp (t • X))) (D (c x * exp (t • X))) t) :
    HasFDerivAt (fun x => f (c x * exp (l x • X)) - f (c x)) (l.smulRight (D 1)) 0 := by
  refine .of_isLittleO (.trans_isBigO (.of_bound fun ε hε => ?_) (l.isBigO_sub _ 0))
  have lim : Tendsto (fun p : R × ℝ => c p.1 * exp (p.2 • X)) (𝓝 0 ×ˢ 𝓝 0) (𝓝 1) := by
    simpa [one] using (hc.tendsto.comp tendsto_fst).mul
      ((hasDerivAt_exp_smul_const X (0 : ℝ)).continuousAt.tendsto.comp tendsto_snd)
  obtain ⟨p, hp, q, hq, h⟩ := eventually_prod_iff.1 (Metric.tendsto_nhds.1 (hD.tendsto.comp lim) ε hε)
  obtain ⟨δ, hδ, ball⟩ := Metric.eventually_nhds_iff_ball.1 hq
  filter_upwards [hp, l.continuous.tendsto' 0 0 l.map_zero (Metric.ball_mem_nhds 0 hδ)] with x hx hl
  have := (convex_ball (0 : ℝ) δ).norm_image_sub_le_of_norm_hasDerivWithin_le (C := ε)
    (fun t _ => ((der x t).fun_sub ((hasDerivAt_id t).smul_const (D 1))).hasDerivWithinAt)
    (fun t ht => by simpa [dist_eq_norm] using (h hx (ball t ht)).le) (Metric.mem_ball_self hδ) hl
  simpa [sub_right_comm _ (f (c x))] using this

theorem differentiableAt_one [FiniteDimensional ℝ R] (D : R → R → ℂ) (hD : ∀ X, ContinuousAt (D X) 1)
    (der : ∀ X a, IsUnit a → ∀ t : ℝ, HasDerivAt (fun t : ℝ => f (a * exp (t • X))) (D X (a * exp (t • X))) t) :
    DifferentiableAt ℝ f 1 := by
  let b := Module.finBasis ℝ R
  let l (i) : R →L[ℝ] ℝ := (b.coord i).toContinuousLinearMap
  have chart (s : Finset _) : ∃ c : R → R, c 0 = 1 ∧ (∀ x, IsUnit (c x)) ∧
      HasStrictFDerivAt c (∑ i ∈ s, (l i).smulRight (b i)) 0 ∧ DifferentiableAt ℝ (fun x => f (c x)) 0 := by
    induction s using Finset.induction with
    | empty => exact ⟨fun _ => 1, rfl, fun _ => isUnit_one, hasStrictFDerivAt_const _ _, differentiableAt_const _⟩
    | insert i s hi ih =>
      obtain ⟨c, one, unit, hc, hf⟩ := ih
      refine ⟨fun x => c x * exp (l i x • b i), by simp [one], fun x => (unit x).mul ?_, ?_, ?_⟩
      · exact isUnit_exp_of_mem_ball (𝕂 := ℝ) (by simp [expSeries_radius_eq_top])
      · refine (hc.fun_mul' ((hasStrictDerivAt_exp_smul_const (b i) (l i 0)).hasStrictFDerivAt.comp 0
          (l i).hasStrictFDerivAt)).congr_fderiv ?_
        ext x
        simp [one, Finset.sum_insert hi]
      · simpa using (hasFDerivAt_step (l i) hc.continuousAt one (hD (b i))
          fun x => der _ _ (unit x)).differentiableAt.fun_add hf
  obtain ⟨c, one, -, hc, hf⟩ := chart .univ
  have h : HasStrictFDerivAt c (ContinuousLinearEquiv.refl ℝ R : R →L[ℝ] R) 0 := hc.congr_fderiv (by ext x; simp [l])
  rw [← h.localInverse_apply_image] at hf
  rw [← one]
  exact (hf.comp _ h.to_localInverse.differentiableAt).congr_of_eventuallyEq
    (h.eventually_right_inverse.mono fun x hx => congrArg f hx.symm)

end AutomorphicGLn.Family.Calculus
