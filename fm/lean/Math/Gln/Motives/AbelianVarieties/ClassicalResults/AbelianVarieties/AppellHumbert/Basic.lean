import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.AnalyticStatements

noncomputable section
namespace AbelianMotives.ClassicalResults₂.AppellHumbert₂
open ShtukaTheory.Abelian Complex Filter Topology
open scoped Real

namespace Basics

variable {g : ℕ}

theorem bounded (Ω : Period g) (ρ : E g → ℝ) (hc : Continuous ρ) (hp : ∀ a v, ρ (v + lat Ω a) = ρ v) :
    ∃ M, ∀ v, ρ v ≤ M := by
  have hΩ : Continuous fun x : HomologyBasisIndex g → ℝ => Ω x := Ω.toLinearMap.continuous_of_finiteDimensional
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : HomologyBasisIndex g → ℝ)) (b := 1)).bddAbove_image (hc.comp hΩ).continuousOn
  refine ⟨M, fun v => ?_⟩
  obtain ⟨x, rfl⟩ := Ω.surjective v
  have h : Ω x = Ω (fun i => Int.fract (x i)) + lat Ω fun i => ⌊x i⌋ := by
    rw [lat, ← map_add]
    congr 1
    funext i
    simp
  rw [h, hp]
  exact hM ⟨fun i => Int.fract (x i), ⟨fun i => Int.fract_nonneg _, fun i => (Int.fract_lt_one _).le⟩, rfl⟩

theorem re_add {T : E g →L[ℂ] E g} (hT : Herm T) (v w : E g) :
    (inner ℂ (v + w) (T (v + w))).re =
      (inner ℂ v (T v)).re + 2 * (inner ℂ w (T v)).re + (inner ℂ w (T w)).re := by
  have h : (inner ℂ v (T w)).re = (inner ℂ w (T v)).re := by
    rw [← hT, ← inner_conj_symm, conj_re]
  simp only [map_add, inner_add_left, inner_add_right, add_re, h]
  ring

theorem norm_fac (T : E g →L[ℂ] E g) (w z : E g) :
    ‖fac T w z‖ = Real.exp (π * (inner ℂ w (T z)).re + π / 2 * (inner ℂ w (T w)).re) := by
  have h : (π : ℂ) / 2 = ((π / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [fac, norm_exp, h, add_re, re_ofReal_mul, re_ofReal_mul]

theorem re_line {T : E g →L[ℂ] E g} (hT : Herm T) (v w : E g) (t : ℂ) :
    (inner ℂ (v + t • w) (T (v + t • w))).re ≤
      (inner ℂ v (T v)).re + ‖t‖ * (2 * ‖inner ℂ w (T v)‖ + ‖t‖ * (inner ℂ w (T w)).re) := by
  have h1 : (inner ℂ (t • w) (T v)).re ≤ ‖t‖ * ‖inner ℂ w (T v)‖ := by
    refine (re_le_norm _).trans (le_of_eq ?_)
    rw [inner_smul_left, norm_mul, Complex.norm_conj]
  have h2 : (inner ℂ (t • w) (T (t • w))).re = ‖t‖ ^ 2 * (inner ℂ w (T w)).re := by
    rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_mul', ← ofReal_pow, re_ofReal_mul]
  rw [re_add hT, h2]
  nlinarith [h1]

end Basics

theorem log : StLog := by
  intro g e he hne
  obtain ⟨F, ⟨-, hF⟩, -⟩ := isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨fun v => ⟨e v, hne v⟩, he.continuous.subtype_mk _⟩ : C(E g, {z : ℂ // z ≠ 0})) 0 (Complex.log (e 0))
    (Subtype.ext (exp_log (hne 0)))
  have hF' : ∀ v, e v = exp (F v) := fun v => (congrArg Subtype.val (congrFun hF v)).symm
  refine ⟨F, fun v => ?_, hF'⟩
  have hd : DifferentiableAt ℂ (fun x => F v + Complex.log (e x * (e v)⁻¹)) v := by
    refine (DifferentiableAt.clog ((he v).mul_const _) ?_).const_add _
    rw [mul_inv_cancel₀ (hne v)]
    exact one_mem_slitPlane
  refine hd.congr_of_eventuallyEq ?_
  have hb : ∀ᶠ x in 𝓝 v, dist (F x) (F v) < π := F.continuous.continuousAt.eventually (Metric.ball_mem_nhds _ Real.pi_pos)
  filter_upwards [hb] with x hx
  rw [dist_eq_norm] at hx
  have h := abs_lt.1 ((abs_im_le_norm _).trans_lt hx)
  rw [hF' x, hF' v, ← div_eq_mul_inv, ← exp_sub, log_exp h.1 h.2.le]
  ring

theorem liouville : StLiouville := by
  intro g Ω B hB hp v w
  obtain ⟨M, hM⟩ := Basics.bounded Ω (fun v => ‖B v‖) hB.continuous.norm hp
  refine hB.apply_eq_apply_of_bounded (isBounded_iff_forall_norm_le.2 ⟨M, ?_⟩) v w
  rintro _ ⟨x, rfl⟩
  exact hM x

theorem positive : StPositive := by
  intro g Ω T θ hT hθ hne hp w
  by_contra hw
  rw [not_le] at hw
  have hc : Continuous fun v : E g => (inner ℂ v (T v)).re :=
    continuous_re.comp (continuous_id.inner T.continuous)
  obtain ⟨M, hM⟩ := Basics.bounded Ω (fun v => ‖θ v‖ * Real.exp (-(π / 2 * (inner ℂ v (T v)).re)))
    (hθ.continuous.norm.mul (Real.continuous_exp.comp (continuous_const.mul hc).neg)) (by
      intro a v
      rw [hp, norm_mul, Basics.norm_fac, Basics.re_add hT, mul_comm _ ‖θ v‖, mul_assoc, ← Real.exp_add]
      congr 2
      ring)
  have hM0 : 0 ≤ M := le_trans (by positivity) (hM 0)
  have hM' : ∀ v, ‖θ v‖ ≤ M * Real.exp (π / 2 * (inner ℂ v (T v)).re) := fun v => by
    have h := hM v
    rwa [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h
  refine hne (funext fun v => ?_)
  have hd : Differentiable ℂ fun t : ℂ => θ (v + t • w) :=
    hθ.comp ((differentiable_id.smul_const w).const_add v)
  have h1 : Tendsto (fun r : ℝ => π / 2 * ((inner ℂ v (T v)).re +
      r * (2 * ‖inner ℂ w (T v)‖ + r * (inner ℂ w (T w)).re))) atTop atBot := by
    refine Tendsto.const_mul_atBot (by positivity) (tendsto_atBot_add_const_left _ _ ?_)
    exact Tendsto.atTop_mul_atBot₀ tendsto_id
      (tendsto_atBot_add_const_left _ _ (tendsto_id.atTop_mul_const_of_neg hw))
  have h2 := ((Real.tendsto_exp_atBot.comp h1).comp (tendsto_norm_cocompact_atTop (E := ℂ))).const_mul M
  rw [mul_zero] at h2
  have h3 : Tendsto (fun t : ℂ => θ (v + t • w)) (cocompact ℂ) (𝓝 0) := by
    refine squeeze_zero_norm (fun t => (hM' _).trans ?_) h2
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left (Basics.re_line hT v w t) (by positivity))) hM0
  simpa using hd.apply_eq_of_tendsto_cocompact 0 h3

end AbelianMotives.ClassicalResults₂.AppellHumbert₂
