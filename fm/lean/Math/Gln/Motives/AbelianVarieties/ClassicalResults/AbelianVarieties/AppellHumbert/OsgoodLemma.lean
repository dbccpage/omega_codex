import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.AnalyticStatements

noncomputable section
namespace AbelianMotives.ClassicalResults₂.AppellHumbert₂
open Complex Metric Set
open scoped Real

namespace Osgood

def Holds (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] : Prop :=
  ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] (S : Set (F →L[ℂ] ℂ)),
    (∀ x y, (∀ l ∈ S, l x = l y) → x = y) → ∀ (U : Set V) (f : V → F), IsOpen U → ContinuousOn f U →
      (∀ l ∈ S, DifferentiableOn ℂ (fun v => l (f v)) U) → AnalyticOnNhd ℂ f U

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]

theorem Holds.of_subsingleton [Subsingleton V] : Holds V := by
  intro F _ _ _ S _ U f _ _ _ x _
  have : f = fun _ => f x := funext fun y => congrArg f (Subsingleton.elim y x)
  rw [this]
  exact analyticAt_const

theorem Holds.of_equiv (e : V ≃L[ℂ] W) (h : Holds W) : Holds V := by
  intro F _ _ _ S hS U f hU hc hd x hx
  have h1 := h F S hS (e.symm ⁻¹' U) (fun w => f (e.symm w)) (hU.preimage e.symm.continuous)
    (hc.comp e.symm.continuous.continuousOn fun _ h => h)
    (fun l hl => (hd l hl).comp e.symm.differentiable.differentiableOn fun _ h => h) (e x) (by simpa using hx)
  have h2 := h1.comp ((e : V →L[ℂ] W).analyticAt x)
  convert h2 using 1
  funext v
  simp

theorem exists_integral (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] {X : Type} [TopologicalSpace X]
    [CompactSpace X] (γ : ℝ → X) (hγ : Continuous γ) :
    ∃ L : C(X, F) →L[ℂ] F, ∀ g, L g = ∫ θ in (0 : ℝ)..2 * π, g (γ θ) := by
  let L₀ : C(X, F) →ₗ[ℂ] F :=
    { toFun := fun g => ∫ θ in (0 : ℝ)..2 * π, g (γ θ)
      map_add' := fun g h => by
        simp only [ContinuousMap.add_apply]
        exact intervalIntegral.integral_add ((g.continuous.comp hγ).intervalIntegrable _ _)
          ((h.continuous.comp hγ).intervalIntegrable _ _)
      map_smul' := fun c g => by
        simp only [ContinuousMap.smul_apply, RingHom.id_apply]
        exact intervalIntegral.integral_smul c _ }
  refine ⟨L₀.mkContinuous |2 * π - 0| fun g => ?_, fun g => rfl⟩
  rw [mul_comm]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => g.norm_coe_le_norm _

theorem exists_kernel (c : ℂ) {R : ℝ} (hR : 0 < R) : ∃ K : ℂ → C(sphere c R, ℂ), AnalyticAt ℂ K c ∧
    ∀ z ∈ ball c R, ∀ ζ : sphere c R, K z ζ = ((ζ : ℂ) - c) * I * ((ζ : ℂ) - z)⁻¹ := by
  let u : C(sphere c R, ℂ) := ⟨Subtype.val, continuous_subtype_val⟩
  let d : C(sphere c R, ℂ) := ⟨fun ζ => ((ζ : ℂ) - c) * I, by fun_prop⟩
  have hu : ∀ z ∈ ball c R, IsUnit (u - z • (1 : C(sphere c R, ℂ))) := by
    intro z hz
    rw [ContinuousMap.isUnit_iff_forall_ne_zero]
    intro ζ h
    have h1 : (ζ : ℂ) = z := by simpa [u, sub_eq_zero] using h
    have h2 := ζ.2
    rw [h1, mem_sphere] at h2
    exact (mem_ball.1 hz).ne h2
  refine ⟨fun z => d * Ring.inverse (u - z • (1 : C(sphere c R, ℂ))), ?_, fun z hz ζ => ?_⟩
  · have h1 : AnalyticAt ℂ (fun z : ℂ => u - z • (1 : C(sphere c R, ℂ))) c :=
      analyticAt_const.sub (analyticAt_id.smul analyticAt_const)
    exact analyticAt_const.mul
      (AnalyticAt.comp (g := Ring.inverse) (analyticOnNhd_inverse _ (hu c (mem_ball_self hR))) h1)
  · have h1 := congrArg (fun k : C(sphere c R, ℂ) => k ζ) (Ring.inverse_mul_cancel _ (hu z hz))
    have h2 : Ring.inverse (u - z • (1 : C(sphere c R, ℂ))) ζ * ((ζ : ℂ) - z) = 1 := by simpa [u] using h1
    rw [ContinuousMap.mul_apply, eq_inv_of_mul_eq_one_left h2]
    rfl

theorem Holds.prod (h : Holds V) : Holds (ℂ × V) := by
  intro F _ _ _ S hS U f hU hc hd x hx
  obtain ⟨c, w₀⟩ := x
  obtain ⟨R, hR, hsub⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx)
  have hm : ∀ z ∈ closedBall c R, ∀ w ∈ ball w₀ R, (z, w) ∈ U := fun z hz w hw => hsub <| by
    rw [← closedBall_prod_same]
    exact ⟨hz, ball_subset_closedBall hw⟩
  let G : V → C(sphere c R, F) := fun w => ContinuousMap.mkD (fun ζ => f (ζ, w)) 0
  have hG : ∀ w ∈ ball w₀ R, ∀ ζ : sphere c R, G w ζ = f (ζ, w) := fun w hw ζ =>
    ContinuousMap.mkD_apply_of_continuous (f := fun ζ : sphere c R => f (ζ, w))
      (hc.comp_continuous (by fun_prop) fun ζ => hm _ (sphere_subset_closedBall ζ.2) _ hw)
  have hGc : ContinuousOn G (ball w₀ R) :=
    ContinuousMap.continuousOn_mkD_of_uncurry (fun w (ζ : sphere c R) => f (ζ, w)) 0
      (hc.comp (f := fun p : V × sphere c R => ((p.2 : ℂ), p.1)) (by fun_prop)
        fun p hp => hm _ (sphere_subset_closedBall p.2.2) _ hp.1)
  have hGa : AnalyticAt ℂ G w₀ := by
    refine h C(sphere c R, F) {m | ∃ l ∈ S, ∃ ζ, m = l.comp (ContinuousMap.evalCLM ℂ ζ)} ?_ (ball w₀ R) G isOpen_ball
      hGc ?_ w₀ (mem_ball_self hR)
    · intro a b hab
      ext ζ
      exact hS _ _ fun l hl => hab _ ⟨l, hl, ζ, rfl⟩
    · rintro _ ⟨l, hl, ζ, rfl⟩
      have h1 : DifferentiableOn ℂ (fun w => l (f (ζ, w))) (ball w₀ R) :=
        (hd l hl).comp (f := fun w : V => ((ζ : ℂ), w)) (by fun_prop)
          fun w hw => hm _ (sphere_subset_closedBall ζ.2) _ hw
      exact h1.congr fun w hw => congrArg l (hG w hw ζ)
  let γ : ℝ → sphere c R := fun θ => ⟨circleMap c R θ, circleMap_mem_sphere c hR.le θ⟩
  have hγ : Continuous γ := (continuous_circleMap c R).subtype_mk _
  obtain ⟨L, hL⟩ := exists_integral F γ hγ
  obtain ⟨K, hKa, hK⟩ := exists_kernel c hR
  have : IsBoundedSMul C(sphere c R, ℂ) C(sphere c R, F) := by
    refine IsBoundedSMul.of_norm_smul_le fun k g => ?_
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun ζ => ?_
    rw [ContinuousMap.smul_apply', norm_smul]
    exact mul_le_mul (k.norm_coe_le_norm _) (g.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)
  have : IsScalarTower ℂ C(sphere c R, ℂ) C(sphere c R, F) :=
    ⟨fun a k g => by ext ζ; simp [ContinuousMap.smul_apply', mul_smul]⟩
  have h1 : AnalyticAt ℂ (fun p : ℂ × V => K p.1 • G p.2) (c, w₀) :=
    (AnalyticAt.comp (g := K) (f := Prod.fst) hKa analyticAt_fst).smul
      (AnalyticAt.comp (g := G) (f := Prod.snd) hGa analyticAt_snd)
  have h2 : AnalyticAt ℂ (fun p : ℂ × V => (2 * π * I : ℂ)⁻¹ • L (K p.1 • G p.2)) (c, w₀) :=
    (AnalyticAt.comp (g := L) (L.analyticAt _) h1).const_smul
  refine h2.congr ?_
  filter_upwards [prod_mem_nhds (ball_mem_nhds c hR) (ball_mem_nhds w₀ hR)]
  rintro ⟨z, w⟩ ⟨hz, hw⟩
  refine hS _ _ fun l hl => ?_
  have h3 : DifferentiableOn ℂ (fun ζ => l (f (ζ, w))) (closedBall c R) :=
    (hd l hl).comp (f := fun ζ : ℂ => (ζ, w)) (by fun_prop) fun ζ hζ => hm _ hζ _ hw
  have h4 := h3.circleIntegral_sub_inv_smul hz
  have h5 : l (L (K z • G w)) = ∮ ζ in C(c, R), (ζ - z)⁻¹ • l (f (ζ, w)) := by
    rw [hL, ← l.intervalIntegral_comp_comm (f := fun θ => (K z • G w) (γ θ))
      (((K z • G w).continuous.comp hγ).intervalIntegrable _ _), circleIntegral]
    congr 1
    funext θ
    rw [ContinuousMap.smul_apply', hK z hz, hG w hw, map_smul, deriv_circleMap, mul_smul]
    simp only [γ, circleMap_sub_center]
  show l ((2 * π * I : ℂ)⁻¹ • L (K z • G w)) = l (f (z, w))
  rw [map_smul, h5, h4, inv_smul_smul₀ two_pi_I_ne_zero]

theorem holds (g : ℕ) : Holds (E g) := by
  induction g with
  | zero => exact Holds.of_subsingleton
  | succ g ih =>
    exact Holds.of_equiv (ContinuousLinearEquiv.ofFinrankEq (by simp [add_comm])) ih.prod

end Osgood

theorem osgood : StOsgood := fun g U f hU hf =>
  Osgood.holds g ℂ {ContinuousLinearMap.id ℂ ℂ} (fun _ _ h => h _ rfl) U f hU hf.continuousOn
    (by rintro _ rfl; exact hf)

end AbelianMotives.ClassicalResults₂.AppellHumbert₂
