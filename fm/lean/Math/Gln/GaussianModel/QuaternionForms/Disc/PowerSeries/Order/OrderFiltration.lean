import Gln.GaussianModel.QuaternionForms.Disc.PowerSeries.Order.Action
import Gln.GaussianModel.QuaternionForms.Disc.PowerSeries.Order.SaturatedIdeals

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology SeriesOrder
open PowerSeries (X C coeff)
open scoped ENNReal PowerSeries Pointwise

variable {F : Type} [VField F] {s s' : ℝ} (T : SeriesSpace F) {a b : 𝒪 F}

theorem SeriesOrder.act_mem (l : s ≤ v (a : F)) : T.act a ∈ T.order s :=
  img_le.1 (le_iInf₂ fun _ _ => le_iInf fun w => img_le_img.2 (map_dvd T.act (dvd_of_within w l)))

theorem SeriesOrder.sat_order (s) : Sat C (T.order s) := .iInf fun _ => .iInf fun h => .iInf fun w =>
  let ⟨_, d⟩ := T.act_dvd_X_pow h w
  let ⟨_, _, _, k⟩ := exists_division (z := ()) d apart_unit
  .of_basis k.1

namespace SeriesSpace

theorem order_le_img (h : a ⫫ T.frame) (w : Within 0 s (a : F)) : T.order s ≤ img (T.act a) := iInf₂_le_of_le a h (iInf_le _ w)
theorem order_anti : Antitone T.order := fun _ _ l => le_iInf₂ fun _ h => le_iInf fun w => T.order_le_img h (w.mono le_rfl l)
theorem order_of_nonpos (h : s ≤ 0) : T.order s = ⊤ := RIdeal.eq_top_iff.2 (T.act.map_one ▸ act_mem T (Levels.le_v_int h 1))

theorem lies_order : Lies (range T.frame) (T.order s) := by
  have le (g : 𝔖) (e : g • T.frame = T.frame) : T.order s ≤ g⁻¹ • T.order s := by
    rw [← RIdeal.copy_le_copy (g := g), smul_inv_smul]
    refine le_iInf₂ fun a h => le_iInf fun w => ?_
    have := (RIdeal.copy_le_copy (g := g)).2 (T.order_le_img (a := g⁻¹ • a) (inv_smul_eq_iff.2 e.symm ▸ h.smul g⁻¹) (w.smul _))
    rwa [RIdeal.copy_img, ← Act.smul_apply, T.lies.fixed (by simpa using Frame.smul_eq_iff.1 e)] at this
  exact T.frame.lies.of fun g e => le_antisymm (by simpa using (RIdeal.copy_le_copy (g := g)).2 (le g e)) (by simpa using le g⁻¹ (inv_smul_eq_iff.2 e.symm))

theorem rk_order_sup (h : a ⫫ T.frame) (l : 0 ≤ s) : SRk ⊤ (T.order s ⊔ img (T.act a)) = .ofReal (lenTo s (a : F)) := by
  have c (S) := (ENNReal.continuous_ofReal.comp (lipschitz_lenTo (a : F)).continuous).continuousWithinAt (s := S) (x := s)
  refine le_antisymm (ge_of_tendsto (c (Ioi s)) (eventually_nhdsWithin_of_forall fun t m => ?_)) ?_
  · obtain ⟨b, k, w⟩ := exists_pure F l m T.frame
    rw [comp_apply, ← Len_top_mulϖ_sup_img, sup_comm, sup_comm _ (img a)]
    exact (Gauge.anti_right _ (sup_le_sup_left (img_le.2 (act_mem T w.le)) _)).trans ((T.rk_top_row h k w).trans_le
      (Gauge.anti_right _ (sup_le_sup_left (fun _ m => mem_img.2 (dvd_of_within w (mem_mulϖ_top.1 m))) _)))
  obtain rfl | l := l.eq_or_lt
  · simp [lenTo_of_nonpos]
  refine le_of_tendsto (c (Iio s)) (eventually_of_mem (Ioo_mem_nhdsLT l) fun t m => ?_)
  obtain ⟨b, k, w⟩ := exists_pure F m.1.le m.2 T.frame
  rw [comp_apply, ← Len_top_mulϖ_sup_img, sup_comm, sup_comm (T.order s)]
  exact (Gauge.anti_right _ (sup_le_sup_left (img_le.2 (mem_mulϖ_top.2 w.le)) _)).trans ((T.rk_top_row h k w).ge.trans
    (Gauge.anti_right _ (sup_le_sup_left (T.order_le_img k (w.mono m.1.le le_rfl)) _)))

theorem _root_.QuaternionForms.SeriesOrder.rk_top (l : 0 ≤ s) : SRk ⊤ (T.order s) = .ofReal s := by simpa [l] using T.rk_order_sup zero_apart l

theorem rk_order (h : 0 ≤ s) : SRk (T.order s) (T.order s') = .ofReal (s' - s) := by
  obtain l | l := le_total s' s
  · rw [Gauge.eq_zero _ (T.order_anti l), ENNReal.ofReal_of_nonpos (sub_nonpos.2 l)]
  · rw [ENNReal.ofReal_sub _ h, ← rk_top T (h.trans l), ← SRk.add_of_le le_top (T.order_anti l), rk_top T h]; simp

set_option linter.unusedVariables false in
theorem act_mul_mem_order (h : a ⫫ T.frame) (l : s ≤ v (a : F)) {f} (m : f ∈ T.order s') : T.act a * f ∈ T.order (s + s') := by
  obtain p | p := le_total s' 0
  · exact RIdeal.mul_mem (act_mem T (le_v_of_le l (by linarith))) f
  refine (sat_order T _).closed (nonpos_iff_eq_zero.1 (ENNReal.le_of_forall_pos_le_add fun ε o _ => ?_)) (RIdeal.mul_mem_smul (T.act a) m)
  obtain ⟨b, k, w⟩ := exists_pure F p (lt_add_of_pos_right s' (NNReal.coe_pos.2 o)) T.frame
  calc _ ≤ SRk (T.act a • T.order s') (T.act a • img (T.act b)) := Gauge.anti_right _ (by simpa using act_mem T (a := a * b) (le_v_mul l w.le))
    _ ≤ SRk (T.order s') (T.order (s' + ε)) := (Gauge.smul_le ..).trans (Gauge.anti_right _ (T.order_le_img k (w.mono p le_rfl)))
    _ = _ := by simp [T.rk_order p]

theorem exists_order_eq (s) : ∃ f m, Lies (range (T.frames 0)) f ∧ img f = T.order s ∧ f ∣ X ^ m := by
  obtain ⟨b, k, w⟩ := exists_pure F (le_max_right s 0) (lt_add_one _) T.frame
  obtain ⟨n, d⟩ := T.act_dvd_X_pow k (within_of_dvd dvd_rfl w)
  have m := RIdeal.mem_of_dvd (act_mem T (le_v_of_le w.le (le_max_left ..))) d
  obtain ⟨f, e⟩ := (sat_order T s).exists_img m
  obtain ⟨g, p, l⟩ := T.exists_lies_frames_zero f
  replace e : img (g • f) = T.order s := by rw [← RIdeal.copy_img, e, T.lies_order.fixed p]
  exact ⟨_, n, l, e, mem_img.1 (e ▸ m)⟩

theorem exists_complements : ∃ (u : (Const F)⟦X⟧) (p : ℝ → Const F), Lies (range (T.frames 0)) (u, p) ∧ (∀ s s', p s * p s' = p (min s s')) ∧
    ∀ s ∈ Icc 0 1, ‖p s‖ = s ∧ IsBasisMod C (T.order s) (fun _ : Unit => p s) fun _ => u * C (p s) := by
  obtain ⟨f, n, -, e, d⟩ := T.exists_order_eq 1
  obtain ⟨_, -, -, k⟩ := exists_division (z := ()) d apart_unit
  obtain ⟨u, o, -⟩ := exists_free (A := Const F) (I := T.order 1) (e ▸ k.1) ((rk_top T zero_le_one).trans ENNReal.ofReal_one)
  replace o (s : unitInterval) (f) : ∃ a, f - u * C a ∈ T.order s := (o f).imp fun _ m => T.order_anti s.2.2 m
  choose q i r z using fun s : unitInterval => (sat_order T s).exists_idem (o s)
  obtain ⟨p, c, mul, h⟩ := exists_flag q
    (fun s t l => Eq.symm (by simpa [mul_sub, sub_eq_zero] using (z s _).1 (T.order_anti l ((z t (1 - q t)).2 (by simp [mul_sub, i])))))
    fun s => (ENNReal.ofReal_eq_ofReal_iff (norm_nonneg _) s.2.1).1 ((r s).symm.trans (rk_top T s.2.1))
  have b (s : unitInterval) : IsBasisMod C (T.order s) (fun _ : Unit => p s) fun _ => u * C (p s) := by
    refine ⟨by simp [mul], by simp [mul_assoc, ← map_mul, mul], fun f => ?_, fun r m _ => ?_⟩
    · obtain ⟨a, m⟩ := o s f
      exact ⟨fun _ => a, by simpa [mul_sub, mul_assoc] using add_mem m ((z s (a - p s * a)).2 (by simp [mul_sub, ← mul_assoc, h]))⟩
    · simpa [← mul_assoc, h] using congrArg (p s * ·) ((z s (p s * r ())).1 (by simpa [mul_assoc] using m))
  let π := projIcc (0 : ℝ) 1 zero_le_one
  obtain ⟨g, x, l⟩ := T.exists_lies_frames_zero (u, fun r : ℚ => p (π r))
  refine ⟨g • u, fun s => g • p (π s), l.of fun k e => Prod.ext (congrArg Prod.fst e :) ?_, fun s t => ?_, fun s m => ?_⟩
  · have := (c.comp (continuous_projIcc (h := zero_le_one))).const_smul g
    exact Rat.denseRange_cast.equalizer (this.const_smul k) this (congrArg Prod.snd e)
  · simp only [← smul_mul', mul]; exact congrArg (g • p ·) (Monotone.map_min (f := π) (monotone_projIcc _)).symm
  · simpa [π, projIcc_of_mem _ m, h, T.lies_order.fixed x] using basis_copy (b ⟨s, m⟩) g (by simp)

theorem isKernel_of_surjective {K : RIdeal (𝒪 F)⟦X⟧} (l : Lies (range T.frame) K) (h : ∀ a, a ⫫ T.frame → T.actOver (𝒪.ofConst F) a ∈ RIdeal.stab K)
    {M : Type} [AddCommGroup M] [Module (𝒪 F)ᵐᵒᵖ M] [IsLat (𝒪 F) M] (j : (𝒪 F)⟦X⟧ →+ M) (m : ∀ f a, j (f * C a) = MulOpposite.op a • j f)
    (o : Surjective j) (k : ∀ f, f ∈ K ↔ j f = 0) : T.IsKernel K := ⟨l, h _, exists_basis j m o k⟩

theorem isKernel_orderOver (s) : T.IsKernel (T.orderOver (𝒪.ofConst F) s) := by
  obtain ⟨f, n, -, e, d⟩ := T.exists_order_eq s
  obtain ⟨_, -, -, k⟩ := exists_division (z := ()) d apart_unit
  rw [orderOver, ← e, RIdeal.push_img]
  refine ⟨(T.lies_order (s := s)).of fun g h => by simpa [← e] using congrArg (RIdeal.push (𝒪.ofConst F).series) h, fun {a} h => ?_,
    _, _, _, (k.map_of_dvd (𝒪.ofConst F).toRingHom d).1⟩
  rw [RIdeal.mem_stab_img, actOver_apply, ← map_mul]
  exact map_dvd _ (mem_img.1 (by simpa [e] using T.act_mul_mem_order (s := 0) h a.v_nonneg (e.le (self_mem_img f))))

theorem isKernel_top : T.IsKernel ⊤ := by simpa [orderOver, T.order_of_nonpos] using T.isKernel_orderOver 0

end SeriesSpace
end QuaternionForms
