import Gln.GaussianModel.Foundations.Places.Basic
import Gln.GaussianModel.Foundations.MovingDivisors.RegularDivisors.Convergence
import Gln.GaussianModel.Foundations.Graphs.Excess

noncomputable section
namespace GaussianFoundations.Rules.Thin
open Lin.Sub Sheaf Places Graphs MeasureTheory Set
open scoped ENNReal

def expNegMul (θ : ℝ) (e : ℝ≥0∞) : ℝ := if e = ∞ then 0 else Real.exp (-(θ * e.toReal))

variable {θ ε C K a r : ℝ}

theorem zero_le_damp (θ e) : 0 ≤ expNegMul θ e := by unfold expNegMul; positivity

theorem damp_le_one_of_pos (h : 0 < θ) (e) : expNegMul θ e ≤ 1 := by
  unfold expNegMul; split
  exacts [zero_le_one, Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))]

theorem integrable_damp_of_pos (h : 0 < θ) (ν : Measure ℝ≥0∞) [IsFiniteMeasure ν] : Integrable (expNegMul θ) ν :=
  .of_mem_Icc 0 1 (Measurable.ite (measurableSet_singleton _) measurable_const (by fun_prop)).aemeasurable
    (.of_forall fun e => ⟨zero_le_damp θ e, damp_le_one_of_pos h e⟩)

theorem integral_damp_le_add_div (h : 0 < θ) {ν : Measure ℝ≥0∞} [IsFiniteMeasure ν] (l : ∀ b ≥ 0, ν.real (Iic (.ofReal b)) ≤ r + C * b) :
    ∫ e, expNegMul θ e ∂ν ≤ r + C / θ := by
  have i := (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1)).const_mul (C / θ)
  rw [(integrable_damp_of_pos h ν).integral_eq_integral_Ioc_meas_le (.of_forall (zero_le_damp θ)) (.of_forall (damp_le_one_of_pos h))]
  refine (integral_mono_of_nonneg (.of_forall fun _ => measureReal_nonneg) ((intervalIntegrable_const (c := r)).sub i).1
    (ae_restrict_of_forall_mem measurableSet_Ioc fun u m => ?_)).trans_eq ?_
  · have p : 0 ≤ -Real.log u / θ := div_nonneg (neg_nonneg.2 (Real.log_nonpos m.1.le m.2)) h.le
    refine (measureReal_mono fun e (d : u ≤ expNegMul θ e) => ?_).trans ((l _ p).trans_eq (by ring))
    unfold expNegMul at d; split_ifs at d with n
    · exact absurd m.1 d.not_gt
    · rw [mem_Iic, ENNReal.le_ofReal_iff_toReal_le n p, le_div_iff₀ h]; linarith [(Real.log_le_iff_le_exp m.1).2 d]
  · rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_sub intervalIntegrable_const i]; simp

variable {L : Lin} [World L] [Sheaves L] [Places L] {ι : Type} [Finite ι] {F F' G G' : L.Sheaf ι} {I : L.Sheaf Unit} {B Y : L.Sub Unit}
  {v : L.Place} {S : Set Site}

def rise (F G : L.Sheaf ι) (v : L.Place) (a : ℝ) : ℝ := lenTo (F ⊔ G) v a - lenTo G v a

theorem rise_of_le (h : F ≤ G) : rise F G v a = 0 := by simp [rise, h]

theorem rise_sup (F F' G : L.Sheaf ι) (v a) : rise (F ⊔ F') G v a = rise F (F' ⊔ G) v a + rise F' G v a := by simp [rise, sup_assoc]

theorem rise_mono (h : F ≤ F') (h' : G' ≤ G) : rise F G v a ≤ rise F' G' v a := by
  have := lenTo_sup_sub_le h' F' v a
  rw [sup_comm G, sup_comm G'] at this
  unfold rise; linarith [lenTo_mono (sup_le_sup_right h G) v (le_refl a)]

theorem integrable_lower (F : L.Sheaf ι) (v a) (ν : Measure ℝ≥0∞) [IsFiniteMeasure ν] :
    Integrable (fun e => lenTo F v (ENNReal.ofReal a - e).toReal) ν :=
  .of_mem_Icc 0 _ (by fun_prop) (.of_forall fun _ =>
    ⟨lenTo_nonneg .., monotone_lenTo F v (ENNReal.toReal_mono ENNReal.ofReal_ne_top tsub_le_self)⟩)

theorem lenTo_smul (h : Sheaf.Apart I F) (p : 0 ≤ a) : lenTo (I • F) v a = ∫ e, lenTo F v (ENNReal.ofReal a - e).toReal ∂law I v := by
  rw [← ENNReal.ofReal_eq_ofReal_iff (by simp) (integral_nonneg fun _ => by simp), ofReal_lenTo _ _ p, law_smul h,
    Measure.lintegral_conv (by fun_prop), ofReal_integral_eq_lintegral_ofReal (integrable_lower ..) (.of_forall fun _ => by simp)]
  refine lintegral_congr fun e => ?_
  rw [ofReal_lenTo _ _ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (by simp)]
  simp only [tsub_add_eq_tsub_tsub]

theorem rise_sheaf_smul (o : On S Y) (b : Bdl Y) (hF : Lies Sᶜ F) (hG : Lies Sᶜ G) (v a) : rise (sheaf Y • F) G v a = rk Y * rise F G v a := by
  have A {F : L.Sheaf ι} (h : Lies Sᶜ F) := Lies.apart_compl (lies_sheaf o) h
  have s := (Lies _).sup hF hG
  have e : sheaf Y • F ⊔ G = G ⊔ (F ⊔ G) ⊓ (sheaf Y).pow ι := by
    rw [← sheaf_smul (A s), (A hF).smul_sup (A hG)]; have := smul_le_self (sheaf Y) G; order
  simp only [rise, lenTo, ← integral_sub (integrableOn_sub_tail ..) (integrableOn_sub_tail ..), ← integral_const_mul]
  congr 1; ext x
  rw [e, tail_sup_inf (lies_sheaf o) hG s le_sup_right, tail_sheaf, sheafCorank_unit, sat_sheaf b]; ring

def Within (v : L.Place) (θ K : ℝ) (F G : L.Sheaf ι) : Prop := ∀ a ≥ 0, rise F G v a ≤ K * (a * Real.exp (θ * a))

def cost (v : L.Place) (θ : ℝ) (B Y : L.Sub Unit) : ℝ := ∫ e, expNegMul θ e ∂law (sheaf B ⊔ sheaf Y) v - rk Y

theorem law_Iic (b : Bdl B) (b' : Bdl Y) (a) : (law (sheaf B ⊔ sheaf Y) v).real (Iic (.ofReal a)) = rk Y + excessAtDepth B Y v a := by
  rw [← compl_Ioi, measureReal_compl measurableSet_Ioi, excAt_eq b b', law_real_univ, tail]; ring

theorem cost_weightedExcess_le (b : Bdl B) (b' : Bdl Y) (h : 0 < θ) (l : ∀ a ≥ 0, excessAtDepth B Y v a ≤ ε + C * a) : cost v θ B Y ≤ ε + C / θ := by
  have := integral_damp_le_add_div (r := rk Y + ε) (C := C) h fun a p => (law_Iic (v := v) b b' a).trans_le (by linarith [l a p])
  unfold cost; linarith

theorem Within.letter (w : Within v θ K F G) (hθ : 0 < θ) (hK : 0 ≤ K) (o : On S B) (o' : On S Y) (b : Bdl B) (b' : Bdl Y) (hF : Lies Sᶜ F)
    (hG : Lies Sᶜ G) : Within v θ (cost v θ B Y * K) (sheaf B • F) (sheaf Y • F ⊔ G) := by
  intro a p
  have e := rise_sup (sheaf B • F) (sheaf Y • F) G v a
  rw [rise_sheaf_smul o' b' hF hG, ← (Lies.apart_compl (lies_sheaf o) hF).sup_smul (Lies.apart_compl (lies_sheaf o') hF)] at e
  have A {F : L.Sheaf ι} (h : Lies Sᶜ F) := Lies.apart_compl ((Lies _).sup (lies_sheaf o) (lies_sheaf o')) h
  have atom := law_Iic (v := v) b b' 0
  unfold cost
  generalize sheaf B ⊔ sheaf Y = I at *
  let f (e : ℝ≥0∞) := rise F G v (ENNReal.ofReal a - e).toReal
  have i : Integrable f (law I v) := (integrable_lower ..).sub (integrable_lower ..)
  have j := (integrable_damp_of_pos hθ (law I v)).const_mul (K * (a * Real.exp (θ * a)))
  have conv : rise (I • F) G v a ≤ ∫ e, f e ∂law I v := (rise_mono le_rfl (smul_le_self I G)).trans_eq <| by
    rw [rise, ← (A hF).smul_sup (A hG), lenTo_smul (A hG) p, lenTo_smul (A ((Lies _).sup hF hG)) p]
    exact (integral_sub (integrable_lower ..) (integrable_lower ..)).symm
  have le e : 0 ≤ K * (a * Real.exp (θ * a)) * expNegMul θ e - f e := by
    refine sub_nonneg.2 ((w _ ENNReal.toReal_nonneg).trans ?_)
    obtain l | l := le_total (ENNReal.ofReal a) e
    · have := zero_le_damp θ e
      simp only [tsub_eq_zero_of_le l, ENNReal.toReal_zero, zero_mul, mul_zero]; positivity
    rw [expNegMul, if_neg (ne_top_of_le_ne_top (by simp) l), ENNReal.toReal_sub_of_le l (by simp), ENNReal.toReal_ofReal p, mul_assoc, mul_assoc,
      ← Real.exp_add]
    gcongr <;> linarith [e.toReal_nonneg]
  have := mul_meas_ge_le_integral_of_nonneg (.of_forall le) (j.sub i) (K * (a * Real.exp (θ * a)) * expNegMul θ 0 - f 0)
  replace := (mul_le_mul_of_nonneg_left (((le_add_of_nonneg_right (excAt_nonneg ..)).trans atom.ge).trans
    (measureReal_mono fun e m => by obtain rfl : e = 0 := (by simpa using m); exact le_refl (α := ℝ) _)) (le 0)).trans this
  rw [integral_sub j i, integral_const_mul, show expNegMul θ 0 = 1 by simp [expNegMul], show f 0 = rise F G v a by simp [f, p]] at this
  linarith

end GaussianFoundations.Rules.Thin
