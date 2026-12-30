import Gln.Reciprocity.FontaineMazur.Ground.Slope.Tensor
import Gln.Reciprocity.FontaineMazur.Ground.Slope.Integral
import Gln.ForMathlib.ValuedLattice.RealFiltration.Inner

noncomputable section

open Set Filter Topology MetricLattice

namespace FontaineMazurTheory

open Bundle
open scoped RealInnerProductSpace

variable {Λ : DepthSpace} {E F P : Bundle Λ} [E.IsNeutral] {Y Z : E.Lat} {S : E.Sub} {δ : Λ} {a : ℝ}

namespace Bundle.Lat

theorem slopesLE_of_le (h : Y ≤ δ +ᵥ E.o) : SlopesLE Y.deg ⊥ ⊤ (size δ) :=
  ⟨bot_le, .bot, .top, fun hX p _ => by
    simp only [Lat.deg, Sub.deg_bot]
    linarith [vol_sub_le_of_le_vadd h p, IsNeutral.deg_nonpos hX]⟩

theorem slopesGE_of_ge (h : δ +ᵥ E.o ≤ Y) : SlopesGE Y.deg ⊥ ⊤ (size δ) :=
  ⟨bot_le, .bot, .top, fun hX _ q => by
    simp only [Lat.deg, IsNeutral.deg_top]
    linarith [le_vol_sub_of_vadd_le h q, IsNeutral.deg_nonpos hX]⟩

theorem integrable_harderNarasimhanStep (Y : E.Lat) :
    MeasureTheory.Integrable fun a => a * layerCakeIntegrand val (harderNarasimhanStep Y.deg ⊥ ⊤) a := by
  obtain ⟨δ, h⟩ := Y.exists_boundedBy
  refine antitone_harderNarasimhanStep.integrable_mul_of_abs_le (MeasureTheory.integrable_zero ..) (eventually_sup.2 ⟨?_, ?_⟩)
  · filter_upwards [eventually_le_atBot 0, eventually_le_atBot (size (-δ))] with a p q
    simp [layerCakeIntegrand, p, (slopesGE_of_ge h.ge).harderNarasimhanStep_eq q]
  · filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop (size δ)] with a p q
    simp [layerCakeIntegrand, p.not_ge, (slopesLE_of_le h.le).harderNarasimhanStep_eq q]

def hn (Y : E.Lat) : RealFiltration E.Sub :=
  ⟨harderNarasimhanStep Y.deg ⊥ ⊤, antitone_harderNarasimhanStep, fun a => (iInf_harderNarasimhanStep _ .bot_top a).le, Y.integrable_harderNarasimhanStep⟩

theorem step_harderNarasimhan (Y : E.Lat) (a : ℝ) : Y.hn.step a = harderNarasimhanStep Y.deg ⊥ ⊤ a := rfl

theorem finDeg_step_harderNarasimhan (Y : E.Lat) (a : ℝ) : (Y.hn.step a).FinDeg := finDeg_harderNarasimhanStep

macro_rules | `(tactic| fin_deg) => `(tactic| with_reducible exact finDeg_step_harderNarasimhan _ _)

theorem slopesGE_step_harderNarasimhan (Y : E.Lat) (a : ℝ) : SlopesGE Y.deg ⊥ (Y.hn.step a) a := slopesGE_harderNarasimhanStep _ .bot_top a

theorem slopesLE_step_harderNarasimhan (Y : E.Lat) (a : ℝ) : SlopesLE Y.deg (Y.hn.step a) ⊤ a := slopesLE_harderNarasimhanStep _ .bot_top a

theorem le_step_harderNarasimhan (h : SlopesGE Y.deg ⊥ S a) : S ≤ Y.hn.step a := h.le_harderNarasimhanStep le_top

theorem harderNarasimhan_mono (h : Y ≤ Z) : Y.hn ≤ Z.hn := RealFiltration.le_def.2 fun a => by
  simpa only [add_zero, step_harderNarasimhan] using (Morphism.of_lat_le h ⊤ ⊥).harderNarasimhanStep_le .bot_top le_rfl le_rfl a

theorem harderNarasimhan_vadd (δ : Λ) (Y : E.Lat) : (δ +ᵥ Y).hn = Y.hn.translate (size δ) :=
  RealFiltration.ext fun _ => harderNarasimhanStep_shift (vadd_deg δ Y)

theorem harderNarasimhan_le_const (h : Y ≤ δ +ᵥ E.o) : Y.hn ≤ .const (size δ) :=
  RealFiltration.le_const_iff.2 fun _ => (slopesLE_of_le h).harderNarasimhanStep_eq

theorem const_le_harderNarasimhan (h : δ +ᵥ E.o ≤ Y) : .const (size δ) ≤ Y.hn :=
  RealFiltration.const_le_iff.2 fun _ => (slopesGE_of_ge h).harderNarasimhanStep_eq

@[simp] theorem harderNarasimhan_o_eq_zero : E.o.hn = 0 := by
  rw [(harderNarasimhan_le_const (zero_vadd Λ E.o).ge).antisymm (const_le_harderNarasimhan (zero_vadd Λ E.o).le), size_zero,
    RealFiltration.const_zero]

theorem BoundedBy.isBounded_harderNarasimhan (h : Y.BoundedBy δ) : Y.hn.IsBounded (size δ) :=
  ⟨size_neg δ ▸ const_le_harderNarasimhan h.ge, harderNarasimhan_le_const h.le⟩

theorem BoundedBy.slopesGE_step_harderNarasimhan_of_boundedBy (h : Y.BoundedBy δ) (a : ℝ) :
    SlopesGE Sub.deg ⊥ (Y.hn.step a) (-(2 * size δ)) := by
  have : SlopesGE Y.deg ⊥ (Y.hn.step a) (size (-δ)) := by
    obtain le | le := le_total a (size (-δ))
    · rw [step_harderNarasimhan, (slopesGE_of_ge h.ge).harderNarasimhanStep_eq le]; exact slopesGE_of_ge h.ge
    · exact (Y.slopesGE_step_harderNarasimhan a).mono le
  refine ⟨bot_le, .bot, this.3, fun hX p q => ?_⟩
  have := this.bound hX p q
  simp only [Lat.deg, size_neg] at this
  linarith [vol_sub_le_of_le_vadd h.le q]

theorem BoundedBy.slopesLE_step_harderNarasimhan_of_boundedBy (h : Y.BoundedBy δ) (a : ℝ) :
    SlopesLE Sub.deg (Y.hn.step a) ⊤ (2 * size δ) := by
  have : SlopesLE Y.deg (Y.hn.step a) ⊤ (size δ) := by
    obtain lt | le := lt_or_ge (size δ) a
    · rw [step_harderNarasimhan, (slopesLE_of_le h.le).harderNarasimhanStep_eq lt]; exact slopesLE_of_le h.le
    · exact (Y.slopesLE_step_harderNarasimhan a).mono le
  refine ⟨le_top, this.2, .top, fun hX p q => ?_⟩
  have := this.bound hX p q
  have ge := le_vol_sub_of_vadd_le h.ge p
  simp only [Lat.deg, size_neg] at this ge
  linarith

theorem BoundedBy.degGE_step_harderNarasimhan (h : Y.BoundedBy δ) (a : ℝ) : (Y.hn.step a).DegGE (-(size δ * E.dim)) := by
  have := (h.slopesLE_step_harderNarasimhan_of_boundedBy a).deg_le
  rw [IsNeutral.deg_top, Bundle.val_top] at this
  exact ⟨by fin_deg, by linarith [(h.slopesGE_step_harderNarasimhan_of_boundedBy a).degGE.2]⟩

open MeasureTheory RealFiltration in
theorem inner_harderNarasimhan_eq (Y : E.Lat) (h : S.FinDeg) (t : ℝ) :
    ⟪RealFiltration.indicator S, Y.hn⟫ = t * val S + slopeExcess Y.deg ⊥ ⊤ t -
      (∫ s in Ioi t, relVal (harderNarasimhanStep Y.deg ⊥ ⊤ s) S) - ∫ s in Iic t, relVal S (harderNarasimhanStep Y.deg ⊥ ⊤ s) := by
  have e := inner_translate (.indicator S) Y.hn (-t)
  have int := (integrable_layerCakeIntegrand_val_inf (Y.hn.translate (-t)) S).comp_sub_right t
  rw [inner_indicator_eq_lovasz_val_inf, lovasz, ← integral_sub_right_eq_self _ t, mean_indicator,
    ← intervalIntegral.integral_Iic_add_Ioi (b := t) int.integrableOn int.integrableOn,
    setIntegral_congr_fun (g := fun s => -relVal S (harderNarasimhanStep Y.deg ⊥ ⊤ s)) measurableSet_Iic,
    setIntegral_congr_fun (g := fun s => val (harderNarasimhanStep Y.deg ⊥ ⊤ s) - val (⊥ : E.Sub) - relVal (harderNarasimhanStep Y.deg ⊥ ⊤ s) S)
      measurableSet_Ioi, integral_neg, integral_sub (integrableOn_val_harderNarasimhanStep_sub _ .bot_top t)
      (integral_relVal_harderNarasimhanStep_left _ .bot_top h bot_le t).1, ← slopeExcess_eq_integral _ .bot_top] at e
  · linarith
  · intro s (hs : t < s)
    simp [layerCakeIntegrand, step_translate, step_harderNarasimhan, hs.not_ge, relVal, inf_comm]
  · intro s (hs : s ≤ t)
    simp [layerCakeIntegrand, step_translate, step_harderNarasimhan, hs, relVal]

theorem deg_le_inner_harderNarasimhan (Y : E.Lat) (h : S.FinDeg) : Y.deg S ≤ ⟪RealFiltration.indicator S, Y.hn⟫ := by
  linarith [Y.inner_harderNarasimhan_eq h 0, deg_add_integral_le Y.deg .bot_top h bot_le le_top 0, Y.deg_bot]

theorem deg_step_harderNarasimhan (Y : E.Lat) (a : ℝ) :
    Y.deg (Y.hn.step a) = ⟪RealFiltration.indicator (Y.hn.step a), Y.hn⟫ := by
  rw [Y.inner_harderNarasimhan_eq (by fin_deg) a, step_harderNarasimhan, slopeExcess_eq_harderNarasimhanStep _ .bot_top,
    MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero, MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero]
  · simp
  · exact fun _ h => relVal_eq_zero_iff.2 (antitone_harderNarasimhanStep h)
  · exact fun _ h => relVal_eq_zero_iff.2 (antitone_harderNarasimhanStep (le_of_lt h))

@[simp] theorem mean_harderNarasimhan (Y : E.Lat) : Y.hn.mean = val Y := by
  obtain ⟨δ, h⟩ := Y.exists_boundedBy
  simpa [h.isBounded_harderNarasimhan.top _ le_rfl, RealFiltration.inner_indicator_top, deg_top] using (Y.deg_step_harderNarasimhan (-size δ)).symm

theorem relVal_harderNarasimhan_le (Y Z : E.Lat) : relVal Y.hn Z.hn ≤ relVal Y Z := by
  refine (relVal_mono le_rfl (harderNarasimhan_mono (inf_le_right : Y ⊓ Z ≤ Z))).trans_eq ?_
  rw [relVal_of_ge (harderNarasimhan_mono inf_le_left)]
  simp only [RealFiltration.val_eq_mean, mean_harderNarasimhan, relVal]

end Bundle.Lat

variable [F.IsNeutral]

theorem Embedding.step_harderNarasimhan_lat (e : Embedding E F) (Y : E.Lat) (a : ℝ) :
    (e.lat Y).hn.step a = e.sub (Y.hn.step a) := by
  simpa only [Lat.step_harderNarasimhan, BotHomClass.map_bot, TopHomClass.map_top] using e.harderNarasimhanStep_sub Y.deg .bot_top a

theorem Tensor.step_harderNarasimhan_lat_mem_uIcc [P.IsNeutral] (t : Tensor E F P) (Y : E.Lat) (Z : F.Lat) (a b : ℝ) :
    (t.lat Y Z).hn.step (a + b) ∈ uIcc (t.left (Y.hn.step a)) (t.right (Z.hn.step b)) :=
  ⟨by simpa [Lat.step_harderNarasimhan] using t.le_harderNarasimhanStep Y.deg Z.deg .bot_top .bot_top a b,
    by simpa [Lat.step_harderNarasimhan] using t.harderNarasimhanStep_le Y.deg Z.deg .bot_top .bot_top a b⟩

end FontaineMazurTheory
