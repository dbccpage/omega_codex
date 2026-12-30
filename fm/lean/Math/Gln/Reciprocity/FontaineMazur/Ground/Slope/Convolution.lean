import Gln.Reciprocity.FontaineMazur.Ground.Slope.Tensor
import Gln.Reciprocity.FontaineMazur.Ground.Product.WeightLaw.Staircase
import Gln.Reciprocity.FontaineMazur.Ground.Slope.SlopeLaw

noncomputable section

open Set Filter Topology MetricLattice

namespace FontaineMazurTheory

open Bundle
open MeasureTheory

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

namespace Staircase

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
theorem conv_real_Ici (c : ℝ) : (μ.conv ν).real (Ici c) = (μ.prod ν).real {p | c ≤ p.1 + p.2} :=
  map_measureReal_apply (by fun_prop) measurableSet_Ici

variable {N : Type*} [Lattice N] [MetricLattice N] {s r : ℝ → N} {U W : N} {v c : ℝ} (hr : Antitone r)
  (prod : ∀ a b, val (s a ⊓ r b) = v + μ.real (Ici a) * ν.real (Ici b))
include hr prod

theorem conv_le_val (hs : Antitone s) (le : ∀ b, s (c - b) ⊓ r b ≤ W) : v + (μ.conv ν).real (Ici c) ≤ val W := by
  have meas : MeasurableSet {p : ℝ × ℝ | c ≤ p.1 + p.2} := measurableSet_le (by fun_prop) (by fun_prop)
  have e : (μ.conv ν).real (Ici c) = ∫ b, μ.real (Ici (c - b)) ∂ν := by
    rw [conv_real_Ici, Measure.real, Measure.prod_apply_symm meas,
      ← integral_toReal (measurable_measure_prodMk_right meas).aemeasurable (.of_forall fun _ => measure_lt_top _ _)]
    exact integral_congr_ae (.of_forall fun b => congrArg μ.real (by ext a; simp))
  rw [e]
  exact le_val (s := fun b => s (c - b)) (C := μ.real univ) (fun _ _ h => hs (sub_le_sub_left h c)) hr
    (fun _ _ h => measureReal_mono (Ici_subset_Ici.2 (sub_le_sub_left h c)))
    (fun _ => ⟨measureReal_nonneg, measureReal_mono (subset_univ _)⟩) (fun _ _ => prod _ _) le

theorem val_le_conv (top : Tendsto (fun b => val (r b)) atTop (𝓝 v)) (bot : Tendsto r atBot (𝓝 U)) (hU : W ≤ U)
    (le : ∀ b, W ≤ s (c - b) ⊔ r b) : val W ≤ v + (μ.conv ν).real (Ici c) := by
  suffices key : ∀ ε > 0, val W ≤ v + (μ.conv ν).real (Ici (c - ε)) by
    have lim := tendsto_measure_biInter_gt (μ := μ.conv ν) (s := fun ε : ℝ => Ici (c - ε)) (a := 0)
      (fun _ _ => nullMeasurableSet_Ici) (fun _ _ _ h => Ici_subset_Ici.2 (sub_le_sub_left h c))
      ⟨1, one_pos, measure_ne_top _ _⟩
    have e : ⋂ ε > (0 : ℝ), Ici (c - ε) = Ici c := by
      ext a; simpa using (le_iff_forall_pos_le_add (a := c) (b := a)).symm
    rw [e] at lim
    exact ge_of_tendsto (((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp lim).const_add v)
      (eventually_nhdsWithin_of_forall key)
  intro ε pos
  let K (b : ℝ) : Set (ℝ × ℝ) := {p | c - ε ≤ p.1 + p.2 ∧ b ≤ p.2}
  have step (b) : val (W ⊓ r b) - (μ.prod ν).real (K b) ≤ val (W ⊓ r (b + ε)) - (μ.prod ν).real (K (b + ε)) := by
    have hb : b ≤ b + ε := by linarith
    have h₁ : W ⊓ r b ≤ r (b + ε) ⊔ s (c - (b + ε)) ⊓ r b := by
      rw [← sup_inf_assoc_of_le _ (hr hb), sup_comm]; exact inf_le_inf_right _ (le _)
    have h₂ := relVal_mono h₁ (le_refl (r (b + ε)))
    rw [sup_comm, relVal_sup_eq_of_le le_rfl, relVal, relVal, inf_assoc, inf_assoc, inf_of_le_right (hr hb), prod, prod] at h₂
    have h₃ : (μ.prod ν).real (K (b + ε) ∪ Ici (c - (b + ε)) ×ˢ (Ici b \ Ici (b + ε))) ≤ (μ.prod ν).real (K b) :=
      measureReal_mono (union_subset (fun p hp => ⟨hp.1, hb.trans hp.2⟩)
        fun p hp => ⟨by linarith [mem_Ici.1 hp.1, mem_Ici.1 hp.2.1], hp.2.1⟩)
    rw [measureReal_union (disjoint_left.2 fun p h h' => h'.2.2 h.2)
      (measurableSet_Ici.prod (measurableSet_Ici.diff measurableSet_Ici)), measureReal_prod_prod,
      measureReal_diff (Ici_subset_Ici.2 hb) measurableSet_Ici] at h₃
    linarith
  have all (b) : val (W ⊓ r b) - (μ.prod ν).real (K b) ≤ v := by
    refine ge_of_tendsto' (top.comp (tendsto_atTop_add_const_left _ b
      (tendsto_natCast_atTop_atTop.atTop_mul_const pos))) fun n => ?_
    induction n generalizing b with
    | zero => simpa using (sub_le_self _ (measureReal_nonneg (μ := μ.prod ν) (s := K b))).trans (val_mono (inf_le_right (a := W) (b := r b)))
    | succ n ih => exact (step b).trans ((ih _).trans_eq (by simp only [Function.comp]; congr 2; push_cast; ring))
  have lim := ((lipschitzWith_val_inf W).continuous.tendsto _).comp bot
  rw [inf_of_le_left hU] at lim
  refine le_of_tendsto' lim fun b => ?_
  rw [conv_real_Ici, Function.comp]
  linarith [all b, measureReal_mono (μ := μ.prod ν) (s₁ := K b) (s₂ := {p | c - ε ≤ p.1 + p.2}) fun _ h => h.1]

end Staircase

namespace Tensor

variable {Λ : DepthSpace} {E F P : Bundle Λ} {h : P.Sub → ℝ} {S' S : E.Sub} {T' T : F.Sub} (t : Tensor E F P)
  (f : E.Sub → ℝ) (g : F.Sub → ℝ) [t.Degrees f g h]

theorem val_harderNarasimhanStep_eq_conv (hS : FinLE S' S) (hT : FinLE T' T)
    (hμ : ∀ a, μ.real (Ici a) = val (harderNarasimhanStep f S' S a) - val S')
    (hν : ∀ b, ν.real (Ici b) = val (harderNarasimhanStep g T' T b) - val T') (c : ℝ) :
    val (harderNarasimhanStep h (t.left S' ⊓ t.right T ⊔ t.left S ⊓ t.right T') (t.left S ⊓ t.right T) c) =
      val (t.left S' ⊓ t.right T ⊔ t.left S ⊓ t.right T') + (μ.conv ν).real (Ici c) := by
  obtain ⟨_, _, _⟩ := t.isDegree f g
  let s (a) := t.left (harderNarasimhanStep f S' S a) ⊓ t.right T ⊔ t.left S ⊓ t.right T'
  let r (b) := t.left S' ⊓ t.right T ⊔ t.left S ⊓ t.right (harderNarasimhanStep g T' T b)
  have A (a) := (slopesLE_harderNarasimhanStep f hS a).finLE
  have B (b) := (slopesLE_harderNarasimhanStep g hT b).finLE
  have lS (a) : t.left S' ⊓ t.right T ≤ t.left (harderNarasimhanStep f S' S a) ⊓ t.right T :=
    inf_le_inf_right _ (t.left_mono (FontaineMazurTheory.le_harderNarasimhanStep hS))
  have lT (b) : t.left S ⊓ t.right T' ≤ t.left S ⊓ t.right (harderNarasimhanStep g T' T b) :=
    inf_le_inf_left _ (t.right_mono (FontaineMazurTheory.le_harderNarasimhanStep hT))
  have hs : Antitone s := fun _ _ le => sup_le_sup_right (inf_le_inf_right _ (t.left_mono (antitone_harderNarasimhanStep le))) _
  have hr : Antitone r := fun _ _ le => sup_le_sup_left (inf_le_inf_left _ (t.right_mono (antitone_harderNarasimhanStep le))) _
  have sup (a b) : s a ⊔ r b = t.left (harderNarasimhanStep f S' S a) ⊓ t.right T ⊔ t.left S ⊓ t.right (harderNarasimhanStep g T' T b) := by
    rw [sup_sup_sup_comm, sup_of_le_left (lS a), sup_of_le_right (lT b)]
  have prod (a b) : val (s a ⊓ r b) =
      val (t.left S' ⊓ t.right T ⊔ t.left S ⊓ t.right T') + μ.real (Ici a) * ν.real (Ici b) := by
    have := val_sup_add_val_inf (s a) (r b)
    rw [sup] at this
    rw [hμ, hν]
    linarith [t.val_sub_of_finLE hS hT, t.val_sub_of_finLE (A a) hT, t.val_sub_of_finLE hS (B b),
      t.val_sub_of_finLE (A a) (B b)]
  have cont : Continuous fun U => t.left S' ⊓ t.right T ⊔ t.left S ⊓ t.right U :=
    continuous_const.sup (continuous_const.inf t.continuous_right)
  refine le_antisymm (Staircase.val_le_conv hr prod (((continuous_val.comp cont).tendsto _).comp (tendsto_harderNarasimhanStep_atTop g hT))
    ((cont.tendsto _).comp (tendsto_harderNarasimhanStep_atBot g hT)) (FontaineMazurTheory.harderNarasimhanStep_le.trans le_sup_right) fun b => ?_)
    (Staircase.conv_le_val hr prod hs fun b => ?_)
  · simpa only [sup, sub_add_cancel] using t.harderNarasimhanStep_le f g hS hT (c - b) b
  · have low := sup_le_iff.1 (FontaineMazurTheory.le_harderNarasimhanStep (f := h) (t := c) (t.finLE hS hT))
    have mid := t.le_harderNarasimhanStep f g hS hT (c - b) b
    rw [sub_add_cancel] at mid
    dsimp only [s, r]
    rw [sup_comm, sup_inf_assoc_of_le _ ((lT b).trans le_sup_right), inf_comm _ (_ ⊔ _), sup_inf_assoc_of_le _ (lS _)]
    exact sup_le low.2 (sup_le low.1 (le_trans (le_inf (inf_le_right.trans inf_le_left) (inf_le_left.trans inf_le_right)) mid))

theorem slopeLaw_eq_conv (hS : FinLE S' S) (hT : FinLE T' T) :
    slopeLaw h (t.left S' ⊓ t.right T ⊔ t.left S ⊓ t.right T') (t.left S ⊓ t.right T) =
      (slopeLaw f S' S).conv (slopeLaw g T' T) := by
  obtain ⟨_, _, _⟩ := t.isDegree f g
  refine slopeLaw_eq h (t.finLE hS hT) fun c => ?_
  rw [t.val_harderNarasimhanStep_eq_conv f g hS hT (slopeLaw_real_Ici f hS) (slopeLaw_real_Ici g hT), add_sub_cancel_left,
    ofReal_measureReal]

theorem lintegral_exp_slopeLaw (hS : FinLE S' S) (hT : FinLE T' T) (θ : ℝ) :
    ∫⁻ x, .ofReal (Real.exp (θ * x))
        ∂slopeLaw h (t.left S' ⊓ t.right T ⊔ t.left S ⊓ t.right T') (t.left S ⊓ t.right T) =
      (∫⁻ x, .ofReal (Real.exp (θ * x)) ∂slopeLaw f S' S) * ∫⁻ x, .ofReal (Real.exp (θ * x)) ∂slopeLaw g T' T := by
  rw [t.slopeLaw_eq_conv f g hS hT, Measure.lintegral_conv (by fun_prop),
    ← lintegral_lintegral_mul (by fun_prop) (by fun_prop)]
  simp only [mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]

theorem integral_exp_slopeLaw (hS : FinLE S' S) (hT : FinLE T' T) (θ : ℝ) :
    ∫ x, Real.exp (θ * x) ∂slopeLaw h (t.left S' ⊓ t.right T ⊔ t.left S ⊓ t.right T') (t.left S ⊓ t.right T) =
      (∫ x, Real.exp (θ * x) ∂slopeLaw f S' S) * ∫ x, Real.exp (θ * x) ∂slopeLaw g T' T := by
  have e (ρ : Measure ℝ) := integral_eq_lintegral_of_nonneg_ae (μ := ρ) (f := fun x => Real.exp (θ * x))
    (.of_forall fun _ => Real.exp_nonneg _) (by fun_prop)
  rw [e, e, e, t.lintegral_exp_slopeLaw f g hS hT, ENNReal.toReal_mul]

theorem slopeLaw_left [F.IsNeutral] [t.Degrees f Sub.deg h] (hS : FinLE S' S) :
    slopeLaw h (t.left S') (t.left S) = ENNReal.ofReal F.dim • slopeLaw f S' S := by
  obtain ⟨_, -, _⟩ := t.isDegree f Sub.deg
  refine slopeLaw_eq h ⟨t.left_mono hS.le, by fin_deg, by fin_deg⟩ fun a => ?_
  rw [t.harderNarasimhanStep_left f hS, t.val_left, t.val_left, ← sub_mul, mul_comm, ENNReal.ofReal_mul F.dim_nonneg,
    ← slopeLaw_Ici f hS]
  rfl

theorem slopeLaw_right [E.IsNeutral] [t.Degrees Sub.deg g h] (hT : FinLE T' T) :
    slopeLaw h (t.right T') (t.right T) = ENNReal.ofReal E.dim • slopeLaw g T' T :=
  have := t.degrees_swap Sub.deg g
  t.swap.slopeLaw_left g hT

end Tensor

theorem Embedding.slopeLaw_sub {Λ : DepthSpace} {E F : Bundle Λ} {g : F.Sub → ℝ} {S' S : E.Sub} (e : Embedding E F)
    (f : E.Sub → ℝ) [e.Degrees f g] (hS : FinLE S' S) : slopeLaw g (e.sub S') (e.sub S) = slopeLaw f S' S := by
  obtain ⟨_, _⟩ := e.isDegree f
  exact slopeLaw_eq g (e.finLE hS) fun a => by rw [e.harderNarasimhanStep_sub f hS, e.val_sub, e.val_sub, slopeLaw_Ici f hS]

end FontaineMazurTheory
