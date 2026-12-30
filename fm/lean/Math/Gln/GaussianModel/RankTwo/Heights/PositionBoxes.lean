import Gln.GaussianModel.RankTwo.Heights.LegCubes

noncomputable section
namespace RankTwoForms.Heights
open Filter Topology MeasureTheory Set Metric

variable {a : ℝ} {I : Type*} {l : Filter I} {y : I → LogLeg}

theorem tendsto_toLogPosition₂ (h : Tendsto (y · |>.1) l atTop) : Tendsto (fun n => posn (y n)) l Posn.atTop := Posn.tendsto_atTop.2 h

def corner (a : ℝ) : Posn := principalPosition (0, fun _ => a / 2)

@[simp] theorem corner_fst : (corner a).1 = 0 := rfl

@[simp] theorem principalPosition_cls (u) : (principalPosition u).2.2 = 0 := map_zero rayClass
@[simp] theorem corner_cls : (corner a).2.2 = 0 := principalPosition_cls _

theorem principalPosition_apply (u) : principalPosition u = (u.1, fun i => (u.2 i : UnitAddCircle), 0) := Prod.ext rfl (Prod.ext rfl (principalPosition_cls u))

theorem isOpenMap_principalPosition : IsOpenMap principalPosition := by
  rw [funext principalPosition_apply]
  have : IsOpenMap fun x : Fin datum.d → UnitAddCircle => (x, (0 : RayClass)) := fun s o => prod_singleton ▸ o.prod (isOpen_discrete {0})
  exact IsOpenMap.id.prodMap (this.comp (IsOpenMap.piMap (fun _ => QuotientAddGroup.isOpenMap_coe) (.of_forall fun _ => QuotientAddGroup.mk_surjective)))

theorem measurePreserving_positionBox_slab (x : MainLog) (ℓ) (p : 0 < a) (o : a ≤ 1) : MeasurePreserving principalPosition
    ((rayNum : ENNReal)⁻¹ • volume.restrict (Icc x.1 (x.1 + ℓ) ×ˢ closedBall x.2 (a / 2))) (volume.restrict (positionBoxOfClasses (principalPosition x) ℓ a {0})) := by
  have one (c : ℝ) : MeasurePreserving ((↑) : ℝ → UnitAddCircle) (volume.restrict (closedBall c (a / 2))) (volume.restrict (ball (c : UnitAddCircle) (a / 2))) := by
    convert (UnitAddCircle.measurePreserving_mk (c - 1 / 2)).restrict_preimage (measurableSet_ball (x := (c : UnitAddCircle)) (ε := a / 2)) using 1
    rw [Measure.restrict_restrict' measurableSet_Ioc, Real.closedBall_eq_Icc, ← restrict_Ioo_eq_restrict_Icc]
    congr 1; ext x
    have e (m : x ∈ Ioc (c - 1 / 2) (c - 1 / 2 + 1)) : dist (x : UnitAddCircle) c = |x - c| := by
      rw [dist_eq_norm, ← AddCircle.coe_sub, AddCircle.norm_coe_eq_abs_iff _ one_ne_zero]; grind
    simp only [mem_inter_iff, mem_preimage, mem_ball]; grind
  have all := (measurable_prodMk_right (y := (0 : RayClass)) |>.measurePreserving _).comp (measurePreserving_pi _ _ fun i => one (x.2 i))
  convert ((MeasurePreserving.id (volume.restrict (Icc x.1 (x.1 + ℓ)))).prod all).smul_measure (rayNum : ENNReal)⁻¹ using 1
  · exact funext principalPosition_apply
  · rw [closedBall_pi _ (half_pos p).le, Measure.volume_eq_prod, ← Measure.prod_restrict, volume_pi, Measure.restrict_pi_pi]
  · rw [positionBoxOfClasses, ball_pi _ (half_pos p), Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.volume_eq_prod, ← Measure.prod_restrict, volume_pi,
      Measure.restrict_pi_pi, restrict_Ioo_eq_restrict_Icc, Finset.coe_singleton, Measure.restrict_singleton, Measure.prod_smul_right, Measure.prod_smul_right,
      Measure.prod_dirac]
    congr 1; simp [RayClass.volume_eq]

theorem measurePreserving_principalPosition (p : 0 < a) (o : a ≤ 1) :
    MeasurePreserving principalPosition ((rayNum : ENNReal)⁻¹ • volume.restrict (legBox 0 a)) (volume.restrict (positionBoxOfClasses (corner a) a a {0})) := by
  rw [legBox_eq]
  simpa only [closedBall_pi _ (half_pos p).le, Real.closedBall_eq_Icc, sub_self, add_halves, zero_add] using! measurePreserving_positionBox_slab (0, fun _ => a / 2) a p o

theorem boxAt_corner (p : 0 < a) (o : a ≤ 2⁻¹) : boxAt (corner a) (volOf a) = positionBoxOfClasses (corner a) a a {0} := by
  rw [boxAt_eq_positionBox (.inl (by rwa [sideOf_volOf p.le])), sideOf_volOf p.le, positionBox_eq, ite_eq_left o, corner_cls]

theorem integral_principalPosition (p : 0 < a) (o : a ≤ 1) {f : Posn → ℝ} (m : Measurable f) :
    ∫ u in legBox 0 a, f (principalPosition u) = rayNum * ∫ σ in positionBoxOfClasses (corner a) a a {0}, f σ := by
  rw [← (measurePreserving_principalPosition p o).map_eq, integral_map continuous_principalPosition.aemeasurable m.aestronglyMeasurable]; simp

abbrev classBox (ξ : Posn) : Set Posn := positionBoxOfClasses ξ 1 1 {ξ.2.2}

theorem classBox_eq (ξ) : classBox ξ = boxAt ξ 1 ∩ {σ | σ.2.2 = ξ.2.2} := by
  rw [boxAt_eq_positionBox (.inr le_rfl), sideOf_one, positionBox_eq, ite_eq_right (by norm_num)]; ext; simp [mem_positionBoxOfClasses, and_assoc]

theorem integral_classBox_add (f : Posn → ℝ) (ξ t : Posn) : ∫ σ in classBox ξ, f (σ + t) = ∫ σ in classBox (ξ + t), f σ := by
  rw [← (measurePreserving_add_right volume t).setIntegral_preimage_emb (measurableEmbedding_addRight t) f]
  congr 2; ext; simp only [classBox_eq]; simp [add_mem_boxAt]

theorem exists_minorant {D : MainLog → ℝ} (c : Continuous D) (pos : ∀ u, 0 ≤ D u) (ℓ) {ε : ℝ} (e : 0 < ε) : ∃ f : Posn → ℝ, Continuous f ∧ HasCompactSupport f ∧
    (∀ z, f z ≤ D (LogLeg.main z.lift)) ∧ (∀ z ∉ positionBoxOfClasses 0 ℓ 1 {0}, f z = 0) ∧ (∫ u in Icc 0 ℓ ×ˢ closedBall 0 2⁻¹, D u) / rayNum - ε < ∫ z, f z := by
  let g (z : Posn) := min (min z.1 (ℓ - z.1)) (min (2⁻¹ - ‖z.2.1‖) (4⁻¹ - ‖z.2.2‖))
  let f (n : ℕ) (z : Posn) := D (LogLeg.main z.lift) * max 0 (min 1 (n * g z - 1))
  have mem {z} : z ∈ positionBoxOfClasses 0 ℓ 1 {0} ↔ 0 < g z := by by_cases h : z.2.2 = 0 <;> simp [mem_positionBoxOfClasses, g, and_assoc, RayClass.norm_eq, h]
  have zero {n : ℕ} {z} (h : n * g z < 1) : f n z = 0 := by simp [f, h.le]
  have out (n : ℕ) {z} (h : z ∉ positionBoxOfClasses 0 ℓ 1 {0}) : n * g z < 1 := (mul_nonpos_of_nonneg_of_nonpos n.cast_nonneg (not_lt.1 (mt mem.2 h))).trans_lt one_pos
  have le n z : f n z ≤ D (LogLeg.main z.lift) := mul_le_of_le_one_right (pos _) (by simp)
  have cont n : Continuous (f n) := continuous_iff_continuousAt.2 fun z => by
    by_cases h : z ∈ positionBoxOfClasses 0 ℓ 1 {0}
    swap; · exact continuousAt_const.congr ((ContinuousAt.eventually_lt (f := (n * g ·)) (by fun_prop) continuousAt_const (out n h)).mono fun _ h => (zero h).symm)
    refine (c.continuousAt.comp (f := fun z : Posn => LogLeg.main z.lift) (continuousAt_fst.prodMk (continuousAt_pi.2 fun i => continuousAt_subtype_val.comp
      ((AddCircle.continuousAt_equivIco _ _ fun e => ?_).comp (f := fun z : Posn => z.2.1 i) (by fun_prop))))).mul (by fun_prop)
    have := (norm_le_pi_norm z.2.1 i).trans_lt (by simpa using (mem_positionBoxOfClasses.1 h).2.2.1 : _ < (2⁻¹ : ℝ))
    rw [show z.2.1 i = _ from e, (AddCircle.norm_coe_eq_abs_iff _ one_ne_zero).2 (by simp)] at this; simp at this
  have mp := measurePreserving_positionBox_slab 0 ℓ one_pos le_rfl
  simp only [Prod.fst_zero, Prod.snd_zero, zero_add, map_zero, one_div] at mp
  have k := (isCompact_Icc (a := 0) (b := ℓ)).prod (isCompact_closedBall (0 : Fin datum.d → ℝ) 2⁻¹)
  have ae : ∀ᵐ u ∂volume.restrict (Icc 0 ℓ ×ˢ closedBall 0 2⁻¹), 0 < g (principalPosition u) ∧ LogLeg.main (principalPosition u).lift = u := by
    filter_upwards [ae_restrict_mem k.measurableSet, (Measure.ae_ennreal_smul_measure_iff (by simp)).1
      (mp.quasiMeasurePreserving.ae (ae_restrict_mem isOpen_positionBoxOfClasses.measurableSet))] with u m h
    refine ⟨mem.1 h, Prod.ext rfl (funext fun i => ?_)⟩
    have : ‖(u.2 i : UnitAddCircle)‖ < 2⁻¹ := (norm_le_pi_norm (principalPosition u).2.1 i).trans_lt (by simpa using (mem_positionBoxOfClasses.1 h).2.2.1)
    rw [(AddCircle.norm_coe_eq_abs_iff _ one_ne_zero).2 (by simpa using (norm_le_pi_norm u.2 i).trans (mem_closedBall_zero_iff.1 m.2))] at this
    exact congrArg Subtype.val (AddCircle.equivIco_coe_eq (x := u.2 i) (by grind))
  obtain ⟨n, h⟩ := (((tendsto_integral_of_dominated_convergence (F := fun n u => f n (principalPosition u)) (f := D) D (fun n => ((cont n).comp continuous_principalPosition).aestronglyMeasurable)
    (c.continuousOn.integrableOn_compact (μ := volume) k) (fun n => ae.mono fun u h => by
      rw [Real.norm_of_nonneg (mul_nonneg (pos _) (le_max_left ..))]; exact (le n _).trans_eq (by rw [h.2])) (ae.mono fun u h => tendsto_const_nhds.congr' <|
      ((tendsto_natCast_atTop_atTop.atTop_mul_const h.1).eventually_ge_atTop 2).mono fun n l => by
        simp only [f, h.2]; rw [min_eq_left (by linarith)]; simp)).div_const (rayNum : ℝ)).eventually_const_lt (sub_lt_self _ e)).exists
  refine ⟨f n, cont n, .intro ((isCompact_Icc (a := 0) (b := ℓ)).prod isCompact_univ) fun z h => zero (out n fun m => h ?_), le n, fun z h => zero (out n h), ?_⟩
  · exact ⟨Ioo_subset_Icc_self (by simpa using m.1), trivial⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun _ h => zero (out n h), ← mp.map_eq, integral_map continuous_principalPosition.aemeasurable (cont n).aestronglyMeasurable]
  simpa [inv_mul_eq_div] using h

end RankTwoForms.Heights
