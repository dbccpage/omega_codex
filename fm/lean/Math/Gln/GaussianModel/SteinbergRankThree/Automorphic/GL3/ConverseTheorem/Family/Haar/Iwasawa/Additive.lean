import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Adeles

noncomputable section
namespace AutomorphicGLn.Family.IwasawaMeasure
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic MeasureTheory Function
open scoped ENNReal NNReal Pointwise

section
variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup X] [MeasurableSpace X] [MeasurableAdd₂ X]
  {m : Measure X} [SigmaFinite m]

theorem measurePreserving_update (a : ι) {f : (ι → X) → X} (hf : Measurable f) (dep : ∀ x y, f (update x a y) = f x)
    (inv : ∀ x, m.map (· + f x) = m) :
    MeasurePreserving (fun x => update x a (x a + f x)) (.pi fun _ => m) (.pi fun _ => m) := by
  have hm : Measurable fun x : ι → X => update x a (x a + f x) :=
    measurable_update'.comp (measurable_id.prodMk ((measurable_pi_apply a).add hf))
  refine ⟨hm, Measure.ext_of_lintegral _ fun F hF => ?_⟩
  rw [lintegral_map hF hm]
  refine lintegral_eq_of_lmarginal_eq {a} (hF.comp hm) hF ?_
  ext x
  simp only [lmarginal_singleton, update_idem, update_self, dep]
  conv_rhs => rw [← inv x]
  exact (lintegral_map (hF.comp (measurable_update x)) (measurable_add_const _)).symm

theorem measurePreserving_triangular (rank : ι → ℤ) {f : ι → (ι → X) → X} (hf : ∀ i, Measurable (f i))
    (dep : ∀ i x y, (∀ j, rank j < rank i → x j = y j) → f i x = f i y) (inv : ∀ i x, m.map (· + f i x) = m) :
    MeasurePreserving (fun x i => x i + f i x) (.pi fun _ => m) (.pi fun _ => m) := by
  suffices ∀ s : Finset ι, MeasurePreserving (fun x i => if i ∈ s then x i + f i x else x i)
      (.pi fun _ => m) (.pi fun _ => m) by simpa using this .univ
  intro s
  induction s using Finset.induction_on_max_value rank with
  | empty => simp only [Finset.notMem_empty, ite_false]; exact .id _
  | insert a s ha max ih =>
    have key (i) (hi : rank i ≤ rank a) (x y) : f i (update x a y) = f i x :=
      dep _ _ _ fun j hj => update_of_ne (by rintro rfl; omega) _ _
    convert ih.comp (measurePreserving_update a (hf a) (key a le_rfl) (inv a)) using 1
    ext x i
    by_cases e : i = a
    · simp [e, ha]
    · by_cases hi : i ∈ s
      · simp [e, hi, key i (max i hi)]
      · simp [e, hi]

omit [DecidableEq ι] [AddCommGroup X] [MeasurableAdd₂ X] in
theorem map_pi_smul {f : ι → X → X} (hf : ∀ i, Measurable (f i)) {c : ι → ℝ≥0} (h : ∀ i, m.map (f i) = c i • m) :
    (Measure.pi fun _ => m).map (fun x i => f i (x i)) = (∏ i, c i) • Measure.pi fun _ => m := by
  have _ (i) : SigmaFinite (m.map (f i)) := by rw [h]; infer_instance
  rw [Measure.pi_map_pi fun i => (hf i).aemeasurable]
  refine Measure.pi_eq fun s _ => ?_
  simp only [h, Measure.coe_nnreal_smul_apply, Measure.pi_pi, Finset.prod_mul_distrib]
  push_cast
  rfl

end

variable {k : Type} [Field k] [NumberField k] {A : NonUnitalSubring (Adele k)} {m : Measure (Adele k)}
  {t t' : (Adele k)ˣ} {c c' : ℝ}

structure IsAddHaar (A : NonUnitalSubring (Adele k)) (m : Measure (Adele k)) : Prop where
  closed : IsClosed (A : Set (Adele k))
  ne_zero : m ≠ 0
  mem : ∀ᵐ x ∂m, x ∈ A
  finite : IsFiniteMeasureOnCompacts m
  invariant : ∀ a ∈ A, m.map (· + a) = m

theorem isAddHaar_map {R : Type} [AddCommGroup R] [TopologicalSpace R] [IsTopologicalAddGroup R] [MeasurableSpace R]
    [BorelSpace R] (ν : Measure R) [ν.IsAddHaarMeasure] (f : R →+ Adele k) (hf : Topology.IsClosedEmbedding f)
    (h : Set.range f = A) : IsAddHaar A (ν.map f) := by
  have hm := hf.continuous.measurable
  have cl : IsClosed (A : Set (Adele k)) := h ▸ hf.isClosed_range
  refine ⟨cl, (Measure.map_ne_zero_iff hm.aemeasurable).2 (NeZero.ne _), ?_, ⟨fun C hC => ?_⟩, fun a ha => ?_⟩
  · exact (ae_map_iff hm.aemeasurable cl.measurableSet).2 (.of_forall fun x => h.subset ⟨x, rfl⟩)
  · rw [Measure.map_apply hm hC.measurableSet]
    exact (hf.isCompact_preimage hC).measure_lt_top
  · obtain ⟨b, rfl⟩ := h.superset ha
    conv_rhs => rw [← map_add_right_eq_self ν b]
    rw [Measure.map_map (measurable_add_const _) hm, Measure.map_map hm (measurable_add_const _)]
    simp [comp_def]

theorem exists_isAddHaar (h : IsClosed (A : Set (Adele k))) : ∃ m, IsAddHaar A m := by
  have : LocallyCompactSpace A.toAddSubgroup := h.locallyCompactSpace
  exact ⟨_, isAddHaar_map Measure.addHaar A.toAddSubgroup.subtype h.isClosedEmbedding_subtypeVal Subtype.range_coe⟩

theorem isAddHaar_top : IsAddHaar ⊤ (volume : Measure (Adele k)) :=
  ⟨isClosed_univ, NeZero.ne _, by simp, inferInstance, fun a _ => map_add_right_eq_self _ a⟩

variable (k) in
def realMeasure : Measure (Adele k) := (volume : Measure (realAdeles k)).map Subtype.val

theorem isAddHaar_real : IsAddHaar (realAdeles k).toNonUnitalSubring (realMeasure k) :=
  isAddHaar_map volume (realAdeles k).subtype.toAddMonoidHom isClosed_realAdeles.isClosedEmbedding_subtypeVal
    Subtype.range_coe

def Scales (m : Measure (Adele k)) (t : (Adele k)ˣ) (c : ℝ) : Prop := 0 < c ∧ m.map (· * t.1) = ENNReal.ofReal c⁻¹ • m

theorem Scales.one : Scales m 1 1 := ⟨one_pos, by simp⟩

theorem map_mul_mul (m : Measure (Adele k)) (a b : Adele k) : m.map (· * (a * b)) = (m.map (· * a)).map (· * b) := by
  rw [Measure.map_map (measurable_mul_const _) (measurable_mul_const _)]
  simp [comp_def, mul_assoc]

theorem Scales.mul (h : Scales m t c) (h' : Scales m t' c') : Scales m (t * t') (c * c') := by
  refine ⟨mul_pos h.1 h'.1, ?_⟩
  rw [Units.val_mul, map_mul_mul, h.2, Measure.map_smul, h'.2, smul_smul, mul_inv, ENNReal.ofReal_mul (inv_pos.2 h.1).le]
  all_goals fun_prop

theorem Scales.inv (h : Scales m t c) : Scales m t⁻¹ c⁻¹ := by
  refine ⟨inv_pos.2 h.1, ?_⟩
  have e : m = ENNReal.ofReal c⁻¹ • m.map (· * t⁻¹.1) := by
    rw [← Measure.map_smul, ← h.2, ← map_mul_mul]
    · simp
    all_goals fun_prop
  conv_rhs => rw [e, smul_smul, inv_inv, ← ENNReal.ofReal_mul h.1.le, mul_inv_cancel₀ h.1.ne']
  simp

theorem Scales.zpow (h : Scales m t c) (l : ℤ) : Scales m (t ^ l) (c ^ l) := by
  induction l with
  | zero => simpa using Scales.one
  | succ l ih => rw [zpow_add_one, zpow_add_one₀ h.1.ne']; exact ih.mul h
  | pred l ih => rw [zpow_sub_one, zpow_sub_one₀ h.1.ne']; exact ih.mul h.inv

theorem scales_volume [IsImaginaryQuadratic k] (t : (Adele k)ˣ) : Scales volume t (ideleNorm t.1) :=
  ⟨ideleNorm_pos t, map_mul_volume t⟩

theorem scales_real [IsImaginaryQuadratic k] (h : t.1 ∈ realAdeles k) : Scales (realMeasure k) t √(ideleNorm t.1) := by
  refine ⟨Real.sqrt_pos.2 (ideleNorm_pos t), ?_⟩
  have e := map_mul_volume_real
    (⟨⟨_, h⟩, ⟨_, inv_mem_realAdeles h⟩, Subtype.ext t.mul_inv, Subtype.ext t.inv_mul⟩ : (realAdeles k)ˣ)
  have hv : Measurable (Subtype.val : realAdeles k → _) := measurable_subtype_coe
  rw [realMeasure, ← Measure.map_smul, ← e, Measure.map_map (measurable_mul_const _) hv,
    Measure.map_map hv (measurable_mul_const _)]
  · rfl
  all_goals exact hv.aemeasurable

def fixedBy (e : Adele k) : NonUnitalSubring (Adele k) where
  carrier := {x | e * x = x}
  zero_mem' := mul_zero e
  add_mem' {a b} (ha : e * a = a) (hb : e * b = b) := show e * _ = _ by rw [mul_add, ha, hb]
  neg_mem' {a} (ha : e * a = a) := show e * _ = _ by rw [mul_neg, ha]
  mul_mem' {a b} (ha : e * a = a) _ := show e * _ = _ by rw [← mul_assoc, ha]

theorem isClosed_fixedBy (e : Adele k) : IsClosed (fixedBy e : Set (Adele k)) :=
  isClosed_eq (continuous_const.mul continuous_id) continuous_id

theorem IsAddHaar.exists_factor (h : IsAddHaar A m) {e : Adele k} (he : e * e = e) (mem : e ∈ A) :
    ∃ m', IsAddHaar (A ⊓ fixedBy e) m' ∧ ∀ (t : (Adele k)ˣ) c, (1 - e) * t.1 = 1 - e → Scales m t c → Scales m' t c := by
  have := h.finite
  obtain ⟨i, hi⟩ : ∃ i, m (((1 - e) * ·) ⁻¹' compactCovering (Adele k) i) ≠ 0 := by
    by_contra! z
    have := measure_iUnion_null z
    rw [← Set.preimage_iUnion, iUnion_compactCovering] at this
    exact h.ne_zero (by simpa using this)
  have hB := isCompact_compactCovering (Adele k) i
  set S := ((1 - e) * ·) ⁻¹' compactCovering (Adele k) i with hS
  have mS : MeasurableSet S := measurable_const_mul _ hB.measurableSet
  have me : Measurable (e * ·) := measurable_const_mul e
  have cl : IsClosed ((A ⊓ fixedBy e : NonUnitalSubring _) : Set (Adele k)) := h.closed.inter (isClosed_fixedBy e)
  have key (f : Adele k → Adele k) (hf : Measurable f) (h₁ : ∀ x, f (e * x) = e * f x)
      (h₂ : ∀ x, (1 - e) * f x = (1 - e) * x) :
      ((m.restrict S).map (e * ·)).map f = ((m.map f).restrict S).map (e * ·) := by
    rw [Measure.restrict_map hf mS, Measure.map_map hf me, Measure.map_map me hf]
    simp only [comp_def, h₁, hS, Set.preimage_preimage, h₂]
  refine ⟨(m.restrict S).map (e * ·), ⟨cl, ?_, ?_, ⟨fun C hC => ?_⟩, fun a ha => ?_⟩, fun t c ht sc => ⟨sc.1, ?_⟩⟩
  · rwa [Measure.map_ne_zero_iff me.aemeasurable, Ne, Measure.restrict_eq_zero]
  · refine (ae_map_iff me.aemeasurable cl.measurableSet).2 (ae_restrict_of_ae (h.mem.mono fun x hx => ?_))
    exact ⟨A.mul_mem mem hx, show e * _ = _ by rw [← mul_assoc, he]⟩
  · rw [Measure.map_apply me hC.measurableSet, Measure.restrict_apply' mS]
    exact (hC.add hB).measure_lt_top.trans_le' (measure_mono (μ := m) fun x hx => ⟨_, hx.1, _, hx.2, by ring⟩)
  · have : e * a = a := ha.2
    rw [key _ (measurable_add_const a) (fun x => by linear_combination -this) (fun x => by linear_combination -this),
      h.invariant a ha.1]
  · rw [key _ (measurable_mul_const _) (fun x => by ring) (fun x => by linear_combination x * ht), sc.2,
      Measure.restrict_smul, Measure.map_smul]
    all_goals exact me.aemeasurable

end AutomorphicGLn.Family.IwasawaMeasure
