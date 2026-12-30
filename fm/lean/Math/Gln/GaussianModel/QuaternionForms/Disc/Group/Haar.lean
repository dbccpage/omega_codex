import Gln.GaussianModel.QuaternionForms.Disc.Group.Basic

noncomputable section
namespace QuaternionForms
open Set Function Filter Topology MeasureTheory
open scoped ENNReal Pointwise
set_option linter.unusedSectionVars false

variable {D D' : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D]
  [Group D'] [TopologicalSpace D'] [MeasurableSpace D'] [Scaled D'] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {σ τ : D} {a b c ℓ ε : ℝ} {K U V : Set D} {μ ν : Measure D} {A B B' C C' P P' Q Q' : Profile D}

theorem isProperMap_pos : IsProperMap (pos : D → ℝ) := isProperMap_iff_isCompact_preimage.2 ⟨continuous_pos, fun K h =>
  let ⟨a, b, s⟩ := bddBelow_bddAbove_iff_subset_Icc.1 ⟨h.bddBelow, h.bddAbove⟩
  (Scaled.isCompact_pos a b).of_isClosed_subset (h.isClosed.preimage continuous_pos) (preimage_mono s)⟩

instance (priority := 40) Scaled.polishSpace {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] : PolishSpace D := by
  let := TopologicalSpace.metrizableSpaceMetric D
  have c : Continuous fun σ : D => ((σ : UniformSpace.Completion D), Scaled.pos σ) := (UniformSpace.Completion.continuous_coe D).prodMk continuous_pos
  exact (IsClosedEmbedding.of_continuous_injective_isClosedMap c (fun _ _ h => UniformSpace.Completion.coe_injective D (congrArg Prod.fst h))
    (isProperMap_of_comp_of_t2 c continuous_snd isProperMap_pos).isClosedMap).polishSpace

theorem exists_lt_pos (a : ℝ) : ∃ σ : D, a < pos σ := by
  obtain ⟨σ, h⟩ := Scaled.exists_pos (D := D)
  obtain ⟨n, k⟩ := exists_lt_nsmul h a
  exact ⟨σ ^ n, by simpa using k⟩

namespace Scaled

theorem line_or_cyclic (D : Type) [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] : Line D ∨ ∃ ℓ, Cyclic D ℓ := by
  let S : AddSubgroup ℝ := ⟨⟨⟨range (pos : D → ℝ), by rintro _ _ ⟨σ, rfl⟩ ⟨τ, rfl⟩; exact ⟨σ * τ, by simp⟩⟩, 1, by simp⟩,
    by rintro _ ⟨σ, rfl⟩; exact ⟨σ⁻¹, by simp⟩⟩
  refine S.dense_or_cyclic.imp (fun h => range_eq_univ.1 (isProperMap_pos.isClosed_range.closure_eq.symm.trans h.closure_eq)) fun ⟨a, h⟩ => ?_
  have e : range (pos : D → ℝ) = range fun n : ℤ => n * |a| := by
    ext x
    change x ∈ S ↔ _
    rw [h, ← AddSubgroup.zmultiples_eq_closure, ← zmultiples_abs]
    simp only [AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul, mem_range]
  refine ⟨|a|, abs_pos.2 ?_, e⟩
  rintro rfl
  obtain ⟨σ, p⟩ := exists_pos (D := D)
  exact p.ne' (by simpa using e.le ⟨σ, rfl⟩)

theorem Cyclic.exists_int (h : Cyclic D ℓ) (σ : D) : ∃ n : ℤ, Scaled.pos σ = n * ℓ := (h.range_eq.le ⟨σ, rfl⟩).imp fun _ => .symm
theorem Cyclic.exists_frobenius (h : Cyclic D ℓ) : ∃ θ : D, Scaled.pos θ = ℓ := h.range_eq.ge ⟨1, by simp⟩

theorem Cyclic.le_pos (h : Cyclic D ℓ) (k : 0 < Scaled.pos σ) : ℓ ≤ Scaled.pos σ := by
  obtain ⟨n, e⟩ := h.exists_int σ
  rw [e] at k ⊢
  exact le_mul_of_one_le_left h.pos.le (by exact_mod_cast (Int.cast_pos.1 (pos_of_mul_pos_left k h.pos.le)))

theorem Cyclic.not_line (h : Cyclic D ℓ) : ¬Line D := fun k => by
  obtain ⟨σ, e⟩ := k (ℓ / 2)
  linarith [h.pos, h.le_pos (σ := σ) (by linarith [h.pos])]

theorem Cyclic.unique (h : Cyclic D a) (k : Cyclic D b) : a = b := by
  obtain ⟨σ, rfl⟩ := h.exists_frobenius
  obtain ⟨τ, rfl⟩ := k.exists_frobenius
  exact (h.le_pos k.pos).antisymm (k.le_pos h.pos)

theorem Cyclic.pos_eq_zero (h : Cyclic D ℓ) (k : |Scaled.pos σ| < ℓ) : Scaled.pos σ = 0 := by
  have := h.le_pos (σ := σ)
  have := h.le_pos (σ := σ⁻¹)
  grind [pos_inv]

theorem Cyclic.isLocallyConstant (h : Cyclic D ℓ) : IsLocallyConstant (Scaled.pos : D → ℝ) := (IsLocallyConstant.iff_eventually_eq _).2 fun σ =>
  ((continuous_pos.tendsto σ).eventually (eventually_abs_sub_lt _ h.pos)).mono fun τ k => by
    simpa [sub_eq_zero] using h.pos_eq_zero (σ := τ / σ) (by simpa)

theorem Cyclic.isOpen_inertia (h : Cyclic D ℓ) : IsOpen (inertia D : Set D) := h.isLocallyConstant.isOpen_fiber 0
theorem Line.isOpenMap (h : Line D) : IsOpenMap (pos : D → ℝ) := (posHom D).isOpenMap_of_sigmaCompact (H := Multiplicative ℝ) h continuous_pos

theorem Line.not_isOpen_inertia (h : Line D) : ¬IsOpen (inertia D : Set D) := fun k =>
  not_isOpen_singleton (0 : ℝ) (h.image_preimage {0} ▸ h.isOpenMap _ k)

theorem measure_fibre (μ : Measure D) [μ.IsMulLeftInvariant] (σ : D) : μ {τ | pos τ = pos σ} = μ (inertia D) := by
  rw [← measure_preimage_mul μ σ]; congr 1; ext; simp

theorem exists_map_pos (μ : Measure D) [μ.IsHaarMeasure] : ∃ c : NNReal, μ.map pos = c • posMeasure D := by
  obtain h | ⟨ℓ, h⟩ := line_or_cyclic D
  · have : IsFiniteMeasureOnCompacts (μ.map pos) := ⟨fun K k => by
      rw [μ.map_apply measurable_pos k.measurableSet]; exact (isProperMap_pos.isCompact_preimage k).measure_lt_top⟩
    have : (μ.map pos).IsAddLeftInvariant := ⟨h.forall.2 fun σ => by
      conv_rhs => rw [← map_mul_left_eq_self μ σ]
      simp (disch := fun_prop) only [Measure.map_map, comp_def, pos_mul]⟩
    exact ⟨_, by rw [posMeasure, ite_eq_left h]; exact Measure.isAddLeftInvariant_eq_smul _ _⟩
  · refine ⟨(μ (inertia D)).toNNReal, ?_⟩
    have c : (range (pos : D → ℝ)).Countable := h.range_eq ▸ countable_range _
    rw [posMeasure, ite_eq_right h.not_line, ← Measure.restrict_eq_self_of_ae_mem (ae_map_mem_range (μ := μ) c.measurableSet measurable_pos.aemeasurable),
      ← Measure.restrict_smul, ← biUnion_of_singleton (range pos), Measure.restrict_biUnion_congr c]
    rintro _ ⟨σ, rfl⟩
    rw [Measure.restrict_singleton, Measure.restrict_singleton, μ.map_apply measurable_pos (.singleton _)]
    congr 1
    exact (measure_fibre μ σ).trans (by simp [isCompact_inertia.measure_ne_top])

theorem haar_spec : (haar D).IsHaarMeasure ∧ (haar D).map pos = posMeasure D := by
  refine Classical.epsilon_spec (p := fun μ : Measure D => μ.IsHaarMeasure ∧ μ.map pos = posMeasure D) ?_
  obtain ⟨c, h⟩ := exists_map_pos (Measure.haar : Measure D)
  have : c ≠ 0 := by rintro rfl; simp [Measure.map_eq_zero_iff measurable_pos.aemeasurable, NeZero.ne] at h
  exact ⟨c⁻¹ • .haar, .nnreal_smul _ (by simpa), by rw [Measure.map_smul, h, inv_smul_smul₀ this]; fun_prop⟩

end Scaled

instance isHaarMeasure_haar : (haar D).IsHaarMeasure := Scaled.haar_spec.1
theorem map_pos_haar : (haar D).map pos = Scaled.posMeasure D := Scaled.haar_spec.2

theorem Scaled.haar_preimage {s : Set ℝ} (h : MeasurableSet s) : haar D (pos ⁻¹' s) = posMeasure D s := by
  rw [← map_pos_haar, Measure.map_apply measurable_pos h]

theorem Scaled.eq_haar [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ] (h : μ (pos ⁻¹' Icc (-1) 1) = haar D (pos ⁻¹' Icc (-1) 1)) :
    μ = haar D := by
  have a : haar D (pos ⁻¹' Icc (-1) 1) ≠ 0 :=
    (Measure.measure_pos_of_mem_nhds (x := 1) _ (continuous_pos.continuousAt (Icc_mem_nhds (by simp) (by simp)))).ne'
  have b : haar D (pos ⁻¹' Icc (-1) 1) ≠ ⊤ := (isCompact_pos _ _).measure_ne_top
  rw [measure_eq_div_smul μ (haar D) a b, h, ENNReal.div_self a b, one_smul]

theorem haar_unique [μ.IsMulLeftInvariant] (h : μ.map pos = Scaled.posMeasure D) : μ = haar D := by
  have e {s : Set ℝ} (m : MeasurableSet s) : μ (pos ⁻¹' s) = haar D (pos ⁻¹' s) := by
    rw [Scaled.haar_preimage m, ← h, μ.map_apply measurable_pos m]
  have : IsFiniteMeasureOnCompacts μ := ⟨fun K k => have k := k.image continuous_pos
    ((measure_mono (subset_preimage_image pos K)).trans (e k.measurableSet).le).trans_lt (isProperMap_pos.isCompact_preimage k).measure_lt_top⟩
  exact Scaled.eq_haar (e measurableSet_Icc)

instance isMulRightInvariant_haar : (haar D).IsMulRightInvariant := ⟨fun σ => haar_unique <| by
  conv_rhs => rw [← map_pos_haar, ← map_mul_left_eq_self (haar D) σ]
  simp (disch := fun_prop) only [Measure.map_map, comp_def, pos_mul, add_comm]⟩

instance isInvInvariant_haar : (haar D).IsInvInvariant :=
  ⟨Scaled.eq_haar (by rw [Measure.inv_apply]; congr 1; ext; simp [neg_le, and_comm])⟩

namespace Scaled

theorem Line.map_pos (h : Line D) : (haar D).map pos = volume := by rw [map_pos_haar, posMeasure, ite_eq_left h]
theorem Line.measurePreserving (h : Line D) : MeasurePreserving pos (haar D) := ⟨measurable_pos, h.map_pos⟩
theorem Line.haar_fibre (h : Line D) (a : ℝ) : haar D {σ | pos σ = a} = 0 := h.measurePreserving.preimage_null (measure_singleton a)
theorem Line.haar_inertia (h : Line D) : haar D (inertia D) = 0 := h.haar_fibre 0

theorem Cyclic.haar_fibre (h : Cyclic D ℓ) (σ : D) : haar D {τ | Scaled.pos τ = Scaled.pos σ} = 1 :=
  (haar_preimage (.singleton (Scaled.pos σ))).trans (by simp [posMeasure, h.not_line])

theorem Cyclic.haar_inertia (h : Cyclic D ℓ) : haar D (inertia D) = 1 := (measure_fibre _ 1).symm.trans (h.haar_fibre 1)

theorem Cyclic.map_pos (h : Cyclic D ℓ) : (haar D).map Scaled.pos = Measure.sum fun n : ℤ => .dirac (n * ℓ) := by
  rw [map_pos_haar, posMeasure, ite_eq_right h.not_line, h.range_eq, ← iUnion_singleton_eq_range,
    Measure.restrict_iUnion (fun m n k => by simpa [onFun, h.pos.ne'] using k) fun _ => .singleton _]
  simp

end Scaled
end QuaternionForms
