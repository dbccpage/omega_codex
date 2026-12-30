import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Marks.PlacesByFrobenius
import Gln.Reciprocity.FontaineMazur.Cover.Point

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

namespace Joint

@[reducible] def compactGroup (H : Type) [Group H] [SheetGroup H] : CompactGroup H := {}

variable {Λ : DepthSpace} {P : PrimeDepths Λ} {K J Γ H : Type} [Group K] [CompactGroup K] [Group J] [CompactGroup J] [Group Γ]
  [Fintype Γ] [SheetGroup Γ] [Group H] [CompactGroup H] {a : J →* K} {b : J →* Γ} {f : J →* H} {φ : Γ → K → H}

theorem exists_retraction (ca : Continuous a) (cb : Continuous b) (cf : Continuous f) (sa : Function.Surjective a)
    (ker : ∀ j, a j = 1 → b j = 1 → f j = 1) :
    ∃ φ : Γ → K → H, (∀ γ, Measurable (φ γ)) ∧ ∀ j γ k, φ (b j * γ) (a j * k) = f j * φ γ k := by
  set start : Γ → K → Γ := fun γ k => Classical.epsilon fun c => ∃ j, a j = k ∧ b j * c = γ
  have spec (γ k) : ∃ j, a j = k ∧ b j * start γ k = γ :=
    have ⟨j, h⟩ := sa k
    Classical.epsilon_spec (p := fun c => ∃ j, a j = k ∧ b j * c = γ) ⟨(b j)⁻¹ * γ, j, h, by simp⟩
  have invariant (j γ k) : start (b j * γ) (a j * k) = start γ k := congrArg Classical.epsilon (funext fun c => propext
    ⟨fun ⟨i, h, h'⟩ => ⟨j⁻¹ * i, by simp [h], by simp [mul_assoc, h']⟩, fun ⟨i, h, h'⟩ => ⟨j * i, by simp [h], by simp [mul_assoc, h']⟩⟩)
  choose s left right using spec
  have equivariant (j γ k) : f (s (b j * γ) (a j * k)) = f j * f (s γ k) := by
    have : b (s (b j * γ) (a j * k)) = b j * b (s γ k) :=
      mul_right_cancel ((right _ _).trans (by rw [invariant, mul_assoc, right]))
    rw [← mul_inv_eq_one, ← map_mul, ← map_inv, ← map_mul]
    exact ker _ (by simp [left, mul_assoc]) (by simp [this, mul_assoc])
  refine ⟨fun γ k => f (s γ k), fun γ => Continuous.measurable ((ca.isClosedMap.isQuotientMap ca sa).continuous_iff.2 ?_), equivariant⟩
  refine (cf.mul ((continuous_of_discreteTopology (f := fun c : Γ => f (s (c⁻¹ * γ) 1))).comp cb)).congr fun j => ?_
  simpa using (equivariant j ((b j)⁻¹ * γ) 1).symm

omit [SheetGroup Γ] [CompactGroup J] in
theorem sum_volume (m : ∀ γ, Measurable (φ γ)) (equivariant : ∀ j γ k, φ (b j * γ) (a j * k) = f j * φ γ k)
    (sf : Function.Surjective f) {Ω : Set H} (hΩ : MeasurableSet Ω) :
    ∑ γ, (Fintype.card Γ : ℝ)⁻¹ * volume.real (φ γ ⁻¹' Ω) = volume.real Ω := by
  set ν : Measure H := ∑ γ, volume.map (φ γ)
  have apply {Ω : Set H} (h : MeasurableSet Ω) : ν Ω = ∑ γ, volume (φ γ ⁻¹' Ω) := by simp [ν, Measure.map_apply (m _) h]
  have : ν.IsMulLeftInvariant := (forall_measure_preimage_mul_iff ν).1 fun g Ω h => by
    obtain ⟨j, rfl⟩ := sf g
    rw [apply h, apply (measurable_const_mul _ h)]
    refine Fintype.sum_equiv (Equiv.mulLeft (b j)) _ _ fun γ => Eq.trans ?_ (measure_preimage_mul _ (a j) _)
    simp [preimage_preimage, equivariant]
  obtain ⟨c, eq⟩ : ∃ c : NNReal, ν = c • volume := ⟨_, Measure.isMulInvariant_eq_smul_of_compactSpace ν volume⟩
  have real {Ω : Set H} (h : MeasurableSet Ω) : ∑ γ, volume.real (φ γ ⁻¹' Ω) = c * volume.real Ω := by
    simp only [Measure.real]
    rw [← ENNReal.toReal_sum fun _ _ => measure_ne_top _ _, ← apply h, eq]; simp
  have : (Fintype.card Γ : ℝ) = c := by simpa using real .univ
  rw [← Finset.mul_sum, real hΩ, ← this, inv_mul_cancel_left₀ (by simp)]

theorem generates_push {V : Frobenius P J} {𝓠 : Filter ℕ} (h : V.Generates 𝓠) (cf : Continuous f) (sf : Function.Surjective f) :
    (V.push cf.measurable).Generates 𝓠 where
  thick := h.thick
  tendsto_one U mem := squeeze_zero (fun _ => measureReal_nonneg)
    (fun p => (measureReal_mono (compl_subset_compl.2 (interior_subset (s := U)))).trans_eq
      (by first | simpa using ((map_measureReal_apply cf.measurable measurableSet_interior.compl)) | exact_mod_cast ((map_measureReal_apply cf.measurable measurableSet_interior.compl)) | exact fun _ _ _ _ _ => ((map_measureReal_apply cf.measurable measurableSet_interior.compl)) _ ‹_› _ ‹_› | exact fun _ => ((map_measureReal_apply cf.measurable measurableSet_interior.compl)) | (convert ((map_measureReal_apply cf.measurable measurableSet_interior.compl)) <;> first | rfl | assumption | exact Subsingleton.elim _ _ | infer_instance | fun_prop | (simp; done) | ring1 | omega | positivity | (norm_num; done) | (ext; simp; done) | (congr 1; done) | (simp_all; done) | exact Measurable.aemeasurable (by first | assumption | fun_prop | solve_by_elim)) | with_unfolding_all exact ((map_measureReal_apply cf.measurable measurableSet_interior.compl)) | rfl | assumption | exact Subsingleton.elim _ _ | infer_instance | fun_prop | (simp; done) | ring1 | omega | positivity | (norm_num; done) | (ext; simp; done) | (congr 1; done) | (simp_all; done) | exact Measurable.aemeasurable (by first | assumption | fun_prop | solve_by_elim)))
    (h.tendsto_one _ (cf.tendsto' 1 1 (map_one f) (interior_mem_nhds.2 mem)))
  dense := by
    refine (sf.denseRange.dense_image cf h.dense).mono (image_subset_iff.2 ((Subgroup.closure_le (K := (Subgroup.closure _).comap f)).2 ?_))
    exact fun g mem => Subgroup.subset_closure fun U hU lim => mem _ (cf.tendsto g hU) (squeeze_zero (fun _ => measureReal_nonneg)
      (fun p => ENNReal.toReal_mono (measure_ne_top _ _) (Measure.le_map_apply cf.aemeasurable U)) (by first | assumption | fun_prop | measurability | exact Measurable.aemeasurable (by first | assumption | fun_prop | measurability | solve_by_elim) | exact Continuous.aestronglyMeasurable (by first | assumption | fun_prop) | (apply MeasureTheory.MemLp.aestronglyMeasurable; assumption) | (apply MeasureTheory.Integrable.aestronglyMeasurable; assumption) | apply MeasureTheory.Lp.aestronglyMeasurable | solve_by_elim))

end Joint

end FontaineMazurTheory.Monodromy
