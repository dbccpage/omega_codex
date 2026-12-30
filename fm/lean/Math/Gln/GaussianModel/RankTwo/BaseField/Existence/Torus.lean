import Gln.GaussianModel.Foundations.Flow.HaarVolume

noncomputable section
namespace RayClassTheory
open GaussianFoundations Filter Topology Function MeasureTheory Set
variable {Y : Flow} {V : Type} [NormedAddCommGroup V] {d : ℕ}

@[simps] def image (E : AddChar V Y) : Subgroup Y := ⟨⟨⟨range E, by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, E.map_add_eq_mul ..⟩⟩, 0, E.map_zero_eq_one⟩,
  by rintro _ ⟨x, rfl⟩; exact ⟨-x, E.map_neg_eq_inv x⟩⟩

private theorem eq_iff (E : AddChar V Y) {x y} : E x = E y ↔ E (x - y) = 1 := by rw [sub_eq_add_neg, E.map_add_eq_mul, E.map_neg_eq_inv, mul_inv_eq_one]

theorem exists_torus [NormedSpace ℝ V] [FiniteDimensional ℝ V] (E : AddChar V Y) (c : Continuous E) (o : IsOpenMap E) (small : ∀ᶠ x in 𝓝 0, E x = 1 → x = 0)
    (tr : V →ₗ[ℝ] ℝ) (pos : ∀ x, Y.pos (E x) = tr x) {r : V} (real : ∀ t, E (t • r) = Y.real t) :
    ∃ (d : ℕ) (log : (ℝ × (Fin d → ℝ)) ≃L[ℝ] V) (j : AddChar (ℝ × (Fin d → UnitAddCircle)) Y), IsOpenEmbedding j ∧ (∀ t, log (t, 0) = t • r) ∧
      (∀ x, tr (log x) = x.1) ∧ ∀ x, j (x.1, fun i => x.2 i) = E (log x) := by
  have one : tr r = 1 := by rw [← pos, ← one_smul ℝ r, real, Y.pos_real]
  let Λ : Submodule ℤ tr.ker := ⟨⟨⟨{x | E x = 1}, by simp +contextual [E.map_add_eq_mul]⟩, E.map_zero_eq_one⟩, by simp +contextual [E.map_zsmul_eq_zpow]⟩
  have : DiscreteTopology Λ := discreteTopology_of_isOpen_singleton_zero <| isOpen_iff_mem_nhds.2 <| forall_eq.2 <|
    (((continuous_subtype_val.comp continuous_subtype_val).tendsto (0 : Λ)).eventually small).mono fun x h => Subtype.ext (Subtype.ext (h x.2))
  have : IsZLattice ℝ Λ := ⟨by_contra fun n => by
    obtain ⟨f, ne, le⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 n)
    obtain ⟨R, h⟩ := (Y.isCompact_ker.inter_right ((image E).isClosed_of_isOpen o.isOpen_range)).elim_directed_cover (fun R : ℝ => E '' Metric.ball 0 R)
      (fun _ => o _ Metric.isOpen_ball) (fun _ ⟨_, x, e⟩ => mem_iUnion.2 ⟨‖x‖ + 1, x, by simp, e⟩) (Monotone.directed_le fun _ _ l => by gcongr)
    obtain ⟨x, e⟩ := LinearMap.surjective ne (‖f.toContinuousLinearMap‖ * R + 1)
    obtain ⟨y, l, k⟩ := h ⟨(pos x).trans x.2, x, rfl⟩
    lift y to tr.ker using (pos y).symm.trans (k ▸ (pos x).trans x.2)
    have z : f (y - x) = 0 := le (Submodule.subset_span ((eq_iff E).1 k))
    have : f y ≤ _ := (le_abs_self _).trans (f.toContinuousLinearMap.le_opNorm_of_le (x := y) (mem_ball_zero_iff.1 l).le)
    linarith [map_sub f y x]⟩
  let B := (Module.finBasis ℤ Λ).ofZLatticeBasis ℝ
  have lattice (y : tr.ker) : E y = 1 ↔ ∀ i, (B.equivFun y i : UnitAddCircle) = 0 := by
    refine (SetLike.ext_iff.1 ((Module.finBasis ℤ Λ).ofZLatticeBasis_span ℝ) y).symm.trans ((B.mem_span_iff_repr_mem ℤ y).trans ?_)
    simp only [AddCircle.coe_eq_zero_iff]; simp
  generalize B.equivFun = b at lattice
  clear B
  generalize Module.finrank ℤ Λ = d at b
  let log : (ℝ × (Fin d → ℝ)) ≃L[ℝ] V := LinearEquiv.toContinuousLinearEquiv
    { (LinearMap.toSpanSingleton ℝ V r).coprod (tr.ker.subtype ∘ₗ b.symm.toLinearMap) with
      invFun x := (tr x, b ⟨x - tr x • r, by simp [one]⟩), left_inv _ := by simp [one], right_inv _ := by simp }
  have e x : log x = x.1 • r + b.symm x.2 := rfl
  have t x : tr (log x) = x.1 := by simp [e, one]
  let π : ℝ × (Fin d → ℝ) →+ ℝ × (Fin d → UnitAddCircle) := .mk' (fun x => (x.1, fun i => x.2 i)) fun _ _ => rfl
  have q : IsOpenQuotientMap π := IsOpenQuotientMap.id.prodMap (.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk)
  have ker x : E (log x) = 1 ↔ π x = 0 := by
    by_cases z : x.1 = 0
    · rw [e, z, zero_smul, zero_add, lattice, b.apply_symm_apply]; exact funext_iff.symm.trans ((and_iff_right z).symm.trans (Prod.ext_iff (x := π x) (y := 0)).symm)
    · exact iff_of_false (fun h => z (by rw [← t, ← pos, h, Y.pos_one])) fun h => z congr($h.1)
  replace ker x y : E (log x) = E (log y) ↔ π x = π y := by rw [eq_iff, ← map_sub, ker, map_sub, sub_eq_zero]
  obtain ⟨j, h⟩ : ∃ j : _ → Y, ∀ x, j (π x) = E (log x) := ⟨_, FactorsThrough.extend_apply (fun x y => (ker x y).2) 1⟩
  have comp : j ∘ π = E ∘ log := funext h
  exact ⟨d, log, ⟨j, by simpa using h 0, q.surjective.forall₂.2 fun x y => by rw [← map_add, h, h, h, map_add, E.map_add_eq_mul]⟩,
    .of_continuous_injective_isOpenMap (f := j) (q.continuous_comp_iff.1 (comp ▸ c.comp log.continuous)) (q.surjective.forall₂.2 (by simp [h, ker]))
      (q.isOpenMap_iff.2 (comp ▸ o.comp log.isOpenMap)), by simp [e], t, h⟩

variable (j : AddChar (ℝ × (Fin d → UnitAddCircle)) Y) (o : IsOpenEmbedding j) (pos : ∀ t, Y.pos (j t) = t.1) [(image j).FiniteIndex]
include o pos

theorem comap_volume : (image j).index • (volume : Measure Y).comap j = volume := by
  have m := o.measurableEmbedding
  have : (volume : Measure (ℝ × (Fin d → UnitAddCircle))).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure ..
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨by simp⟩
  have : IsFiniteMeasureOnCompacts ((volume : Measure Y).comap j) := .comap' _ o.continuous m
  have : ((volume : Measure Y).comap j).IsAddLeftInvariant := (forall_measure_preimage_add_iff _).1 fun t A _ => by
    rw [m.comap_apply, m.comap_apply, ← image_add_left', image_image]
    simp only [j.map_add_eq_mul]
    rw [← image_image (j (-t) * ·), image_mul_left, measure_preimage_mul]
  obtain ⟨c, e⟩ : ∃ c : NNReal, (volume : Measure Y).comap j = c • volume := ⟨_, Measure.isAddLeftInvariant_eq_smul ..⟩
  have each : ∀ k : Y ⧸ image j, volume.restrict (Y.pos ⁻¹' Icc 0 1) ((↑) ⁻¹' {k}) = c := QuotientGroup.forall_mk.2 fun y => by
    have : (volume : Measure Y).comap j (Icc 0 1 ×ˢ univ) = c := by simp [e, Measure.volume_eq_prod]
    rw [← this, m.comap_apply, Measure.restrict_apply' (Y.measurable_pos measurableSet_Icc), ← measure_preimage_mul _ (y * j (-Y.pos y, 0))]
    congr 1; ext z
    have : j (-Y.pos y, 0) * z ∈ image j ↔ z ∈ range j := mul_mem_cancel_left ⟨_, rfl⟩
    simp only [mem_preimage, mem_inter_iff, mem_singleton_iff, eq_comm (b := (y : Y ⧸ image j)), QuotientGroup.eq, mul_assoc, inv_mul_cancel_left, this,
      Y.pos_mul, pos, add_neg_cancel_left]
    exact ⟨fun ⟨⟨t, e⟩, l⟩ => ⟨t, ⟨by rwa [← pos, e], trivial⟩, e⟩, fun ⟨t, l, e⟩ => ⟨⟨t, e⟩, by rw [← e, pos]; exact l.1⟩⟩
  have := Fintype.ofFinite (Y ⧸ image j)
  have := QuotientGroup.discreteTopology (N := image j) o.isOpen_range
  have all := sum_measure_preimage_singleton (μ := volume.restrict (Y.pos ⁻¹' Icc 0 1)) (f := ((↑) : Y → Y ⧸ image j)) .univ
    fun _ _ => ((isOpen_discrete _).preimage QuotientGroup.continuous_mk).measurableSet
  simp only [each] at all
  replace all : (image j).index * (c : ENNReal) = 1 := by
    simpa [Subgroup.index, Y.measurePreserving_pos.measure_preimage nullMeasurableSet_Icc] using all
  ext A; rw [e]; simp [← mul_assoc, all]

theorem exists_extension {f : ℝ × (Fin d → UnitAddCircle) → ℝ} (c : Continuous f) (s : HasCompactSupport f) :
    ∃ g : Y → ℝ, Continuous g ∧ HasCompactSupport g ∧ (∀ t, g (j t) = f t) ∧ (∀ y ∉ image j, g y = 0) ∧ (image j).index * ∫ y, g y = ∫ t, f t := by
  have e := o.injective.extend_apply f 0
  have z : ∀ y ∉ range j, extend j f 0 y = 0 := extend_apply' _ _
  generalize extend j f 0 = g at e z
  obtain rfl : g ∘ j = f := funext e
  have sub : tsupport g ⊆ j '' tsupport (g ∘ j) := closure_minimal (fun y n => by
    obtain ⟨t, rfl⟩ := not_not.1 (mt (z y) n)
    exact ⟨t, subset_closure n, rfl⟩) (s.image o.continuous).isClosed
  refine ⟨g, continuous_of_tsupport fun y m => ?_, (s.image o.continuous).of_isClosed_subset isClosed_closure sub, e, z, ?_⟩
  · obtain ⟨t, -, rfl⟩ := sub m
    exact o.continuousAt_iff.1 c.continuousAt
  rw [← comap_volume j o pos, ← Nat.cast_smul_eq_nsmul ENNReal, integral_smul_measure, comp_def, ← o.measurableEmbedding.integral_map, o.measurableEmbedding.map_comap,
    setIntegral_eq_integral_of_forall_compl_eq_zero z]
  simp

end RayClassTheory
