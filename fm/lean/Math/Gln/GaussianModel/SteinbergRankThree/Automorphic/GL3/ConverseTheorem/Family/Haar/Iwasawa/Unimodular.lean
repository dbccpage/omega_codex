import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Haar.Iwasawa.Unipotent

noncomputable section
namespace AutomorphicGLn.Family.IwasawaMeasure
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic MeasureTheory Function
open scoped ENNReal NNReal Pointwise

variable {k : Type} [Field k] [NumberField k] {n : ℕ} {A : NonUnitalSubring (Adele k)} {H K : Set (G k n)}
  {μ : Measure (G k n)} {a b : G k n}

theorem map_right_mul (μ : Measure (G k n)) (a b : G k n) : μ.map (· * (a * b)) = (μ.map (· * a)).map (· * b) := by
  rw [Measure.map_map (measurable_mul_const _) (measurable_mul_const _)]
  simp [comp_def, mul_assoc]

theorem map_left_mul (μ : Measure (G k n)) (a b : G k n) : μ.map (a * b * ·) = (μ.map (b * ·)).map (a * ·) := by
  rw [Measure.map_map (measurable_const_mul _) (measurable_const_mul _)]
  simp [comp_def, mul_assoc]

theorem exists_map_right (hH : IsClosedSub H) (h : IsHaar H μ) (ha : a ∈ H) : ∃ c : ℝ≥0, 0 < c ∧ μ.map (· * a) = c • μ := by
  have := h.finite
  have me := measurable_mul_const a
  refine hH.unique ⟨(Measure.map_ne_zero_iff me.aemeasurable).2 h.ne_zero, ?_,
    Measure.IsFiniteMeasureOnCompacts.map μ (Homeomorph.mulRight a), fun b hb => ?_⟩ h
  · exact (ae_map_iff me.aemeasurable hH.closed.measurableSet).2 ((isHaar_ae_mem h).mono fun g hg => hH.mul_mem hg ha)
  · conv_rhs => rw [← h.invariant b hb]
    rw [Measure.map_map (measurable_const_mul _) me, Measure.map_map me (measurable_const_mul _)]
    simp [comp_def, mul_assoc]

theorem eq_one_of_mul (hH : IsClosedSub H) (h : IsHaar H μ) (cpt : IsCompact K) (nhd : K ∈ nhds 1) {c : ℝ≥0}
    (e : c * μ K = μ K) : c = 1 := by
  have := h.finite
  have pos := (hH.measure_pos h isOpen_interior ⟨1, mem_interior_iff_mem_nhds.2 nhd, hH.one_mem⟩).trans_le
    (measure_mono interior_subset)
  exact_mod_cast (ENNReal.mul_eq_right pos.ne' cpt.measure_ne_top).1 e

theorem map_mul_right_of_mem_maximalCompact (hH : IsClosedSub H) (h : IsHaar H μ) (ha : a ∈ H) (hK : a ∈ Kmax k n) : μ.map (· * a) = μ := by
  obtain ⟨c, -, e⟩ := exists_map_right hH h ha
  obtain ⟨C, hC, nhd⟩ := exists_compact_mem_nhds (1 : G k n)
  have cpt := hC.mul (isCompact_maximalCompact₃ (k := k) (n := n))
  suffices c = 1 by simp [e, this]
  refine eq_one_of_mul hH h cpt (Filter.mem_of_superset nhd (Set.subset_mul_left _ (Kmax k n).one_mem)) ?_
  rw [← Measure.coe_nnreal_smul_apply, ← e, Measure.map_apply (measurable_mul_const a) cpt.measurableSet]
  refine congrArg μ (Set.ext fun g => ⟨?_, ?_⟩)
  · rintro ⟨x, hx, y, hy, (e : x * y = g * a)⟩
    exact ⟨x, hx, y * a⁻¹, (Kmax k n).mul_mem hy (inv_mem hK), by simp [← mul_assoc, e]⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨x, hx, y * a, (Kmax k n).mul_mem hy hK, (mul_assoc _ _ _).symm⟩

theorem map_right_of_involution (hH : IsClosedSub H) (h : IsHaar H μ) (ha : a ∈ H) (θ : G k n →* G k n) (cont : Continuous θ)
    (inv : Involutive θ) (maps : Set.MapsTo θ H H) (ea : θ a = a⁻¹) : μ.map (· * a) = μ := by
  obtain ⟨c, -, e⟩ := exists_map_right hH h ha
  have h' := hH.isHaar_map h θ cont hH.closed ⟨maps, inv.injective.injOn, fun g hg => ⟨_, maps hg, inv g⟩⟩
  obtain ⟨d, -, ed⟩ := hH.unique h' h
  have e₁ : (μ.map θ).map (· * a) = c • μ.map θ := by
    rw [ed, Measure.map_smul, e, smul_comm]
    all_goals fun_prop
  have e₂ : (μ.map θ).map (· * a⁻¹) = c • μ.map θ := by
    rw [← Measure.map_smul, ← e, Measure.map_map (measurable_mul_const _) cont.measurable,
      Measure.map_map cont.measurable (measurable_mul_const _)]
    · simp [comp_def, ea]
    all_goals exact cont.aemeasurable
  have e₃ : (c * c) • μ.map θ = μ.map θ := by
    rw [mul_smul, ← e₂, ← Measure.map_smul, ← e₁, ← map_right_mul]
    · simp
    all_goals fun_prop
  obtain ⟨C, hC, nhd⟩ := exists_compact_mem_nhds (1 : G k n)
  have := eq_one_of_mul hH h' hC nhd (c := c * c) (by rw [← Measure.coe_nnreal_smul_apply, e₃])
  have : c = 1 := by simpa using congrArg NNReal.sqrt this
  simp [e, this]

theorem Uni_induction {P : G k n → Prop} {u : G k n} (hu : u ∈ Uni k n) (one : P 1)
    (step : ∀ (a : Root n) g, P g → P (elem a.2.ne (u a.1.1 a.1.2) * g)) : P u := by
  suffices ∀ s : Finset (Root n), P (ofRoots fun a => if a ∈ s then u a.1.1 a.1.2 else 0) by
    simpa [ofRoots_eq hu] using this .univ
  intro s
  induction s using Finset.induction_on_max_value (fun a : Root n => a.1.1) with
  | empty =>
    convert one
    exact ext_Uni (ofRoots_mem _) (one_mem _) fun a => by simp [a.2.ne]
  | insert a s ha max ih =>
    convert step a _ ih using 1
    refine ext_Uni (ofRoots_mem _) (mul_mem (elem_mem_Uni _ a.2 _) (ofRoots_mem _)) fun b => ?_
    rw [mul_apply_root (elem_mem_Uni _ a.2 _) (ofRoots_mem _), ofRoots_root, ofRoots_root, Finset.sum_eq_zero]
    · by_cases e : b = a
      · simp [e, ha, coe_elem, a.2.ne]
      · have : ¬(a.1.1 = b.1.1 ∧ a.1.2 = b.1.2) := fun h => e (Subtype.ext (Prod.ext h.1 h.2)).symm
        simp [e, coe_elem, b.2.ne, Matrix.single_apply_of_ne _ _ _ _ _ this]
    · intro l hl
      rw [Finset.mem_Ioo] at hl
      by_cases e : a.1.2 = l
      · refine mul_eq_zero_of_right _ ?_
        rw [ofRoots_apply, dite_eq_left hl.2, ite_eq_right fun h => (max _ h).not_gt (a.2.trans_eq e)]
      · simp [coe_elem, hl.1.ne, e]

theorem IsOver.unimodular_self [IsImaginaryQuadratic k] (h : IsOver A H) (tr : ∀ g ∈ H, transp g ∈ H)
    (conj : ∀ a ∈ real k n, ∀ g ∈ H, a * g * a⁻¹ ∈ H)
    (dec : ∀ g ∈ H, ∃ u ∈ unipotent k n ∩ H, ∃ t, ∃ κ ∈ ↑(Kmax k n) ∩ H, g = u * torus t * κ) : Unimodular H := by
  have hH := h.sub
  refine unimodular_of_map hH hH.isHaar fun g hg => ?_
  obtain ⟨u, hu, t, κ, hκ, rfl⟩ := dec g hg
  have ht : torus t ∈ H := by simpa using hH.mul_mem (hH.inv_mem hu.2) (hH.mul_mem hg (hH.inv_mem hκ.2))
  have e₁ := map_right_of_involution hH hH.isHaar ht invTranspose₃ continuous_invTranspose invTranspose_invTranspose₁₂ (fun g hg => tr _ (hH.inv_mem hg)) (by
    rw [invTranspose_eq, ← map_inv]
    exact Units.ext (Matrix.diagonal_transpose _))
  suffices (haarOn H).map (· * u) = haarOn H by
    rw [map_right_mul, map_right_mul, this, e₁, map_mul_right_of_mem_maximalCompact hH hH.isHaar hκ.2 hκ.1]
  refine Uni_induction (P := fun u => (haarOn H).map (· * u) = haarOn H) hu.1 (by simp) fun a g ih => ?_
  obtain ⟨s, hs⟩ : ∃ s : Fin n → (Adele k)ˣ, s = fun i => if i = a.1.1 then -1 else 1 := ⟨_, rfl⟩
  have sq : torus s * torus s = 1 := by
    rw [← map_mul, ← map_one torus]
    exact congrArg _ (funext fun i => by by_cases e : i = a.1.1 <;> simp [hs, e])
  have mem : elem a.2.ne (u a.1.1 a.1.2) ∈ H := (h.mem _ (elem_mem_Uni _ a.2 _)).2 fun i j l => by
    rw [coe_elem, Matrix.add_apply, Matrix.one_apply_ne l.ne, zero_add, Matrix.single_apply]
    split_ifs
    exacts [(h.mem u hu.1).1 hu.2 _ _ a.2, zero_mem _]
  refine (map_right_mul ..).trans (.trans (congrArg _ ?_) ih)
  refine map_right_of_involution hH hH.isHaar mem (MulAut.conj (torus s)).toMonoidHom
    (show Continuous fun g => torus s * g * (torus s)⁻¹ by fun_prop) (fun g => ?_) (conj _ (torus_mem_real.2 fun i => ?_)) ?_
  · change (MulAut.conj (torus s) * MulAut.conj (torus s)) g = g
    rw [← map_mul, sq]
    simp
  · by_cases e : i = a.1.1 <;> simp [hs, e]
  · change torus s * _ * (torus s)⁻¹ = _
    rw [torus_mul_elem, mul_inv_cancel_right]
    change _ = Units.mk _ _ _ _
    simp [hs, a.2.ne', elem]

end AutomorphicGLn.Family.IwasawaMeasure
