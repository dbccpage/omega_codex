import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.LabelledJetsOnChart

noncomputable section
namespace SteinbergForms.Filling.Cells
open Maass Filter Set Topology MeasureTheory
open Fintype (card)
open scoped Pointwise
variable {ι κ : Type} [Fintype ι] [Finite κ] {w : κ → ι → ℝ} {θ : κ → ℝ} {b : ι → ℝ} {c : ℝ}

theorem exists_shapes (σ : Scale) (p : 0 ≤ w) (q : ∀ k, 0 < θ k) (h : ∀ i, ∃ k, θ k ≤ w k i * b i) (m : c ∈ Ioc 0 1) :
    ∃ (F F' : σ → Finset (ι →₀ ℕ)), ∃ v ∈ Ioc 0 (∏ i, b i), Shapes F F' v (v * c ^ card ι) (card ι) ∧
      (∀ i J, J ∈ F i ↔ ∀ k, wt (w k) J < θ k * σ.N i) ∧ ∀ i J, J ∈ F' i ↔ ∀ k, wt (w k) J < θ k * (c * σ.N i) := by
  classical
  have box {x : ι → ℝ} {t} (o : 0 < t) (a : 0 ≤ x) (l : ∀ k, ∑ i, w k i * x i < θ k * t) (i) : x i ≤ b i * t := by
    obtain ⟨k, e⟩ := h i
    refine (lt_of_mul_lt_mul_left ((Finset.single_le_sum (fun i _ => mul_nonneg (p k i) (a i)) (Finset.mem_univ i)).trans_lt ((l k).trans_le ?_)) (p k i)).le
    grw [e, mul_assoc]
  let E (t : ℝ) : Finset (ι →₀ ℕ) := {J ∈ Finset.Iic (Finsupp.equivFunOnFinite.symm fun i => ⌊b i * t⌋₊) | ∀ k, wt (w k) J < θ k * t}
  have mem {t} (o : 0 < t) (J) : J ∈ E t ↔ ∀ k, wt (w k) J < θ k * t :=
    Finset.mem_filter.trans (and_iff_right_of_imp fun l => Finset.mem_Iic.2 fun i => Nat.le_floor (box o (fun _ => Nat.cast_nonneg _) l i))
  let U := ⋂ k, {x : ι → ℝ | ∑ i, w k i * x i < θ k}
  have u : IsOpen U := isOpen_iInter_of_finite fun _ => isOpen_lt (by fun_prop) continuous_const
  have z : 0 ∈ U := by simpa [U]
  have sub : Ici 0 ∩ U ⊆ Icc 0 b := fun x m => ⟨m.1, fun i => by simpa using box one_pos m.1 (by simpa [U] using m.2) i⟩
  have cv : Convex ℝ (Ici 0 ∩ U) := (convex_Ici 0).inter (convex_iInter fun k => convex_halfSpace_lt (dotProductBilin ℝ ℝ (w k)).isLinear _)
  have T : Tendsto (fun t => (E t).card / t ^ card ι) atTop (𝓝 (volume.real (Ici 0 ∩ U))) := by
    refine (tendsto_card_div_pow_atTop_volume' _ (isCompact_Icc.isBounded.subset sub) (measurableSet_Ici.inter u.measurableSet) (cv.addHaar_frontier _)
      fun x y a l => smul_set_subset_iff.2 fun v m => ⟨_, cv.smul_mem_of_zero_mem ⟨self_mem_Ici, z⟩ m
        ⟨div_nonneg a.le (a.le.trans l), div_le_one_of_le₀ l (a.le.trans l)⟩, by simp [smul_smul, mul_div_cancel₀ _ (a.trans_le l).ne']⟩).congr' ((eventually_gt_atTop 0).mono fun t o => ?_)
    have e (J : ι →₀ ℕ) : J ∈ E t ↔ t⁻¹ • (J · : ι → ℝ) ∈ U := by simp [mem o, U, wt, mul_left_comm _ t⁻¹, ← Finset.mul_sum, inv_mul_lt_iff₀' o]
    dsimp only; congr 2; rw [Nat.card_coe_set_eq, ← ncard_coe_finset]
    refine (BijOn.ncard_eq (s := E t) (t := Ici 0 ∩ U ∩ t⁻¹ • (Submodule.span ℤ (range (Pi.basisFun ℝ ι)) : Set (ι → ℝ)))
      (f := fun J : ι →₀ ℕ => t⁻¹ • (J · : ι → ℝ)) ⟨fun J m => ⟨⟨fun i => by dsimp; positivity, (e J).1 m⟩, smul_mem_smul_set ?_⟩,
      fun _ _ _ _ e => Finsupp.ext fun i => by simpa [o.ne'] using congrFun e i, ?_⟩).symm
    · exact (Module.Basis.mem_span_iff_repr_mem ..).2 fun i => ⟨J i, by simp⟩
    rintro _ ⟨⟨a, k⟩, x, m, rfl⟩
    choose J j using fun i => show ∃ n : ℕ, n = x i by
      obtain ⟨n, (e : n = x i)⟩ := (Module.Basis.mem_span_iff_repr_mem ..).1 m i
      lift n to ℕ using by simpa [← e, o] using a i
      exact ⟨n, e⟩
    exact ⟨Finsupp.equivFunOnFinite.symm J, by simpa [e, j] using k⟩
  have N (i : σ) : (0 : ℝ) < σ.N i := mod_cast (σ.base_pos i).trans_le (σ.base_le i)
  have N' (i) := mul_pos m.1 (N i)
  have low {t} (o : 0 < t) : IsLowerSet (E t : Set (ι →₀ ℕ)) := fun J I l m => (mem o _).2 fun k =>
    (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (Nat.cast_le.2 (l i)) (p k i)).trans_lt ((mem o _).1 m k)
  have t := (tendsto_natCast_atTop_atTop (R := ℝ)).comp σ.tendsto_N
  refine ⟨(E <| σ.N ·), (E <| c * σ.N ·), _, ⟨ENNReal.toReal_pos ?_ (measure_ne_top_of_subset sub measure_Icc_lt_top.ne), ?_⟩,
    ⟨(low <| N ·), (low <| N' ·), fun i J j => ?_, ?_, T.comp t, ((T.comp (t.const_mul_atTop m.1)).mul_const _).congr fun i => ?_⟩, (mem <| N ·), (mem <| N' ·)⟩
  · have o := isOpen_set_pi (finite_univ (α := ι)) fun _ _ => isOpen_Ioi (a := (0 : ℝ))
    exact fun e => (u.inter o).measure_ne_zero volume (mem_closure_iff.1 (by simp [closure_pi_set, Pi.le_def]) _ u z)
      (measure_mono_null (t := Ici 0 ∩ U) (fun x m => ⟨fun i => (m.2 i trivial).le, m.1⟩) e)
  · exact (measureReal_mono sub measure_Icc_lt_top.ne).trans ((Real.volume_Icc_pi_toReal (sub ⟨self_mem_Ici, z⟩).2).trans_le (by simp))
  · exact (mem (N i) _).2 fun k => ((mem (N' i) _).1 j k).trans_le (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (N i).le m.2) (q k).le)
  · exact ⟨⌈‖b‖⌉₊, fun i J j a => Nat.cast_le.1 ((box (N i) (fun _ => Nat.cast_nonneg _) ((mem (N i) _).1 j) a).trans (by
      grw [Nat.cast_mul, ← Nat.le_ceil, ← norm_le_pi_norm b a, ← Real.le_norm_self]))⟩
  have := m.1; simp only [Function.comp, mul_pow]; field_simp

end SteinbergForms.Filling.Cells
