import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

namespace RankTwoForms.Algebraicity₂.BlindNearClassOrthogonality
open Filter Topology MeasureTheory Set
open scoped RealInnerProductSpace

theorem exists_differences (C : ℝ) (k : ℕ) : ∃ N, ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (n) (V : Fin n → H), N < n → (∀ a, ‖V a‖ ≤ C) →
    ∃ a b : Fin k → Fin n, (∀ i, a i ≠ b i) ∧ ∀ s : Fin k → SignType, ‖∑ i, (s i : ℝ) • (V (a i) - V (b i))‖ ^ 2 ≤ k * ((C + C) ^ 2 + 2) := by
  induction k with
  | zero => exact ⟨0, fun _ _ _ _ _ _ _ => ⟨Fin.elim0, Fin.elim0, by simp⟩⟩
  | succ k h =>
  obtain ⟨N, h⟩ := h
  let R := √(k * ((C + C) ^ 2 + 2)) * C
  let B := Fintype.piFinset fun _ : Fin k → SignType => Finset.Icc ⌊-R⌋ ⌊R⌋
  refine ⟨max N B.card, fun H _ _ n V l v => ?_⟩
  obtain ⟨a, b, ne, h⟩ := h H n V (by omega) v
  let W (s : Fin k → SignType) := ∑ i, (s i : ℝ) • (V (a i) - V (b i))
  obtain ⟨x, -, y, -, xy, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := .univ) (t := B) (f := fun x s => ⌊⟪W s, V x⟫⌋) (by simp; omega)
    fun x _ => Fintype.mem_piFinset.2 fun s => Finset.mem_Icc.2 <| (abs_le.1 <| (abs_real_inner_le_norm ..).trans <|
      mul_le_mul (Real.le_sqrt_of_sq_le (h s)) (v x) (norm_nonneg _) (Real.sqrt_nonneg _)).imp (Int.floor_mono ·) (Int.floor_mono ·)
  refine ⟨Fin.cons x a, Fin.cons y b, by simp [Fin.forall_fin_succ, xy, ne], fun s => ?_⟩
  have i := abs_lt.1 (Int.abs_sub_lt_one_of_floor_eq_floor (congrFun e (s ·.succ)))
  have d := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_of_le (v x) (v y)) 2
  rw [Fin.sum_univ_succ, add_comm, norm_add_sq_real, inner_smul_right, norm_smul, inner_sub_right]
  simp only [Fin.cons_zero, Fin.cons_succ]
  cases s 0 <;> simp <;> linarith [h (s ·.succ), sq_nonneg (C + C)]

variable {T : Type} [MeasurableSpace T] {μ : Measure T}

theorem exists_event_near (ν : Measure ℝ) [IsFiniteMeasure ν] (r : ℝ) {ε : ℝ} (e : 0 < ε) : ∃ δ > 0, ∀ (T : Type) [MeasurableSpace T] (μ : Measure T)
    [IsFiniteMeasure μ] (f g : T → ℝ), Measurable f → μ.map f = ν → Integrable (f - g) μ → ∫ t, |f t - g t| ∂μ ≤ δ → μ.real ({t | f t < r} \ {t | g t < r}) ≤ 2 * ε := by
  have t := tendsto_measure_biInter_gt (μ := ν) (s := fun δ : ℝ => Ioo (r - δ) r) (a := 0) (by simp) (fun _ _ _ l => by gcongr) ⟨1, by simp⟩
  rw [show ⋂ δ > 0, Ioo (r - δ) r = ∅ from eq_empty_of_forall_notMem fun x h => by
    rw [mem_iInter₂] at h; simpa using h _ (sub_pos.2 (h _ e).2), measure_empty] at t
  obtain ⟨δ, l, d : 0 < δ⟩ := ((((ENNReal.tendsto_toReal (by simp)).comp t).eventually_lt_const e).and self_mem_nhdsWithin).exists
  refine ⟨δ * ε, by positivity, ?_⟩
  rintro T _ μ _ f g m rfl i h
  have k := le_of_mul_le_mul_left ((mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ => abs_nonneg _) i.abs δ).trans h) d
  replace l := (map_measureReal_apply m measurableSet_Ioo).ge.trans l.le
  refine (measureReal_mono fun t h => ?_).trans ((measureReal_union_le ..).trans ((add_le_add l k).trans (two_mul ε).ge))
  simp [le_abs] at h ⊢; grind

end RankTwoForms.Algebraicity₂.BlindNearClassOrthogonality
