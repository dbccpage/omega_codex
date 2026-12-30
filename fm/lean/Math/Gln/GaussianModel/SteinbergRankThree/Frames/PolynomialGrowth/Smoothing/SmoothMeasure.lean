import Gln.GaussianModel.SteinbergRankThree.Frames.TightSystems.Balls.RealRepresentation

namespace SteinbergRankThree
open Maass Divisor Filter Topology MeasureTheory Set

variable {G : HaarGroup}

theorem Smooth.integral_translate_le {α β γ : Profile G} (m : Margin β α γ) (l : β ≤ γ) {g} (p : 0 < α g) {f : G → ℝ} (c : Continuous f)
    (b : ∀ x, f x ∈ Icc 0 1) : ∫ x, β x ^ 2 * f (x * g) ≤ (∫ x, β x ^ 2 * f x) + (γ.area - β.area) := by
  have i (ψ : Profile G) : Integrable fun x => ψ x ^ 2 * f x :=
    ψ.integrable_sq.mul_bdd (c := 1) c.aestronglyMeasurable (.of_forall fun x => (abs_of_nonneg (b x).1).trans_le (b x).2)
  trans ∫ x, γ x ^ 2 * f x
  · rw [← integral_mul_right_eq_self (fun x => γ x ^ 2 * f x) g]
    refine integral_mono_of_nonneg (.of_forall fun x => mul_nonneg (sq_nonneg _) (b _).1) ((i γ).comp_mul_right g) (.of_forall fun x => ?_)
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (β.nonneg x) ?_ 2) (b _).1
    exact (β.nonneg x).eq_or_lt.elim (· ▸ γ.nonneg _) fun q => (le_add_of_nonneg_right p.le).trans (m x g q p)
  rw [← sub_le_iff_le_add', area, area, ← integral_sub (i γ) (i β), ← integral_sub γ.integrable_sq β.integrable_sq]
  exact integral_mono ((i γ).sub (i β)) (γ.integrable_sq.sub β.integrable_sq) fun x => by
    nlinarith [pow_le_pow_left₀ (β.nonneg x) (Divisor.le_def.1 l x) 2, (b x).2]

theorem HasBalls.exists_measure (h : HasBalls G) {V : Set G} (v : V ∈ 𝓝 1) : ∃ (μ : Measure G) (C : ℕ), IsProbabilityMeasure μ ∧ (∀ᵐ g ∂μ, g ∈ V) ∧
    ∀ U ∈ thin G, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ α ∈ U, ε ^ C ≤ α.area ∧ ∀ g, 0 < α g → ∀ f : G → ℝ, Continuous f → (∀ x, f x ∈ Icc 0 1) →
      ∫ x, f (x * g) ∂μ ≤ ∫ x, f x ∂μ + ε ^ 2 / 2 := by
  obtain ⟨C, h⟩ := h
  obtain ⟨β, h, z, s⟩ := (h.and_eventually (q := fun β : Profile G => β ≠ 0 ∧ ∀ g, β g ≠ 0 → g ∈ V)
    (eventually_thin.2 ⟨V, v, 1, one_pos, fun β z s _ => ⟨z, fun g n => s (show β g ≠ 0 from n)⟩⟩)).exists
  have p := area_pos.2 z
  let d (x) := (β x ^ 2 / β.area).toNNReal
  have m : Measurable d := by have := β.continuous; fun_prop
  have e (f : G → ℝ) : ∫ x, f x ∂volume.withDensity (d ·) = (∫ x, β x ^ 2 * f x) / β.area := by
    rw [integral_withDensity_eq_integral_smul m, ← integral_div]
    congr with x
    rw [NNReal.smul_def, Real.coe_toNNReal _ (by positivity), smul_eq_mul]; ring
  refine ⟨volume.withDensity (d ·), 3 * C, isProbabilityMeasure_iff_real.2 ?_,
    (ae_withDensity_iff m.coe_nnreal_ennreal).2 (.of_forall fun g n => s g fun z => by simp [d, z] at n), fun U u => ?_⟩
  · exact Eq.trans (by simpa [area] using e fun _ => 1) (div_self p.ne')
  have t : Tendsto (fun ε : ℝ => ε ^ 3) (𝓝[>] 0) (𝓝[>] 0) :=
    ((continuous_pow 3).tendsto' 0 0 (by simp)).inf (tendsto_principal_principal.2 fun _ p => pow_pos (M₀ := ℝ) p 3)
  filter_upwards [t.eventually (h U u univ univ_mem), Balls.eventually_mul_le 2 p] with ε ⟨α, u, γ, m, l, _, a, k⟩ small
  refine ⟨α, u, by rwa [pow_mul], fun g q f c b => ?_⟩
  rw [e, e, div_add' _ _ _ p.ne']; gcongr
  nlinarith [Smooth.integral_translate_le m l q c b, mul_le_mul_of_nonneg_left small (sq_nonneg ε)]

end SteinbergRankThree
