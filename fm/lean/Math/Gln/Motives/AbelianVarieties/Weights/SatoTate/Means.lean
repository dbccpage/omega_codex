import Mathlib

noncomputable section
namespace Weights.SatoTate
open Filter Topology Finset Real MeasureTheory

theorem drop_log {ι : Type} {N : ι → ℕ} (h2 : ∀ i, 2 ≤ N i) {s : ℕ → Finset ι} (hs : ∀ x i, i ∈ s x ↔ N i ≤ x)
    (pnt : Tendsto (fun x : ℕ => (∑ i ∈ s x, log (N i)) / x) atTop (𝓝 1)) {b : ι → ℂ} {B : ℝ} (hB : ∀ i, ‖b i‖ ≤ B)
    {m : ℂ} (h : Tendsto (fun x : ℕ => (∑ i ∈ s x, b i * (log (N i) : ℝ)) / x) atTop (𝓝 m)) :
    Tendsto (fun x : ℕ => (∑ i ∈ s x, b i) / (s x).card) atTop (𝓝 m) := by
  classical
  have l2 (i) : log 2 ≤ log (N i) := log_le_log two_pos (mod_cast h2 i)
  have l0 : 1 / 2 < log 2 := by linarith [log_two_gt_d9]
  have N0 (i) : (0 : ℝ) < N i := Nat.cast_pos.2 (by linarith [h2 i])
  have lx {x i} (hi : i ∈ s x) : log (N i) ≤ log x := log_le_log (N0 i) (mod_cast (hs x i).1 hi)
  have key : Tendsto (fun x : ℕ => (∑ i ∈ s x, (log x - log (N i))) / x) atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun a ha => .of_forall fun x => ha.trans_le
      (div_nonneg (sum_nonneg fun i hi => sub_nonneg.2 (lx hi)) x.cast_nonneg), fun ε ε0 => ?_⟩
    obtain ⟨a, a0, a1, ha⟩ : ∃ a : ℝ, 0 < a ∧ a < 1 ∧ (1 + ε / 4) * a = 1 :=
      ⟨(1 + ε / 4)⁻¹, by positivity, inv_lt_one_of_one_lt₀ (by linarith), mul_inv_cancel₀ (by positivity)⟩
    have ch : ∀ᶠ x : ℕ in atTop, ∑ i ∈ s x, log (N i) ≤ 2 * x := by
      filter_upwards [pnt.eventually (ge_mem_nhds one_lt_two), eventually_gt_atTop 0] with x h x0
      exact (div_le_iff₀ (Nat.cast_pos.2 x0)).1 h
    have ty : Tendsto (fun x : ℕ => ⌊(x : ℝ) ^ a⌋₊) atTop atTop :=
      tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop a0).comp tendsto_natCast_atTop_atTop)
    filter_upwards [ch, ty.eventually ch, eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually
      ((isLittleO_log_rpow_atTop (sub_pos.2 a1)).bound (show 0 < ε / 16 by positivity))] with x h1 h2 x0 h3
    have X0 : (0 : ℝ) < x := Nat.cast_pos.2 x0
    have L0 : 0 ≤ log x := log_natCast_nonneg x
    rw [norm_of_nonneg L0, norm_of_nonneg (by positivity)] at h3
    set y := ⌊(x : ℝ) ^ a⌋₊
    have cy : ((s y).card : ℝ) ≤ 4 * (x : ℝ) ^ a := by
      have := card_nsmul_le_sum (s y) _ _ fun i _ => l0.le.trans (l2 i)
      rw [nsmul_eq_mul] at this
      linarith [show (y : ℝ) ≤ (x : ℝ) ^ a from Nat.floor_le (by positivity)]
    have each (i) : log x - log (N i) ≤ ε / 4 * log (N i) + if i ∈ s y then log x else 0 := by
      have := l2 i
      split_ifs with hi
      · nlinarith
      · have := log_le_log (by positivity) (Nat.lt_of_floor_lt (not_le.1 (mt (hs y i).2 hi))).le
        rw [log_rpow X0] at this
        have := mul_le_mul_of_nonneg_left this (show 0 ≤ 1 + ε / 4 by positivity)
        rw [← mul_assoc, ha] at this
        linarith
    have t := sum_le_sum fun i (_ : i ∈ s x) => each i
    rw [sum_add_distrib, ← mul_sum, sum_ite_mem, sum_const, nsmul_eq_mul] at t
    have c : ((s x ∩ s y).card : ℝ) * log x ≤ 4 * (x : ℝ) ^ a * (ε / 16 * (x : ℝ) ^ (1 - a)) :=
      mul_le_mul (le_trans (mod_cast card_le_card inter_subset_right) cy) h3 L0 (by positivity)
    rw [mul_mul_mul_comm, ← rpow_add X0, add_sub_cancel, rpow_one] at c
    rw [div_lt_iff₀ X0]
    nlinarith [mul_pos ε0 X0]
  have gen {b : ι → ℂ} {B : ℝ} (hB : ∀ i, ‖b i‖ ≤ B) {m : ℂ}
      (h : Tendsto (fun x : ℕ => (∑ i ∈ s x, b i * (log (N i) : ℝ)) / x) atTop (𝓝 m)) :
      Tendsto (fun x : ℕ => (∑ i ∈ s x, b i) * ((log x : ℝ) / x)) atTop (𝓝 m) := by
    have : Tendsto (fun x : ℕ => (∑ i ∈ s x, b i * (log x - log (N i) : ℝ)) / x) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun x => ?_) (by simpa only [mul_zero] using key.const_mul B)
      rw [norm_div, Complex.norm_natCast, ← mul_div_assoc, mul_sum]
      refine div_le_div_of_nonneg_right (norm_sum_le_of_le _ fun i hi => ?_) x.cast_nonneg
      rw [norm_mul, Complex.norm_of_nonneg (sub_nonneg.2 (lx hi))]
      exact mul_le_mul_of_nonneg_right (hB i) (sub_nonneg.2 (lx hi))
    refine (add_zero m ▸ h.add this).congr fun x => ?_
    rw [← add_div, ← sum_add_distrib, ← mul_div_assoc, sum_mul]
    congr 2 with i
    rw [Complex.ofReal_sub]; ring
  have one := gen (b := fun _ => 1) (B := 1) (by simp) (m := 1) (by
    simpa only [Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast, Complex.ofReal_one, one_mul]
      using pnt.ofReal)
  refine (div_one m ▸ (gen hB h).div one one_ne_zero).congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x x1
  rw [Pi.div_apply, sum_const, nsmul_one]
  exact mul_div_mul_right _ _ (div_ne_zero (Complex.ofReal_ne_zero.2 (log_pos (mod_cast x1)).ne')
    (Nat.cast_ne_zero.2 (by omega)))

theorem weyl {ι X Y : Type} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ] (c : C(Y, X))
    (s : ℕ → Finset ι) (u : ι → X) (A : Set C(X, ℂ)) (sep : ∀ x y, x ≠ y → ∃ f ∈ A, f x ≠ f y)
    (h : ∀ f ∈ Submonoid.closure (A ∪ star A),
      Tendsto (fun x => (∑ i ∈ s x, f (u i)) / (s x).card) atTop (𝓝 (∫ y, f (c y) ∂μ))) (f : C(X, ℂ)) :
    Tendsto (fun x => (∑ i ∈ s x, f (u i)) / (s x).card) atTop (𝓝 (∫ y, f (c y) ∂μ)) := by
  have int (f : C(X, ℂ)) : Integrable (fun y => f (c y)) μ :=
    (f.comp c).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have alg (g) (hg : g ∈ StarAlgebra.adjoin ℂ A) :
      Tendsto (fun x => (∑ i ∈ s x, g (u i)) / (s x).card) atTop (𝓝 (∫ y, g (c y) ∂μ)) := by
    replace hg : g ∈ Submodule.span ℂ (Submonoid.closure (A ∪ star A) : Set C(X, ℂ)) := by
      rw [← StarAlgebra.adjoin_eq_span]; exact hg
    induction hg using Submodule.span_induction with
    | mem f hf => exact h f hf
    | zero => simp
    | add f g _ _ hf hg => simpa [sum_add_distrib, add_div, integral_add (int f) (int g)] using hf.add hg
    | smul a f _ hf => simpa [← mul_sum, mul_div_assoc, integral_const_mul] using hf.const_mul a
  have dense := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints (StarAlgebra.adjoin ℂ A)
    fun x y ne => let ⟨f, hf, e⟩ := sep x y ne; ⟨f, ⟨f, StarAlgebra.subset_adjoin ℂ A hf, rfl⟩, e⟩
  refine Metric.tendsto_nhds.2 fun ε ε0 => ?_
  obtain ⟨g, hg, d⟩ := Metric.mem_closure_iff.1
    (show f ∈ (StarAlgebra.adjoin ℂ A).topologicalClosure by rw [dense]; trivial) (ε / 3) (by positivity)
  have near (x) : ‖f x - g x‖ ≤ ε / 3 := by rw [← dist_eq_norm]; exact (ContinuousMap.dist_apply_le_dist x).trans d.le
  filter_upwards [Metric.tendsto_nhds.1 (alg g hg) (ε / 3) (by positivity)] with x hx
  have a : dist ((∑ i ∈ s x, f (u i)) / (s x).card) ((∑ i ∈ s x, g (u i)) / (s x).card) ≤ ε / 3 := by
    rw [dist_eq_norm, ← sub_div, ← sum_sub_distrib, norm_div, Complex.norm_natCast]
    refine div_le_of_le_mul₀ (by positivity) (by positivity) ((norm_sum_le_of_le _ fun i _ => near (u i)).trans ?_)
    rw [sum_const, nsmul_eq_mul, mul_comm]
  have b : dist (∫ y, g (c y) ∂μ) (∫ y, f (c y) ∂μ) ≤ ε / 3 := by
    rw [dist_comm, dist_eq_norm, ← integral_sub (int f) (int g)]
    simpa using norm_integral_le_of_norm_le_const (μ := μ) (.of_forall fun y => near (c y))
  exact (dist_triangle4 _ _ _ _).trans_lt ((add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt a hx) b).trans_eq (by ring))

end Weights.SatoTate
