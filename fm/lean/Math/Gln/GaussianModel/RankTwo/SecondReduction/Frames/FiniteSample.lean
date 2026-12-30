import Gln.GaussianModel.RankTwo.SecondReduction.Frames.DensityForPieces
import Gln.GaussianModel.RankTwo.Foundations.Weights.LawOfLargeNumbersSample
import Gln.GaussianModel.RankTwo.Foundations.Weights.Measure

noncomputable section
namespace RankTwoForms.Integers.Frames
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Filter Topology MeasureTheory Finset

variable {K : Lin} [Tensor K] [ValuedField K] {P P' κ : Type} [Finite κ] {c d θ ε η : ℝ} {M Y : K.Mod κ}

theorem length_le_add_mul_excess (p : 0 ≤ θ) (t : twist θ M ≤ Y) (i : Y ≤ M) (b : M ≲ ball 0) (J J' : K.Sub κ) : len M (Y ⊔ sub J) ≤ len M (Y ⊔ sub J') + θ * exc J' J := by
  have v : M ≲ Y := ⟨_, t⟩
  grw [len_triangle M ((Y ⊔ sub J') ⊓ M) (Y ⊔ sub J), len_inf', sup_inf_assoc_of_le _ i, sup_comm Y (_ ⊓ M), len_sup_of_le le_sup_left,
    len_le_of_sub_le (Y := sub J' ⊓ M) (Z := Y ⊔ sub J) p (le_sup_of_le_left (((twist θ).mono inf_le_right).trans t)) le_sup_right]
  gcongr; simp

theorem lipschitz_len (p : 0 < θ) (t : twist θ M ≤ Y) (i : Y ≤ M) (b : M ≲ ball 0) : LipschitzWith 1 fun J => len M (Y ⊔ sub J) / θ :=
  .of_le_add fun J J' => by grw [length_le_add_mul_excess p.le t i b J J', excess_le_dist₂, dist_comm, add_div, mul_div_cancel_left₀ _ p.ne']

theorem exists_sample_lipschitz {X : Type*} [MetricSpace X] [MeasurableSpace P] (μ : Measure P) [IsProbabilityMeasure μ] {J : P → X} (m : StronglyMeasurable J)
    (b : ∀ x y : X, dist x y ≤ c) (e : 0 < ε) : ∃ n > 0, ∃ y : Fin n → P, ∀ f : X → ℝ, LipschitzWith 1 f → (∀ x, |f x| ≤ c) →
      |(∑ j, f (J (y j))) / n - Weight.ofMeasure μ fun z => f (J z)| ≤ ε := by
  classical
  have e' : 0 < ε / 4 := by positivity
  have meas (k) : AEStronglyMeasurable (fun z => dist (m.approx k z) (J z)) μ := ((m.approx k).stronglyMeasurable.dist m).aestronglyMeasurable
  obtain ⟨k, near⟩ := ((tendsto_integral_of_dominated_convergence (fun _ => c) meas (integrable_const c) (fun _ => .of_forall fun _ => by simpa using b _ _)
    (.of_forall fun z => tendsto_iff_dist_tendsto_zero.1 (m.tendsto_approx z))).eventually_le_const (u := ε / 4) (by simpa)).exists
  have bdd : Bdd fun z => dist (m.approx k z) (J z) := .of_mem fun _ => ⟨dist_nonneg, b ..⟩
  rw [← Weight.ofMeasure_apply (bdd.integrable (meas k))] at near
  generalize m.approx k = s at near bdd
  obtain ⟨δ, ⟨small, d, l⟩⟩ := ((((continuous_const_mul (#s.range * c)).tendsto' 0 0 (by simp)).eventually_le_const e' |>.filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsGT e')).exists
  obtain ⟨n, p, y, h⟩ := (Weight.ofMeasure μ).exists_sample (fun (a : Option s.range) z => a.elim (dist (s z) (J z)) fun a => if s z = a then 1 else 0) d
    fun a => by cases a; exacts [bdd, .ite _ (.const _) (.const _)]
  refine ⟨n, p, y, fun f lip bf => ?_⟩
  have : NeZero n := ⟨p.ne'⟩
  have mean (F : P → ℝ) : (∑ j, F (y j)) / n = (Weight.uniform (Fin n)).map y F := by simp [Weight.uniform_apply]
  rw [mean fun z => f (J z)]
  have h₀ := h none
  have h₁ (a) (i : a ∈ s.range) := h (some ⟨a, i⟩)
  simp only [Option.elim, mean fun z => dist (s z) (J z), fun a => mean fun z => if s z = a then 1 else 0] at h₀ h₁
  generalize (Weight.uniform (Fin n)).map y = v, Weight.ofMeasure μ = w at h₀ h₁ near ⊢
  have A (w : Weight P) : |∑ a ∈ s.range, (f a * w fun z => if s z = a then 1 else 0) - w fun z => f (J z)| ≤ w fun z => dist (s z) (J z) := by
    have : Bdd fun z => f (s z) - f (J z) := .sub ⟨c, fun _ => bf _⟩ ⟨c, fun _ => bf _⟩
    simp only [← w.const_mul, ← w.map_sum, ← w.map_sub, mul_ite, mul_one, mul_zero, sum_ite_eq, s.mem_range_self, ite_true]
    exact (w.abs_le this).trans (w.mono (fun z => by simpa [Real.dist_eq] using lip.dist_le_mul (s z) (J z)) this.abs bdd)
  have B := (abs_sum_le_sum_abs ..).trans (sum_le_card_nsmul s.range
    (fun a => |f a * ((v fun z => if s z = a then 1 else 0) - w fun z => if s z = a then 1 else 0)|) (c * δ) fun a i =>
    (abs_mul ..).trans_le (mul_le_mul (bf a) (h₁ a i).le (abs_nonneg _) ((abs_nonneg _).trans (bf a))))
  simp only [mul_sub, sum_sub_distrib, nsmul_eq_mul] at B
  have := A v; have := A w
  grind

end RankTwoForms.Integers.Frames
