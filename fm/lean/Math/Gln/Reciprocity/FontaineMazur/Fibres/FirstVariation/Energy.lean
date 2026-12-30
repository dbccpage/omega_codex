import Gln.Reciprocity.FontaineMazur.Fibres.FirstVariation.Defs
import Gln.Reciprocity.FontaineMazur.Fibres.LargeFibres
import Gln.Reciprocity.FontaineMazur.Ground.Slope.Integral
import Gln.Reciprocity.FontaineMazur.Ground.Product.WeightLaw.Basic

noncomputable section

open Finset MetricLattice RealFiltration MeasureTheory
open scoped BigOperators RealInnerProductSpace

namespace FontaineMazurTheory.Fibres

open Bundle

section

variable {Λ : DepthSpace} {W : Bundle Λ} {y : RealFiltration W.Sub} {a c : ℝ}

def above (y : RealFiltration W.Sub) (c : ℝ) : ℝ := relVal y (const c)

theorem above_eq (y : RealFiltration W.Sub) (c : ℝ) : above y c = y.mean - (y ⊓ const c).mean := rfl

theorem above_nonneg (y : RealFiltration W.Sub) (c : ℝ) : 0 ≤ above y c := relVal_nonneg _ _

theorem above_le_add (dim : W.dim = 1) (y : RealFiltration W.Sub) (le : a ≤ c) : above y a ≤ above y c + (c - a) := by
  have := relVal_triangle y (const c) (const a)
  rwa [relVal_of_ge (const_mono le), val_eq_mean, val_eq_mean, mean_const_of dim, mean_const_of dim] at this

theorem above_le_one (dim : W.dim = 1) (le : y ≤ const 0) (hc : -1 ≤ c) : above y c ≤ 1 := by
  refine (relVal_mono le (const_mono hc)).trans ?_
  rw [relVal_of_ge (const_mono (by norm_num))]
  simp [val_eq_mean, mean_const_of dim]

theorem slopeExcess_eq_above [W.IsNeutral] (Y : W.Lat) {l : ℝ} (pos : 0 < l) (c : ℝ) :
    slopeExcess Y.deg ⊥ ⊤ (l * c) = l * above (l⁻¹.toNNReal • Y.hn) c := by
  rw [slopeExcess_eq_integral _ .bot_top, ← inv_mul_eq_iff_eq_mul₀ pos.ne', ← smul_eq_mul,
    ← integral_comp_mul_left_Ioi _ _ pos, above_eq, mean_sub_mean_eq_integral, ← integral_indicator measurableSet_Ioi]
  congr 1 with t
  simp only [step_inf, step_const, step_inv_smul pos, Lat.step_harderNarasimhan, Set.indicator_apply, Set.mem_Ioi]
  split_ifs <;> first | (simp; done) | (exfalso; grind)

theorem energy_eq_integral (ge : const (-1) ≤ y) (le : y ≤ const 0) :
    energy y = ∫ t in (0 : ℝ)..1, t * val (y.step (t - 1)) := by
  have := ((y.translate 1).integral_primitive_law (w := fun a => a) continuous_id (y.translate 1).integrable_mul).2
  simp only [integral_id, zero_pow two_ne_zero, sub_zero, integral_div, integral_sq_law] at this
  rw [energy, this, intervalIntegral.integral_of_le zero_le_one, ← integral_indicator measurableSet_Ioc]
  congr 1 with t
  rcases le_or_gt t 0 with h | h
  · simp [layerCakeIntegrand, step_translate, h, h.not_gt, const_le_iff.1 ge (t - 1) (by linarith)]
  rcases le_or_gt t 1 with h' | h'
  · simp [layerCakeIntegrand, step_translate, h, h', h.not_ge]
  · simp [layerCakeIntegrand, step_translate, h'.not_ge, h.not_ge, le_const_iff.1 le (t - 1) (by linarith)]

theorem energy_sub_sum_mem (dim : W.dim = 1) (ge : const (-1) ≤ y) (le : y ≤ const 0) {α : ℝ} {m : ℕ}
    (hα : 0 ≤ α) (hm : m * α ≤ 1) :
    energy y - α * ∑ i ∈ range m, above y (i * α + α - 1) ∈ Set.Icc 0 (α + (1 - m * α)) := by
  have anti : Antitone fun t => val (y.step (t - 1)) := fun _ _ h => val_mono (y.antitone_step (by linarith))
  have int (s t : ℝ) : IntervalIntegrable (fun t => t * val (y.step (t - 1))) volume s t :=
    anti.intervalIntegrable.continuousOn_mul continuousOn_id
  let F (t : ℝ) := (∫ s in (0 : ℝ)..t, s * val (y.step (s - 1))) + t * above y (t - 1)
  have step {s t : ℝ} (h : s ≤ t) : F t - F s ∈ Set.Icc ((t - s) * above y (t - 1)) ((t - s) * above y (s - 1)) := by
    have e : ∫ u in s..t, val (y.step (u - 1)) = above y (s - 1) - above y (t - 1) := by
      rw [intervalIntegral.integral_comp_sub_right fun u => val (y.step u), ← mean_inf_const_sub y (by linarith),
        above_eq, above_eq]; ring
    have h₁ := intervalIntegral.integral_mono_on h (anti.intervalIntegrable.const_mul s) (int s t)
      fun u hu => mul_le_mul_of_nonneg_right hu.1 (CompleteMetricLattice.val_nonneg _)
    have h₂ := intervalIntegral.integral_mono_on h (int s t) (anti.intervalIntegrable.const_mul t)
      fun u hu => mul_le_mul_of_nonneg_right hu.2 (CompleteMetricLattice.val_nonneg _)
    rw [intervalIntegral.integral_const_mul, e] at h₁ h₂
    have := intervalIntegral.integral_interval_sub_left (int 0 t) (int 0 s)
    constructor <;> simp only [F] <;> linarith
  have sum (k : ℕ) : F (k * α) - α * ∑ i ∈ range k, above y (i * α + α - 1) ∈ Set.Icc 0 (k * α * α) := by
    induction k with
    | zero => simp [F]
    | succ k ih =>
      have h := step (le_add_of_nonneg_right (a := k * α) hα)
      have := mul_le_mul_of_nonneg_left (above_le_add dim y (by linarith : k * α - 1 ≤ k * α + α - 1)) hα
      rw [sum_range_succ, Nat.cast_succ, add_one_mul]
      constructor <;> linarith [ih.1, ih.2, h.1, h.2]
  have zero : above y (1 - 1) = 0 := by rwa [sub_self, above, relVal_eq_zero_iff]
  have last := step hm
  rw [show F 1 = energy y by simp only [F, zero, energy_eq_integral ge le]; ring, zero] at last
  have := mul_le_mul_of_nonneg_left (above_le_one dim le (c := m * α - 1) (by simp; positivity)) (sub_nonneg.2 hm)
  constructor <;> linarith [(sum m).1, (sum m).2, last.1, last.2, mul_le_mul_of_nonneg_left hm hα]

theorem energy_inv_smul (dim : W.dim = 1) {l : ℝ} (pos : 0 < l) (y : RealFiltration W.Sub) :
    energy (l⁻¹.toNNReal • y) = ‖y‖ ^ 2 / (2 * l ^ 2) + y.mean / l + 1 / 2 := by
  rw [energy, ← EuclideanCone.inner_self, inner_translate, EuclideanCone.inner_comm, inner_translate,
    mean_translate_of dim, mean_smul, CatZeroCone.inner_smul_left, EuclideanCone.inner_smul_right,
    EuclideanCone.inner_self, Real.coe_toNNReal _ (by positivity)]
  ring

theorem energy_barycentre_sub_mem [W.IsNeutral] (dim : W.dim = 1) {ι : Type*} {s t : Finset ι} {d : ι → Λ}
    {x x' : ι → RealFiltration W.Sub} (apart : Depth.Apart s d) (sub : t ⊆ s)
    (old : ∀ i ∈ s, i ∉ t → x' i = x i) (zero : ∀ i ∈ t, x i = 0) (norm : ∀ i ∈ t, ‖x' i‖ ≤ 1) {l : ℝ} (pos : 0 < l) :
    energy (l⁻¹.toNNReal • barycentre s d x') - energy (l⁻¹.toNNReal • barycentre s d x) -
      (∑ i ∈ t, pairing (d i) ((l⁻¹.toNNReal • barycentre s d x).translate 1) (x' i)) / l ∈
        Set.Icc 0 (((∑ i ∈ t, size (d i)) / l) ^ 2 / 2) := by
  have hd (i) (hi : i ∈ t) := apart.nonneg i (sub hi)
  have split (f : ι → RealFiltration W.Sub → ℝ) (h : ∀ i ∈ t, f i 0 = 0) :
      ∑ i ∈ s, f i (x' i) = ∑ i ∈ s, f i (x i) + ∑ i ∈ t, f i (x' i) := by
    rw [← sub_eq_iff_eq_add', ← sum_sub_distrib, ← sum_subset sub fun i hi not => by rw [old i hi not, sub_self]]
    exact sum_congr rfl fun i hi => by rw [zero i hi, h i hi, sub_zero]
  have hη := isBarycentre_barycentre apart x
  have hη' := isBarycentre_barycentre apart x'
  have means := split (fun i y => size (d i) * y.mean) (by simp)
  rw [← mean_barycentre apart, ← mean_barycentre apart] at means
  generalize barycentre s d x = η at hη means ⊢
  generalize barycentre s d x' = η' at hη' means ⊢
  have h₁ := hη.dist_sq_le hη'.htLE
  have h₂ := hη'.dist_sq_le hη.htLE
  rw [split (fun i => pairing (d i) _) fun i hi => pairing_zero_right (hd i hi) _] at h₁ h₂
  have lip : ∑ i ∈ t, pairing (d i) η' (x' i) - ∑ i ∈ t, pairing (d i) η (x' i) ≤
      (∑ i ∈ t, size (d i)) * dist η' η := by
    rw [← sum_sub_distrib, sum_mul]
    refine sum_le_sum fun i hi => (le_abs_self _).trans ((abs_pairing_sub_le (hd i hi) _ _ _ _).trans ?_)
    have := size_nonneg (hd i hi)
    grw [norm i hi]; simp
  rw [sum_congr rfl fun i hi => (pairing_translate_left (hd i hi) _ (x' i) 1).trans
    (by rw [pairing_smul_left (hd i hi)]), sum_add_distrib, ← mul_sum, ← mul_sum, energy_inv_smul dim pos,
    energy_inv_smul dim pos, Real.coe_toNNReal _ (by positivity), means]
  constructor
  · linear_combination (l⁻¹ ^ 2 / 2) * (h₂ + sq_nonneg (dist η η'))
  · linear_combination (l⁻¹ ^ 2 / 2) * (h₁ + 2 * lip + sq_nonneg (dist η' η - ∑ i ∈ t, size (d i)))

end

namespace Sections

variable {Λ : DepthSpace} {K : Type} [Fintype K] [Group K] {P : PrimeDepths Λ} {bad : Finset ℕ}
  {law : ℕ → K → ℝ} {V : PlaceDepths P bad law} {S W Q : Bundle Λ} {b θ Γ T x₀ : ℝ}
  {J : Jets V S b θ Γ T} {z : Marking K W} {centres : Finset ℝ} {τ : Tensor S W Q} {t : ℝ}
  {U : Q.Sub} {M : ℝ → Q.Sub} [W.IsNeutral] (H : Sections x₀ J z centres τ U M) (far : ∀ u ∈ J.cells, x₀ ≤ u)
include H far

theorem sum_above_le (ht : t ∈ levels θ) : ∑ u ∈ J.cells, J.share u * 𝔼 κ, above (eta V b z u κ) (t - 1) ≤
    val (τ.left (J.twist t) ⊓ U) + 14 * (Γ * θ) := by
  have le (u) (hu : u ∈ J.cells) : 𝔼 κ, above (eta V b z u κ) (t - 1) +
      𝔼 κ, ((eta V b z u κ).translate (5 * (Γ * θ)) ⊓ const (t - 1)).mean ≤ gridMean θ centres z + 6 * (Γ * θ) := by
    have := expect_le_expect (s := univ) fun κ _ => relVal_mono (le_translate_of_nonneg (eta V b z u κ)
      (by linarith [H.two_mul_le, H.pos] : 0 ≤ 5 * (Γ * θ))) (le_refl (const (t - 1)))
    simp only [above, relVal, val_eq_mean, mean_translate_of H.dim_eq, expect_sub_distrib, expect_add_distrib,
      Fintype.expect_const] at this ⊢
    linarith [H.mean_le u (far u hu)]
  have := sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (le u hu) (J.share_nonneg u hu)
  simp only [mul_add, sum_add_distrib, ← sum_mul, J.sum_share] at this
  linarith [H.le_val_add ht fun u hu => H.holds_eta (far u hu)]

theorem le_sum_val {v α : ℝ} {m : ℕ} (hv : ∀ u ≥ x₀, v ≤ 𝔼 κ, energy (eta V b z u κ)) (hα : 0 ≤ α)
    (hm : m * α ≤ 1 - 6 * θ) :
    v - (α + (1 - m * α)) - 14 * (Γ * θ) ≤ α * ∑ i ∈ range m, val (τ.left (J.twist (i * α + α)) ⊓ U) := by
  have one : m * α ≤ 1 := by linarith [H.pos]
  have le (u) (hu : u ∈ J.cells) : v - (α + (1 - m * α)) ≤
      α * ∑ i ∈ range m, 𝔼 κ, above (eta V b z u κ) (i * α + α - 1) := by
    have := expect_le univ_nonempty fun κ _ =>
      (energy_sub_sum_mem H.dim_eq (H.const_le_eta (far u hu) κ) (H.eta_le_zero u κ) hα one).2
    rw [expect_sub_distrib, ← mul_expect, expect_sum_comm] at this
    linarith [hv u (far u hu)]
  have h₁ := sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (le u hu) (J.share_nonneg u hu)
  have h₂ := mul_le_mul_of_nonneg_left (sum_le_sum (s := range m) fun i hi => H.sum_above_le far (t := i * α + α)
    ⟨by positivity, by
      have : (i + 1 : ℝ) ≤ m := by exact_mod_cast mem_range.1 hi
      nlinarith⟩) hα
  rw [sum_comm] at h₂
  simp only [← sum_mul, J.sum_share, mul_left_comm _ α, ← mul_sum] at h₁
  simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum] at h₂
  linarith [mul_le_mul_of_nonneg_left one (mul_pos H.conductor_pos H.pos).le]

end Sections

end FontaineMazurTheory.Fibres
