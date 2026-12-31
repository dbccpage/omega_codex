import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Defs

noncomputable section
namespace SteinbergForms.Abelian
open MvPowerSeries MeasureTheory Filter Topology
open scoped ComplexOrder ComplexConjugate Real
set_option linter.unusedSectionVars false

variable {ι : Type} [Fintype ι] {f g : (ι → ℂ) → ℂ} {F : MvPowerSeries ι ℂ}

namespace Polydisc

instance instIsProbabilityMeasureUnitAddCircleVolume_gaussianModel_2 : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨by simp⟩

def turn (t : UnitAddCircle) : ℂ := t.toCircle

@[fun_prop] theorem continuous_turn : Continuous turn := continuous_subtype_val.comp AddCircle.continuous_toCircle
@[simp] theorem norm_turn (t) : ‖turn t‖ = 1 := Circle.norm_coe _
@[simp] theorem turn_ne (t) : turn t ≠ 0 := Circle.coe_ne_zero _

theorem integral_turn (g : ℂ → ℂ) (r : ℝ) : ∫ t, g (r * turn t) = Real.circleAverage g 0 r := by
  have := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1) (fun θ => g (circleMap 0 r θ)) Real.two_pi_pos.ne'
  rw [mul_zero, mul_one] at this
  rw [← UnitAddCircle.intervalIntegral_preimage 0, Real.circleAverage, ← this]
  simp [turn, AddCircle.toCircle_apply_mk, circleMap]

theorem integral_mean {g : ℂ → ℂ} (h : Differentiable ℂ g) : ∫ t, g (turn t) = g 0 := by
  simpa using (integral_turn g 1).trans (h.diffContOnCl.circleAverage)

theorem integral_kernel {g : ℂ → ℂ} (h : Differentiable ℂ g) {r : ℝ} {z : ℂ} (l : ‖z‖ < r) :
    ∫ t, r * turn t / (r * turn t - z) * g (r * turn t) = g z := by
  rw [integral_turn fun w => w / (w - z) * g w]
  simpa using h.diffContOnCl.circleAverage_smul_div (c := 0) (R := r) (w := z) (by simpa using l.trans_le (le_abs_self r))

theorem integral_pow (m n : ℕ) : ∫ t, turn t ^ m / turn t ^ n = if m = n then 1 else 0 := by
  split_ifs with h
  · simp [h]
  have e (t) : turn t ^ m / turn t ^ n = fourier ((m : ℤ) - n) t := by
    rw [fourier_apply, AddCircle.toCircle_zsmul, Circle.coe_zpow, zpow_sub₀ (Circle.coe_ne_zero _)]; rfl
  simp only [e]
  exact integral_eq_zero_of_add_right_eq_neg (fourier_add_half_inv_index (by omega) one_pos)

theorem integrable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {g : X → ℂ} (h : Continuous g) : Integrable g μ := h.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem formula (h : Differentiable ℂ f) {r : ℝ} {z : ι → ℂ} (l : ∀ i, ‖z i‖ < r) :
    ∫ t : ι → UnitAddCircle, (∏ i, r * turn (t i) / (r * turn (t i) - z i)) * f (fun i => r * turn (t i)) = f z := by
  classical
  let I (s : Finset ι) (t : ι → UnitAddCircle) := (∏ i ∈ s, r * turn (t i) / (r * turn (t i) - z i)) * f (s.piecewise (fun i => r * turn (t i)) z)
  have c (s) : Continuous (I s) := by
    refine (continuous_finsetProd _ fun i _ => Continuous.div (by fun_prop) (by fun_prop) fun t e => ?_).mul (h.continuous.comp (continuous_pi fun i => ?_))
    · have := l i; rw [← sub_eq_zero.1 e] at this; simp at this; exact this.not_ge (le_abs_self r)
    · by_cases m : i ∈ s <;> simp [m] <;> fun_prop
  suffices ∀ s, ∫ t, I s t = f z by simpa only [I, Finset.piecewise_univ] using this .univ
  intro s
  induction s using Finset.induction with
  | empty => simp [I]
  | insert j s n ih =>
    have e (t : ι → UnitAddCircle) : ∫ u, I (insert j s) (t + Pi.single j u) = I s t := by
      let w := s.piecewise (fun i => r * turn (t i)) z
      have k := integral_kernel (g := fun x => f (Function.update w j x)) (h.comp fun x => (hasDerivAt_update w j x).differentiableAt) (l j)
      rw [← integral_add_left_eq_self _ (t j), Function.update_eq_self_iff.2 (by simp [w, n] : z j = w j)] at k
      simp only [I]
      rw [show f (s.piecewise (fun i => r * turn (t i)) z) = _ from k.symm, ← integral_const_mul]
      congr 1; ext u
      rw [Finset.prod_insert n, ← mul_assoc, mul_comm (∏ i ∈ s, _)]
      congr 1
      · congr 1
        · simp
        · exact Finset.prod_congr rfl fun i m => by simp [ne_of_mem_of_not_mem m n]
      · congr 1; ext i; by_cases e : i = j <;> simp [e, w, Finset.piecewise]
    rw [← ih]
    simp only [← e]
    rw [integral_integral_swap (f := fun t u => I (insert j s) (t + Pi.single j u))
      (integrable ((c _).comp (continuous_fst.add ((continuous_single j).comp continuous_snd))))]
    simp [integral_add_right_eq_self]

theorem hasSum_integral {α : Type*} [Countable α] {u : α → (ι → UnitAddCircle) → ℂ} {v : _ → ℂ} {b : α → ℝ} (c : ∀ a, Continuous (u a)) (s : Summable b)
    (l : ∀ a t, ‖u a t‖ ≤ b a) (h : ∀ t, HasSum (u · t) (v t)) : HasSum (fun a => ∫ t, u a t) (∫ t, v t) :=
  hasSum_integral_of_dominated_convergence (fun a _ => b a) (fun a => (c a).aestronglyMeasurable) (fun a => .of_forall (l a)) (.of_forall fun _ => s)
    (integrable_const _) (.of_forall h)

def part (f : (ι → ℂ) → ℂ) (z : ι → ℂ) (d : ι →₀ ℕ) : ℂ := ∫ t : ι → UnitAddCircle, f (fun i => z i * turn (t i)) / ∏ i, turn (t i) ^ d i

theorem continuous_part (h : Continuous f) (z : ι → ℂ) (d : ι →₀ ℕ) :
    Continuous fun t : ι → UnitAddCircle => f (fun i => z i * turn (t i)) / ∏ i, turn (t i) ^ d i :=
  Continuous.div (by fun_prop) (by fun_prop) (by simp [Finset.prod_ne_zero_iff])

theorem part_eq {c : (ι →₀ ℕ) → ℂ} {z : ι → ℂ} (h : ∀ w : ι → ℂ, (∀ i, ‖w i‖ = ‖z i‖) → HasSum (fun d => c d * ∏ i, w i ^ d i) (f w)) (d) :
    part f z d = c d * ∏ i, z i ^ d i := by
  classical
  refine (hasSum_integral (fun e => continuous_part (f := fun w => c e * ∏ i, w i ^ e i) (by fun_prop) z d) (h z fun _ => rfl).summable.norm (by simp)
    fun t => (h (fun i => z i * turn (t i)) (by simp)).div_const _).unique ?_
  convert hasSum_ite_eq d (c d * ∏ i, z i ^ d i) with e
  simp only [mul_pow, Finset.prod_mul_distrib, ← mul_assoc, mul_div_assoc, ← Finset.prod_div_distrib]
  rw [integral_const_mul, integral_fintype_prod_volume_eq_prod fun i t => turn t ^ e i / turn t ^ d i]
  simp +contextual [integral_pow, Finset.prod_boole, ← Finsupp.ext_iff]

theorem hasSum_prod {a : ι → ℕ → ℂ} {s : ι → ℂ} (h : ∀ i, HasSum (a i) (s i)) : HasSum (fun d : ι →₀ ℕ => ∏ i, a i (d i)) (∏ i, s i) := by
  have k (n) (a : Fin n → ℕ → ℂ) (s : Fin n → ℂ) (h : ∀ i, HasSum (a i) (s i)) : HasSum (fun d : Fin n → ℕ => ∏ i, a i (d i)) (∏ i, s i) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have t := ih _ _ fun i => h i.succ
      rw [← (Fin.consEquiv _).hasSum_iff]
      have k := summable_mul_of_summable_norm (h 0).summable.norm t.summable.norm
      simpa [Fin.prod_univ_succ, Function.comp_def] using (h 0).mul t k
  let e := Fintype.equivFin ι
  convert (Finsupp.equivFunOnFinite.trans (e.arrowCongr (.refl ℕ))).hasSum_iff.2 (k _ _ _ fun i => h (e.symm i)) using 1
  · ext d; exact (e.symm.prod_comp _).symm
  · exact (e.symm.prod_comp _).symm

theorem hasSum_part (h : Differentiable ℂ f) {r : ℝ} {z : ι → ℂ} (l : ‖z‖ < r) :
    HasSum (fun d => part f (fun _ => r) d / (∏ i, (r : ℂ) ^ d i) * ∏ i, z i ^ d i) (f z) := by
  have p := (norm_nonneg z).trans_lt l
  have l' (i) := (norm_le_pi_norm z i).trans_lt l
  have s (t : ι → UnitAddCircle) := hasSum_prod fun i => hasSum_geometric_of_norm_lt_one (ξ := z i / (r * turn (t i))) (by simpa [abs_of_pos p, div_lt_one p] using l' i)
  obtain ⟨c, b⟩ := isCompact_univ.exists_bound_of_continuousOn (f := fun t : ι → UnitAddCircle => f fun i => r * turn (t i)) (h.continuous.comp (by fun_prop)).continuousOn
  have := h.continuous
  have k := hasSum_integral (u := fun (d : ι →₀ ℕ) t => (∏ i, (z i / (r * turn (t i))) ^ d i) * f fun i => r * turn (t i))
    (fun d => by fun_prop (disch := simp [p.ne'])) ((s 0).summable.norm.mul_right c)
    (fun d t => by rw [norm_mul]; exact mul_le_mul (by simp) (b t trivial) (norm_nonneg _) (norm_nonneg _)) fun t => (s t).mul_right _
  convert k using 1
  · ext d; rw [part, ← integral_div, ← integral_mul_const]; congr 1; ext t
    simp only [div_pow, mul_pow, Finset.prod_div_distrib, Finset.prod_mul_distrib]; ring
  · rw [← formula h l']; congr! 4 with t i
    rw [one_sub_div (by simp [p.ne']), inv_div]

end Polydisc

open Polydisc

theorem HasTaylor.part_eq (h : HasTaylor f F) (z d) : part f z d = coeff d F * ∏ i, z i ^ d i := Polydisc.part_eq (fun w _ => h w) d

theorem HasTaylor.taylor_eq (h : HasTaylor f F) : taylor f = F := by
  have k : HasTaylor f (taylor f) := Classical.epsilon_spec ⟨F, h⟩
  ext d; simpa using (k.part_eq 1 d).symm.trans (h.part_eq 1 d)

theorem hasTaylor_taylor (h : Differentiable ℂ f) : HasTaylor f (taylor f) := by
  refine Classical.epsilon_spec (p := HasTaylor f) ⟨part f 1, fun z => ?_⟩
  have o : ‖(1 : ι → ℂ)‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 (by simp)
  convert hasSum_part h (lt_add_of_pos_right ‖z‖ two_pos) with d
  exact (part_eq (z := 1) (fun w e => hasSum_part h (r := ‖z‖ + 2)
    (((pi_norm_le_iff_of_nonneg zero_le_one).2 (by simp [e])).trans_lt (by linarith [norm_nonneg z]))) d).trans (by simp)

theorem norm_coeff_taylor_le (h : Differentiable ℂ f) {r : ι → ℝ} (p : 0 ≤ r) {c : ℝ} (b : ∀ z, (∀ i, ‖z i‖ ≤ r i) → ‖f z‖ ≤ c) (d : ι →₀ ℕ) :
    ‖coeff d (taylor f)‖ * ∏ i, r i ^ d i ≤ c := by
  have a (i) : |r i| = r i := abs_of_nonneg (p i)
  have k : ‖part f (fun i => r i) d‖ ≤ c * _ := norm_integral_le_of_norm_le_const (.of_forall fun t => by simpa using b _ (by simp [a]))
  simpa [(hasTaylor_taylor h).part_eq, a] using k

theorem differentiable_of_hasSum {α : Type*} {u : α → (ι → ℂ) → ℂ} (d : ∀ a, Differentiable ℂ (u a))
    (b : ∀ r : ℝ, ∃ c : α → ℝ, Summable c ∧ ∀ a z, ‖z‖ ≤ r → ‖u a z‖ ≤ c a) (h : ∀ z, HasSum (u · z) (f z)) : Differentiable ℂ f := fun z => by
  obtain ⟨c, s, l⟩ := b (‖z‖ + 2)
  rw [show f = fun z => ∑' a, u a z from funext fun z => (h z).tsum_eq.symm]
  have m := Metric.mem_ball_self (x := z) one_pos
  refine (hasFDerivAt_tsum_of_isPreconnected (s.add s) Metric.isOpen_ball (convex_ball z 1).isPreconnected (fun a x _ => (d a x).hasFDerivAt)
    (fun a x n => ?_) m (h z).summable m).differentiableAt
  have n := norm_lt_of_mem_ball n
  simpa using Complex.norm_fderiv_le_div_of_mapsTo_ball (c := x) (R₂ := c a + c a) (d a).differentiableOn (fun y k =>
    (dist_le_norm_add_norm _ _).trans (add_le_add (l a y (by linarith [norm_lt_of_mem_ball k])) (l a x (by linarith)))) one_pos

theorem HasTaylor.normal (h : HasTaylor f F) (r : ℝ) : ∃ c : (ι →₀ ℕ) → ℝ, Summable c ∧ ∀ d (z : ι → ℂ), ‖z‖ ≤ r → ‖coeff d F * ∏ i, z i ^ d i‖ ≤ c d :=
  ⟨_, (h fun _ => r).summable.norm, fun d z l => by
    simp only [norm_mul, norm_prod, norm_pow]; gcongr with i
    exact (norm_le_pi_norm z i).trans (l.trans (by simpa using le_abs_self r))⟩

theorem HasTaylor.differentiable (h : HasTaylor f F) : Differentiable ℂ f :=
  differentiable_of_hasSum (fun d => (show ContDiff ℂ 1 fun z : ι → ℂ => coeff d F * ∏ i, z i ^ d i by fun_prop).differentiable one_ne_zero) h.normal h

theorem hasSum_coeff_taylor {α : Type*} [Countable α] {u : α → (ι → ℂ) → ℂ} (d : ∀ a, Differentiable ℂ (u a)) (e : Differentiable ℂ f) {c : α → ℝ} (s : Summable c)
    (b : ∀ a z, ‖z‖ ≤ 1 → ‖u a z‖ ≤ c a) (h : ∀ z, HasSum (u · z) (f z)) (m) : HasSum (fun a => coeff m (taylor (u a))) (coeff m (taylor f)) := by
  have k : HasSum (fun a => part (u a) 1 m) (part f 1 m) := hasSum_integral (fun a => continuous_part (d a).continuous 1 m) s
    (fun a t => by simpa using b a _ ((pi_norm_le_iff_of_nonneg zero_le_one).2 (by simp))) fun t => (h _).div_const _
  simpa [(hasTaylor_taylor (d _)).part_eq, (hasTaylor_taylor e).part_eq] using k

end SteinbergForms.Abelian
