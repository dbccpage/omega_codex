import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Bounds.Basic

/-!
# Real gauge classification left outside Aleph

Source:
`atlas/papers/003_projection_obstruction/030_m_compatible_gauge_classification`
and
`atlas/papers/003_projection_obstruction/040_so_k_invariant_gauge_classification`.

Aleph records the natural-number and integer readings in
`0.4.1.11` and `0.4.1.12`. This module records the steps that use a real
normed space.

* `direction_independence_tier1` and `gauge_proportional_tier1` are the
  paper's Tier-1 theorems. The norming functional is a hypothesis.
  `Aleph.MaximalGaugeEndpoint.direction_independence` is the natural-number
  form of the same comparison.
* `norming_functional_from_hahn_banach` discharges that hypothesis with
  `exists_dual_vector`. Aleph does not import Hahn–Banach.
* `closure_bound_from_cofinal_scaled_repairs` and
  `dual_witness_bound_from_cofinal_repairs` use real density.
  `Aleph.ClosureDualBound` has the minimizer forms, which do not.
* `normalized_cycle_quotient` and `weighted_cycle_quotient` are the real
  `IsGLB` statements from paper 040. The integer attainment theorems are
  `Aleph.CycleQuotient.normalized_cycle_quotient` and
  `Aleph.CycleQuotient.weighted_cycle_quotient`. The agreement of the
  attained integer value with this greatest lower bound is
  `AlephMathlibBridge.integer_attainment_matches_real_glb`.

AuthorityEffect: None.
-/

noncomputable section

namespace ProjectionObstruction.GaugeClassificationMathlib

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem direction_independence_tier1
    (ν : V → ℝ)
    (norming : ∀ u, ‖u‖ = 1 → ∃ f : V →L[ℝ] ℝ, ‖f‖ ≤ 1 ∧ f u = 1)
    (compat : ∀ (T : V →L[ℝ] V) (x : V), ν (T x) ≤ ‖T‖ * ν x)
    (nonneg : ∀ x : V, 0 ≤ ν x)
    {u v : V}
    (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) :
    ν u = ν v := by
  have H_le : ∀ u v : V, ‖u‖ = 1 → ‖v‖ = 1 → ν v ≤ ν u := by
    intro u v hu hv
    rcases norming u hu with ⟨f, hf_norm_le, hf_u⟩
    let T : V →L[ℝ] V := f.smulRight v
    have hT_u : T u = v := by
      change f u • v = v
      rw [hf_u, one_smul]
    have hT_norm : ‖T‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound T zero_le_one ?_
      intro x
      change ‖f x • v‖ ≤ 1 * ‖x‖
      rw [norm_smul, hv, mul_one]
      exact (f.le_opNorm x).trans
        (mul_le_mul_of_nonneg_right hf_norm_le (norm_nonneg x))
    have step := compat T u
    rw [hT_u] at step
    calc
      ν v ≤ ‖T‖ * ν u := step
      _ ≤ 1 * ν u := mul_le_mul_of_nonneg_right hT_norm (nonneg u)
      _ = ν u := one_mul (ν u)
  exact le_antisymm (H_le v u hv hu) (H_le u v hu hv)

theorem gauge_proportional_tier1
    (ν : V → ℝ)
    (sphere_const : ∀ u v : V, ‖u‖ = 1 → ‖v‖ = 1 → ν u = ν v)
    (nonneg : ∀ x : V, 0 ≤ ν x)
    (homog : ∀ (a : ℝ) (x : V), ν (a • x) = ‖a‖ * ν x)
    (faithful : ∀ x : V, ν x = 0 ↔ x = 0) :
    ∃ c > 0, ∀ x, ν x = c * ‖x‖ := by
  by_cases hV : ∃ x : V, x ≠ 0
  · rcases hV with ⟨x₀, hx₀⟩
    let u₀ := (‖x₀‖⁻¹) • x₀
    have hu₀ : ‖u₀‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀]
      exact norm_ne_zero_iff.mpr hx₀
    refine ⟨ν u₀, ?_, ?_⟩
    · have hu₀_ne : u₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hu₀]; exact one_ne_zero)
      have hνu₀_ne : ν u₀ ≠ 0 := fun hzero => hu₀_ne ((faithful u₀).mp hzero)
      exact lt_of_le_of_ne' (nonneg u₀) hνu₀_ne
    · intro x
      rcases eq_or_ne x 0 with rfl | hx
      · have hν0 : ν (0 : V) = 0 := by
          have h := homog 0 (0 : V)
          simpa using h
        rw [hν0, norm_zero, mul_zero]
      · let u := (‖x‖⁻¹) • x
        have hu : ‖u‖ = 1 := by
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀]
          exact norm_ne_zero_iff.mpr hx
        have hx_eq : x = ‖x‖ • u := by
          change x = ‖x‖ • (‖x‖⁻¹ • x)
          rw [← mul_smul, mul_inv_cancel₀, one_smul]
          exact norm_ne_zero_iff.mpr hx
        calc
          ν x = ν (‖x‖ • u) := congr_arg ν hx_eq
          _ = ‖x‖ * ν u := by rw [homog, norm_norm]
          _ = ‖x‖ * ν u₀ := by rw [sphere_const u u₀ hu hu₀]
          _ = ν u₀ * ‖x‖ := mul_comm ‖x‖ (ν u₀)
  · refine ⟨1, zero_lt_one, ?_⟩
    intro x
    have hx : x = 0 := by
      by_contra hxne
      exact hV ⟨x, hxne⟩
    subst x
    have hν0 : ν (0 : V) = 0 := by
      have h := homog 0 (0 : V)
      simpa using h
    rw [hν0, norm_zero, mul_zero]

theorem norming_functional_from_hahn_banach
    (u : V) (hu : ‖u‖ = 1) :
    ∃ f : V →L[ℝ] ℝ, ‖f‖ = 1 ∧ f u = 1 := by
  have hne : ‖u‖ ≠ 0 := by
    rw [hu]
    exact one_ne_zero
  rcases exists_dual_vector ℝ u hne with ⟨f, hf_norm, hf_u⟩
  exact ⟨f, hf_norm, by simpa [hu] using hf_u⟩

theorem direction_independence_hahn_banach
    (ν : V → ℝ)
    (compat : ∀ (T : V →L[ℝ] V) (x : V), ν (T x) ≤ ‖T‖ * ν x)
    (nonneg : ∀ x : V, 0 ≤ ν x)
    {u v : V} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ν u = ν v :=
  direction_independence_tier1 ν
    (fun w hw =>
      let ⟨f, hf, hfu⟩ := norming_functional_from_hahn_banach w hw
      ⟨f, le_of_eq hf, hfu⟩)
    compat nonneg hu hv

theorem closure_bound_from_cofinal_scaled_repairs
    {A : Type*}
    (K gamma phi : ℝ) (cost : A → ℝ)
    (hcofinal : ∀ b : ℝ, K * phi < b → ∃ a : A, K * cost a ≤ b)
    (hbound : ∀ a : A, gamma ≤ K * cost a) :
    gamma ≤ K * phi := by
  refine le_of_forall_gt_imp_ge_of_dense ?_
  intro b hb
  rcases hcofinal b hb with ⟨a, ha⟩
  exact le_trans (hbound a) ha

theorem dual_witness_bound_from_cofinal_repairs
    {A : Type*}
    (value primal : ℝ) (cost : A → ℝ)
    (hcofinal : ∀ b : ℝ, primal < b → ∃ a : A, cost a ≤ b)
    (hbound : ∀ a : A, value ≤ cost a) :
    value ≤ primal := by
  refine le_of_forall_gt_imp_ge_of_dense ?_
  intro b hb
  rcases hcofinal b hb with ⟨a, ha⟩
  exact le_trans (hbound a) ha

#print axioms direction_independence_tier1
#print axioms gauge_proportional_tier1
#print axioms norming_functional_from_hahn_banach
#print axioms direction_independence_hahn_banach
#print axioms closure_bound_from_cofinal_scaled_repairs
#print axioms dual_witness_bound_from_cofinal_repairs

/-!
Real `IsGLB` cycle quotient from
`gs002_l003_03_weighted_cycle_quotient`. The cost is real. The stalk is any
normed additive group. `Aleph.CycleQuotient` is the integer special case:
a lower bound together with a single-edge cochain that attains it.
-/

section CycleQuotient

open scoped BigOperators

variable {E W : Type*} [Fintype E] [DecidableEq E] [NormedAddCommGroup W]

def cycleCirculation (η : E → W) : W :=
  ∑ e : E, η e

omit [DecidableEq E] in
lemma cycleCirculation_sub (η θ : E → W) :
    cycleCirculation (fun e => η e - θ e) =
      cycleCirculation η - cycleCirculation θ := by
  unfold cycleCirculation
  rw [Finset.sum_sub_distrib]

omit [DecidableEq E] in
lemma cycleCirculation_sub_eq_zero_of_eq (η θ : E → W)
    (h : cycleCirculation η = cycleCirculation θ) :
    cycleCirculation (fun e => η e - θ e) = 0 := by
  rw [cycleCirculation_sub, h, sub_self]

omit [DecidableEq E] in
lemma cycleCirculation_eq_of_sub_eq_zero (η θ : E → W)
    (h : cycleCirculation (fun e => η e - θ e) = 0) :
    cycleCirculation η = cycleCirculation θ := by
  have hsub : cycleCirculation η - cycleCirculation θ = 0 := by
    simpa [cycleCirculation_sub] using h
  exact sub_eq_zero.mp hsub

omit [DecidableEq E] in
theorem same_cycle_circulation_iff_zero_difference (η θ : E → W) :
    cycleCirculation η = cycleCirculation θ ↔
      cycleCirculation (fun e => η e - θ e) = 0 := by
  constructor
  · exact cycleCirculation_sub_eq_zero_of_eq η θ
  · exact cycleCirculation_eq_of_sub_eq_zero η θ

def weightedCycleCost (w : E → ℝ) (η : E → W) : ℝ :=
  ∑ e : E, w e * ‖η e‖

def cycleCostSet (w : E → ℝ) (S : W) : Set ℝ :=
  {q | ∃ η : E → W, cycleCirculation η = S ∧ q = weightedCycleCost w η}

def singleEdgeCochain (e₀ : E) (S : W) : E → W :=
  fun e => if e = e₀ then S else 0

lemma circulation_singleEdgeCochain (e₀ : E) (S : W) :
    cycleCirculation (singleEdgeCochain e₀ S) = S := by
  unfold cycleCirculation singleEdgeCochain
  rw [Fintype.sum_eq_single e₀]
  · simp
  · intro e he
    simp [he]

lemma cost_singleEdgeCochain (w : E → ℝ) (e₀ : E) (S : W) :
    weightedCycleCost w (singleEdgeCochain e₀ S) = w e₀ * ‖S‖ := by
  unfold weightedCycleCost singleEdgeCochain
  rw [Fintype.sum_eq_single e₀]
  · simp
  · intro e he
    simp [he]

def normalizedCycleCost (η : E → W) : ℝ :=
  ∑ e : E, ‖η e‖

def normalizedCycleCostSet (S : W) : Set ℝ :=
  {q | ∃ η : E → W, cycleCirculation η = S ∧ q = normalizedCycleCost η}

lemma cost_singleEdgeCochain_normalized (e₀ : E) (S : W) :
    normalizedCycleCost (singleEdgeCochain e₀ S) = ‖S‖ := by
  unfold normalizedCycleCost singleEdgeCochain
  rw [Fintype.sum_eq_single e₀]
  · simp
  · intro e he
    simp [he]

omit [DecidableEq E] in
lemma normalized_cycle_lower_bound (S : W) (η : E → W)
    (hη : cycleCirculation η = S) :
    ‖S‖ ≤ normalizedCycleCost η := by
  unfold normalizedCycleCost
  rw [← hη]
  exact norm_sum_le Finset.univ (fun e => η e)

theorem normalized_cycle_quotient (e₀ : E) (S : W) :
    IsGLB (normalizedCycleCostSet (E := E) S) ‖S‖ := by
  refine ⟨?lower, ?greatest⟩
  · intro q hq
    rcases hq with ⟨η, hη, rfl⟩
    exact normalized_cycle_lower_bound S η hη
  · intro y hy
    have hmem :
        normalizedCycleCost (singleEdgeCochain e₀ S) ∈
          normalizedCycleCostSet (E := E) S := by
      exact ⟨singleEdgeCochain e₀ S, circulation_singleEdgeCochain e₀ S, rfl⟩
    have hy_le : y ≤ normalizedCycleCost (singleEdgeCochain e₀ S) := hy hmem
    simpa [cost_singleEdgeCochain_normalized] using hy_le

omit [DecidableEq E] in
lemma weighted_cycle_lower_bound
    (w : E → ℝ) (eMin : E) (S : W) (η : E → W)
    (hmin_nonneg : 0 ≤ w eMin)
    (hmin : ∀ e : E, w eMin ≤ w e)
    (hη : cycleCirculation η = S) :
    w eMin * ‖S‖ ≤ weightedCycleCost w η := by
  have hnorm : ‖S‖ ≤ ∑ e : E, ‖η e‖ := by
    rw [← hη]
    exact norm_sum_le Finset.univ (fun e => η e)
  calc
    w eMin * ‖S‖ ≤ w eMin * (∑ e : E, ‖η e‖) :=
      mul_le_mul_of_nonneg_left hnorm hmin_nonneg
    _ = ∑ e : E, w eMin * ‖η e‖ := by
      rw [Finset.mul_sum]
    _ ≤ ∑ e : E, w e * ‖η e‖ := by
      exact Finset.sum_le_sum fun e _ =>
        mul_le_mul_of_nonneg_right (hmin e) (norm_nonneg (η e))

theorem weighted_cycle_quotient
    (w : E → ℝ) (eMin : E) (S : W)
    (hmin_nonneg : 0 ≤ w eMin)
    (hmin : ∀ e : E, w eMin ≤ w e) :
    IsGLB (cycleCostSet w S) (w eMin * ‖S‖) := by
  refine ⟨?lower, ?greatest⟩
  · intro q hq
    rcases hq with ⟨η, hη, rfl⟩
    exact weighted_cycle_lower_bound w eMin S η hmin_nonneg hmin hη
  · intro y hy
    have hmem : weightedCycleCost w (singleEdgeCochain eMin S) ∈ cycleCostSet w S := by
      exact ⟨singleEdgeCochain eMin S, circulation_singleEdgeCochain eMin S, rfl⟩
    have hy_le : y ≤ weightedCycleCost w (singleEdgeCochain eMin S) := hy hmem
    simpa [cost_singleEdgeCochain] using hy_le

#print axioms normalized_cycle_quotient
#print axioms weighted_cycle_quotient

end CycleQuotient

end ProjectionObstruction.GaugeClassificationMathlib
