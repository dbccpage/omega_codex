import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Basic.Real.Basic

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

end ProjectionObstruction.GaugeClassificationMathlib
