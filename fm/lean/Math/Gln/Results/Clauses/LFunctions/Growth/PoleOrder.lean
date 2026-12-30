import Mathlib

set_option autoImplicit false

open Complex Filter Topology
open scoped Classical

namespace MainClauses.ArithmeticGeometry.Growth

theorem tendsto_pole {f : ℂ → ℂ} (df : Differentiable ℂ f) (ne : f 1 ≠ 0) (T : Multiset ℝ) : ∃ c ≠ 0,
    Tendsto (fun σ : ℝ => ((σ : ℂ) - 1) ^ T.count 0 * (f σ / (T.map fun τ : ℝ => σ - 1 - τ * I).prod)) (𝓝[>] 1) (𝓝 c) := by
  induction T using Multiset.induction_on with
  | empty => exact ⟨f 1, ne, by simpa [Function.comp_def] using ((df.continuous.comp continuous_ofReal).tendsto 1).mono_left nhdsWithin_le_nhds⟩
  | cons τ T ih =>
    obtain ⟨c, n, t⟩ := ih
    by_cases h : τ = 0
    · refine ⟨c, n, t.congr' (eventually_mem_nhdsWithin.mono fun σ hσ => ?_)⟩
      have : (σ : ℂ) - 1 ≠ 0 := sub_ne_zero.2 fun e => (show (1 : ℝ) < σ from hσ).ne' (ofReal_injective e)
      simp only [h, Multiset.count_cons_self, Multiset.map_cons, Multiset.prod_cons, ofReal_zero, zero_mul, sub_zero, pow_succ]
      rw [mul_assoc, ← mul_div_assoc ((σ : ℂ) - 1), mul_div_mul_left _ _ this]
    · have n' : ((1 : ℝ) : ℂ) - 1 - τ * I ≠ 0 := by simpa using h
      have t' : Tendsto (fun σ : ℝ => (σ : ℂ) - 1 - τ * I) (𝓝[>] 1) (𝓝 _) := (Continuous.tendsto (by fun_prop) 1).mono_left nhdsWithin_le_nhds
      refine ⟨_, div_ne_zero n n', (t.div t' n').congr fun σ => ?_⟩
      rw [Multiset.count_cons_of_ne (Ne.symm h), Multiset.map_cons, Multiset.prod_cons, Pi.div_apply, mul_div_assoc, div_div, mul_comm (Multiset.prod _)]

end MainClauses.ArithmeticGeometry.Growth
