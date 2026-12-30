import Gln.Reciprocity.LocalLanglands.Compatibility.GroupPropositions

open Filter Complex
open scoped Topology

namespace LocalLanglandsTheory.Root

theorem cod_iff {p : ℂ → Prop} : (∀ᶠ s in codiscrete ℂ, p s) ↔ ∀ x : ℂ, ∀ᶠ s in 𝓝[≠] x, p s := by
  simp [Filter.Eventually, codiscrete, mem_codiscreteWithin_iff_forall_mem_nhdsNE]

theorem ne_of_div {f : ℂ → ℂ} {d : ℂ → ℤ} (h : HasDiv f d) : ∀ᶠ s in codiscrete ℂ, f s ≠ 0 :=
  cod_iff.2 fun x => (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (h.1 x trivial)).1 (by rw [h.2]; exact WithTop.coe_ne_top)

theorem eq_of_cod {f g : ℂ → ℂ} (hf : Continuous f) (hg : Continuous g) (h : f =ᶠ[codiscrete ℂ] g) (s : ℂ) : f s = g s :=
  tendsto_nhds_unique_of_eventuallyEq ((hf.tendsto s).mono_left (nhdsWithin_le_nhds (s := {s}ᶜ))) ((hg.tendsto s).mono_left nhdsWithin_le_nhds)
    (cod_iff.1 h s)

theorem cancel {ι : Type} (S : Finset ι) {a G : ℂ → ℂ} {ε r : ι → ℂ → ℂ} {c : ℂ} (ha : Continuous a) (hε : ∀ v, Continuous (ε v))
    (hG : ∀ᶠ s in codiscrete ℂ, G s ≠ 0) (hr : ∀ v, ∀ᶠ s in codiscrete ℂ, ε v s * r v s ≠ 0)
    (h : (fun s => a s * G s * ∏ v ∈ S, r v s) =ᶠ[codiscrete ℂ] fun s => c * G s * ∏ v ∈ S, ε v s * r v s) (s : ℂ) :
    a s = c * ∏ v ∈ S, ε v s := by
  refine eq_of_cod (g := fun s => c * ∏ v ∈ S, ε v s) ha (continuous_const.mul (continuous_finsetProd S fun v _ => hε v)) ?_ s
  filter_upwards [h, hG, (eventually_all_finset S).2 fun v _ => hr v] with z h1 h2 h3
  have h4 : ∏ v ∈ S, r v z ≠ 0 := Finset.prod_ne_zero_iff.2 fun v hv => right_ne_zero_of_mul (h3 v hv)
  rw [Finset.prod_mul_distrib] at h1
  refine mul_right_cancel₀ (mul_ne_zero h2 h4) ?_
  linear_combination h1

theorem eq_of_axis {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (h : ∀ r : ℝ, f (r * I) = g (r * I)) : f = g := by
  refine AnalyticOnNhd.eq_of_frequently_eq (z₀ := 0) (fun z _ => hf.analyticAt z) (fun z _ => hg.analyticAt z) ?_
  have t : Tendsto (fun r : ℝ => (r : ℂ) * I) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun r : ℝ => (r : ℂ) * I := by fun_prop
      simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact mul_ne_zero (ofReal_ne_zero.2 hr) I_ne_zero
  exact t.frequently (Eventually.of_forall h).frequently

theorem diff_sum {α : Type} (M : Multiset α) (f : α → ℂ → ℂ) (h : ∀ a, Differentiable ℂ (f a)) : Differentiable ℂ fun z => (M.map fun a => f a z).sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact (h a).add ih

theorem sum_app {α β : Type} (M : Multiset α) (f : α → β → ℂ) (z : β) : (M.map f).sum z = (M.map fun a => f a z).sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih => simp only [Multiset.map_cons, Multiset.sum_cons, Pi.add_apply, ih]

open Polynomial in
theorem coeff_diag (t u : ℂ) (a i : ℕ) : ((C t + C 0 * X) ^ a * (C 0 + C u * X) ^ i).coeff i = t ^ a * u ^ i := by
  rw [C_0, zero_mul, add_zero, zero_add, mul_pow, ← mul_assoc, ← C_pow, ← C_pow, ← C_mul, coeff_C_mul_X_pow, if_pos rfl]

noncomputable def sy (j : ℕ) (z : ℂ) : ℂ := ∑ i ∈ Finset.range (j + 1), exp (((j : ℂ) - 2 * i) * z)
theorem differentiable_sy (j : ℕ) : Differentiable ℂ (sy j) := by
  unfold sy
  fun_prop
theorem sum_exp_pow_mul_conj_pow_eq_sy (j : ℕ) (r : ℝ) :
    ∑ i ∈ Finset.range (j + 1), exp (r * I) ^ (j - i) * (starRingEnd ℂ (exp (r * I))) ^ i = sy j (r * I) := by
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [← exp_conj, ← exp_nat_mul, ← exp_nat_mul, ← exp_add, Nat.cast_sub hi']
  congr 1
  simp only [map_mul, conj_ofReal, conj_I]
  ring

end LocalLanglandsTheory.Root
