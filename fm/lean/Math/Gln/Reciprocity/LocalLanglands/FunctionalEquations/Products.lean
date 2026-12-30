import Gln.Reciprocity.LocalLanglands.FunctionalEquations.DeligneSerre

open NumberField Filter Complex
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace LocalLanglandsTheory.Cmp
variable {ι : Type}

def HasFunctionalEquation₃ (L L' ε : ι → ℂ → ℂ) (γ : ℂ → ℂ) : Prop := (∀ᶠ v in cofinite, ε v = 1) ∧ ∃ (f g Q : ℂ → ℂ) (x₀ : ℝ), Differentiable ℂ f ∧ Differentiable ℂ g ∧ Differentiable ℂ Q ∧ Q ≠ 0 ∧
  (∀ s : ℂ, x₀ < s.re → ∃ a a', HasProd (fun v => (L v s)⁻¹) a ∧ f s = Q s * a ∧ HasProd (fun v => (L' v s)⁻¹) a' ∧ g s = Q (1 - s) * a') ∧
  f =ᶠ[codiscrete ℂ] fun s => γ s * (∏ᶠ v, ε v s) * g (1 - s)

theorem HasFunctionalEquation₃.one {L L' ε : ι → ℂ → ℂ} {γ : ℂ → ℂ} (h1 : ∀ v s, L v s = 1) (h2 : ∀ v s, L' v s = 1) (h3 : ∀ v s, ε v s = 1) (h4 : ∀ s, γ s = 1) : HasFunctionalEquation₃ L L' ε γ := by
  refine ⟨.of_forall fun v => funext (h3 v), 1, 1, 1, 0, differentiable_const 1, differentiable_const 1, differentiable_const 1, one_ne_zero,
    fun s _ => ⟨1, 1, ?_, by simp, ?_, by simp⟩, .of_forall fun s => ?_⟩
  · simp only [h1, inv_one]; exact hasProd_one
  · simp only [h2, inv_one]; exact hasProd_one
  · simp [h3, h4]

theorem fin {ε : ι → ℂ → ℂ} {S : Finset ι} (h : ∀ v ∉ S, ε v = 1) (s : ℂ) : ∏ᶠ v, ε v s = ∏ v ∈ S, ε v s :=
  finprod_eq_prod_of_mulSupport_subset _ fun v hv => by
    by_contra c
    exact hv (congrFun (h v c) s)

theorem HasFunctionalEquation₃.mul {L₁ L₁' ε₁ L₂ L₂' ε₂ L L' ε : ι → ℂ → ℂ} {γ₁ γ₂ γ : ℂ → ℂ} (a : HasFunctionalEquation₃ L₁ L₁' ε₁ γ₁) (b : HasFunctionalEquation₃ L₂ L₂' ε₂ γ₂) (h1 : ∀ v s, L v s = L₁ v s * L₂ v s)
    (h2 : ∀ v s, L' v s = L₁' v s * L₂' v s) (h3 : ∀ v s, ε v s = ε₁ v s * ε₂ v s) (h4 : ∀ s, γ s = γ₁ s * γ₂ s) : HasFunctionalEquation₃ L L' ε γ := by
  obtain ⟨c₁, f₁, g₁, Q₁, x₁, df₁, dg₁, dQ₁, n₁, p₁, e₁⟩ := a
  obtain ⟨c₂, f₂, g₂, Q₂, x₂, df₂, dg₂, dQ₂, n₂, p₂, e₂⟩ := b
  have c := c₁.and c₂
  have k : ∀ v, ε₁ v = 1 ∧ ε₂ v = 1 → ε v = 1 := fun v h => funext fun s => by rw [h3, h.1, h.2]; simp
  refine ⟨c.mono k, f₁ * f₂, g₁ * g₂, Q₁ * Q₂, max x₁ x₂, df₁.mul df₂, dg₁.mul dg₂, dQ₁.mul dQ₂, ?_, fun s hs => ?_, ?_⟩
  · intro h
    rcases AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero (U := Set.univ) (fun s _ => dQ₁.analyticAt s) (fun s _ => dQ₂.analyticAt s)
      (fun s _ => congrFun h s) isPreconnected_univ with z | z
    exacts [n₁ (funext fun s => z s trivial), n₂ (funext fun s => z s trivial)]
  · obtain ⟨a, a', u1, u2, u3, u4⟩ := p₁ s ((le_max_left _ _).trans_lt hs)
    obtain ⟨b, b', w1, w2, w3, w4⟩ := p₂ s ((le_max_right _ _).trans_lt hs)
    refine ⟨a * b, a' * b', ?_, ?_, ?_, ?_⟩
    · simp only [h1, mul_inv]; exact u1.mul w1
    · simp only [Pi.mul_apply, u2, w2]; ring
    · simp only [h2, mul_inv]; exact u3.mul w3
    · simp only [Pi.mul_apply, u4, w4]; ring
  · have F := eventually_cofinite.1 c
    have o : ∀ v ∉ F.toFinset, ε₁ v = 1 ∧ ε₂ v = 1 := fun v hv => by
      by_contra z
      exact hv (F.mem_toFinset.2 z)
    filter_upwards [e₁, e₂] with s u w
    rw [fin fun v hv => (o v hv).1] at u
    rw [fin fun v hv => (o v hv).2] at w
    rw [fin fun v hv => k v (o v hv)]
    simp only [Pi.mul_apply, u, w, h3, h4, Finset.prod_mul_distrib]
    ring

theorem Gq_add_eq_mul (μ ν : Multiset ℂ) (s : ℂ) : GammaRealQuotient (μ + ν) s = GammaRealQuotient μ s * GammaRealQuotient ν s := by
  simp only [GammaRealQuotient, Multiset.map_add, Multiset.prod_add]

theorem differentiable_euler_and_ne_zero {q : ℝ} (hq : 1 < q) {b : Multiset (ℂ × ℕ)} (hb : ∀ y ∈ b, ‖y.1‖ = 1) : Differentiable ℂ (euler q b) ∧ euler q b ≠ 0 := by
  have q0 : 0 < q := by linarith
  refine ⟨Two.differentiable_multiset_prod₂ b (fun y s => 1 - y.1 * (q : ℂ) ^ (-(s + (y.2 : ℂ) / 2))) fun y _ =>
    (differentiable_const _).sub ((differentiable_const _).mul (Differentiable.const_cpow (by fun_prop) (Or.inl (ofReal_ne_zero.2 q0.ne')))),
    Function.ne_iff.2 ⟨1, Multiset.prod_ne_zero fun h0 => ?_⟩⟩
  obtain ⟨y, hy, e⟩ := Multiset.mem_map.1 h0
  have := congrArg norm (sub_eq_zero.1 e)
  rw [norm_one, norm_mul, hb y hy, one_mul, norm_cpow_eq_rpow_re_of_pos q0] at this
  refine (Real.rpow_lt_one_of_one_lt_of_neg hq ?_).ne' this
  have : (0 : ℝ) ≤ y.2 := Nat.cast_nonneg _
  simp only [neg_re, add_re, one_re, div_ofNat_re, natCast_re]
  linarith

end LocalLanglandsTheory.Cmp
