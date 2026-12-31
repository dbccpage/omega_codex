import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.PartialPeriods.Estimate
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.PartialPeriods.Additivity

noncomputable section
namespace AutomorphicGLn.Family
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Converse NumberField Filter MvPolynomial Real Orthogonal

variable {k : Type} [Field k] [NumberField k] [IsImaginaryQuadratic k] {p₀ : ℕ} {ψ : AddChar (Adele k) Circle}
  {F : Forms k} {V : ∀ n, F.Form → Submodule ℂ (G k n → ℂ)}

theorem flickerIntegral₂_reduced_normal_le (hF : F.ImaginaryQuadraticCuspFormHypotheses) (hV : Adelic.AdelicCuspFormHypotheses F V) (hψ : IsChar p₀ ψ) {K N r m : ℕ}
    (hK : 2 ≤ K) (hN : 100 * K ^ 3 ≤ N) {θ : ℝ} (hθ : 2 * K ^ 2 ≤ θ * N) (e : r + (m + 1) = N) (hr : 1 ≤ r) (hrK : r ≤ K)
    (c : ℝ) : ∃ d : ℕ, ∀ᶠ D : ℝ in atTop, ∀ (y : ℝ) (b : Poly k), IsNarrow F K N θ D y b → (∀ a, ‖b.coeff a‖ ≤ 1) →
      ∀ f : G k N → ℂ, IsTest p₀ ψ (y + 1) f → Tame d 1 f → ∀ z h, absDet h ≤ exp (-(9 / 10 * r * D)) →
        ‖flickerIntegral₂ (reduced e (act (normal b) f) z h)‖ ≤ exp (-c * D) := by
  obtain ⟨c₀, -, count⟩ := exists_card_monomials_le k
  obtain ⟨d, hd⟩ := Orthogonal.term_le hF hV hψ hK hN hθ e hr hrK (c + 2 * K + 1)
  have lt := Orthogonal.two_mul_lt hK hN
  have K₂ : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have big : Tendsto (bigQ K N) atTop atTop := tendsto_exp_atTop.comp
    ((tendsto_id.const_mul_atTop (by linarith)).atTop_div_const (by exact_mod_cast (by omega : 0 < N)))
  refine ⟨d, ?_⟩
  filter_upwards [hd, content_le_bigQ e hψ (K := K) (by omega) (by omega), eventually_ge_atTop 4, eventually_ge_atTop c₀,
    big.eventually_ge_atTop p₀] with D hd content D₄ D₀ Qp y b hb one f hf tame z h hh
  have M₈ : 8 ≤ K * D := by nlinarith
  have rD : 0 ≤ r * D := by positivity
  have hy := hb.le
  have hS : Orthogonal.IsLarge p₀ ψ e (exp (-(K * D))) {v | bigQ K N D < below v} :=
    ⟨hψ.prime, fun v hv eq => Qp.not_gt (eq ▸ hv), fun v hv y f hf h z g hg ne => (content y f hf h z g ne hg).2 v hv⟩
  have large := Orthogonal.bigQ_lt_below hb (by omega) (by omega) hθ (by linarith)
  have mem {B : Poly k} (hB : B.vars ⊆ b.vars) : B ∈ inPrimes {v | bigQ K N D < below v} :=
    mem_inPrimes.2 fun x hx => large x (hB hx)
  have deg := degLE_of_narrow hb
  have test := hf.act hψ.prime (fun x hx => hS.ne _ (large x (vars_normal_subset b hx))) deg.normal
  have zero (z g) (hg : ¬exp (-(K * D)) ≤ absDet g) : reduced e (act (normal b) f) z h g = 0 := not_not.1 fun ne =>
    hg (quotSupp_subset (by linarith) (of_onShort_ne_zero e z test HasDegreeLE.one hh (g := g) (by rwa [onShort, act_one])).1).2
  by_cases int : ∀ j, IsInt (z j)
  swap
  · have this (g) : sharp e (act (normal b) f) (frame e h z g) = 0 :=
      not_not.1 fun ne => int fun j => ((isFramed_of_sharp_ne_zero e test.support ne).row j).1
    simp only [flickerIntegral₂, reduced, this, zero_mul, MeasureTheory.integral_zero, tsum_zero, norm_zero, exp_nonneg]
  obtain ⟨z', hz, eq⟩ := exists_zero_at hS int
  replace hd := hd y b hb one f hf tame z' h hh
  have sub (a ha) := support_act_subset (hd a ha).1 (HasDegreeLE.monomial a 1).normal
  simp only [sub_add_cancel] at sub
  have sum : reduced e (act (normal b) f) z h =
      ∑ a ∈ (parts m b).support, act (normal (monomial a 1)) (onShort e f z' h ((parts m b).coeff a)) := by
    ext g
    rw [Finset.sum_apply]
    by_cases hg : exp (-(K * D)) ≤ absDet g
    · refine (eq _ _ test h g hg).trans (reduced_normal hr hS hz (mem (vars_normal_subset b)) (fun a => mem (vars_parts a))
        (fun a ha => mem ((vars_normal_subset _).trans fun x hx => ?_)) hf h g hg)
      obtain ⟨a', ha', le⟩ := exists_le_of_mem_parts ha
      rw [vars_monomial one_ne_zero] at hx
      exact (mem_vars_iff_mem_support x).2 ⟨_, ha', Finsupp.support_mono le hx⟩
    · exact (zero z g hg).trans (Finset.sum_eq_zero fun a ha => not_not.1 fun ne => hg (sub a ha ne).2).symm
  rw [sum, flickerIntegral₂_finsetSum (fun a _ => continuous_act (continuous_onShort e z' hf) _) sub]
  refine (norm_sum_le_of_le _ fun a ha => (hd a ha).2).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (count (K * D) _ fun a ha => ?_) (exp_pos _).le).trans ?_
  · obtain ⟨a', ha', le⟩ := exists_le_of_mem_parts ha
    linarith [(monomialDegree_mono le).trans (deg _ ha')]
  · rw [← exp_add, exp_le_exp]; linarith

end AutomorphicGLn.Family
