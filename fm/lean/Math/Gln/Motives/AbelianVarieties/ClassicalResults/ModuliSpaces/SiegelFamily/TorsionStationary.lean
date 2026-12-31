import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.Defs

noncomputable section
namespace AbelianMotives.ClassicalResults₂.SiegelFamily
open ShtukaTheory.Abelian Matrix Filter Topology MvPolynomial

namespace TorsionFirstOrderStationary
variable {g n d e : ℕ}

theorem hasDerivAt_aeval {σ : Type} [Fintype σ] {y : ℂ → σ → ℂ} {y' : σ → ℂ} (hy : ∀ s, HasDerivAt (fun t => y t s) (y' s) 0)
    (G : MvPolynomial σ ℚ) : HasDerivAt (fun t => aeval (y t) G) (∑ s, aeval (y 0) (pderiv s G) * y' s) 0 := by
  classical
  induction G using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const (0 : ℂ) (a : ℂ)
  | add p q hp hq => simpa only [map_add, add_mul, Finset.sum_add_distrib] using hp.fun_add hq
  | mul_X p s hp =>
    have e1 : ∑ r, aeval (y 0) (pderiv r (p * X s)) * y' r =
        (∑ r, aeval (y 0) (pderiv r p) * y' r) * y 0 s + aeval (y 0) p * y' s := by
      simp only [pderiv_mul, map_add, map_mul, aeval_X, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      congr 1
      · exact Finset.sum_congr rfl fun r _ => by ring
      · rw [Finset.sum_eq_single s (fun r _ hr => by rw [pderiv_X_of_ne hr.symm]; simp) (by simp)]
        simp
    rw [e1]
    simpa only [map_mul, aeval_X] using hp.fun_mul (hy s)

theorem diff_spec {m : ℕ} {x : ℂ → Fin m → ℂ} {P : ℂ → Fin (n + 1) → ℂ} (hx : DifferentiableAt ℂ x 0)
    (hP : DifferentiableAt ℂ P 0) (G : MvPolynomial (Fin (n + 1)) (MvPolynomial (Fin m) ℚ)) :
    DifferentiableAt ℂ (fun t => eval (P t) (spec (x t) G)) 0 := by
  induction G using MvPolynomial.induction_on with
  | C a =>
    simp only [spec, map_C, eval_C]
    exact (hasDerivAt_aeval (fun s => (differentiableAt_pi.1 hx s).hasDerivAt) a).differentiableAt
  | add p q hp hq => simpa only [spec, map_add] using hp.fun_add hq
  | mul_X p s hp => simpa only [spec, map_mul, map_X, eval_X] using hp.fun_mul (differentiableAt_pi.1 hP s)

theorem eval_smul {ι : Type} {Q : MvPolynomial ι ℂ} (hQ : Q.IsHomogeneous e) (c : ℂ) (x : ι → ℂ) :
    eval (c • x) Q = c ^ e * eval x Q := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← hQ.degree_eq_sum_deg_support hs]
  ring

theorem diff_Pt (hS : StSeries) (hd : 0 < d) {m : Par g n d} (hm : m.1 ∈ siegel g) (a : HomologyBasisIndex g → ℝ) :
    DifferentiableAt ℂ (fun μ : Par g n d => Pt μ a) m := by
  have hs : Differentiable ℂ fun μ : Par g n d => (μ.1.1 : Fin g → Fin g → ℂ) :=
    (sym g).subtypeL.differentiable.comp differentiable_fst
  have hp : Differentiable ℂ fun μ : Par g n d => pos μ.1 a :=
    differentiable_pi.2 fun i => (Differentiable.fun_sum fun j _ =>
      (differentiable_pi.1 (differentiable_pi.1 hs i) j).mul_const _).add_const _
  have a3 : Differentiable ℂ fun μ : Par g n d => μ.2.1 := differentiable_fst.comp differentiable_snd
  have a4 : Differentiable ℂ fun μ : Par g n d => μ.2.2 := differentiable_snd.comp differentiable_snd
  have a5 : DifferentiableAt ℂ (fun μ : Par g n d => (μ.1, pos μ.1 a + μ.2.1)) m :=
    differentiableAt_fst.prodMk ((hp m).fun_add (a3 m))
  have a6 (c : Fin g → Fin d) : DifferentiableAt ℂ (fun μ : Par g n d => classicalThetaSeries d c μ.1 (pos μ.1 a + μ.2.1)) m := by
    have h1 := (((hS g).2.2 d c hd).1 (m.1, pos m.1 a + m.2.1) hm).differentiableAt
    have h2 := DifferentiableAt.comp m (f := fun μ : Par g n d => (μ.1, pos μ.1 a + μ.2.1)) h1 a5
    simpa only [Function.comp_def] using h2
  refine differentiableAt_pi.2 fun i => ?_
  simp only [Pt, ProjectiveMapComplex]
  exact DifferentiableAt.fun_sum fun c _ => (differentiable_pi.1 (differentiable_pi.1 a4 i) c m).fun_mul (a6 c)

theorem key {ℓ : ℕ} [Fact ℓ.Prime] {X : Family ℓ g} {Φ : Frames X d} {N : ℕ} (R : Torsion Φ N) {x : ℂ → Fin X.m → ℂ}
    {P : ℂ → Fin (X.n + 1) → ℂ} {P' : Fin (X.n + 1) → ℂ} (hx : HasDerivAt x 0 0) (hP : HasDerivAt P P' 0)
    (h : ∀ᶠ t in 𝓝 0, ∃ (z : Pts X) (b : HomologyBasisIndex g → ℤ), x t = z ∧ Same (P t) ((Φ.fr z).tors N b)) : ∃ c : ℂ, P' = c • P 0 := by
  obtain ⟨i, hi⟩ : ∃ i, P 0 i ≠ 0 := by
    obtain ⟨_, _, -, h0, -⟩ := h.self_of_nhds
    exact Function.ne_iff.1 h0
  have dP := hasDerivAt_pi.1 hP
  choose e G hG hw using fun k => R.ofPoint k i
  let W : ℂ → Fin R.κ → ℂ := fun t k => eval (P t) (spec (x t) (G k)) / P t i ^ e k
  have dW (k) : DifferentiableAt ℂ (fun t => W t k) 0 :=
    (diff_spec hx.differentiableAt hP.differentiableAt (G k)).fun_div ((dP i).differentiableAt.fun_pow _) (pow_ne_zero _ hi)
  let y : ℂ → Fin X.m ⊕ Fin R.κ → ℂ := fun t => Sum.elim (x t) (W t)
  have H : ∀ᶠ t in 𝓝 0, ∃ (z : Pts X) (b : HomologyBasisIndex g → ℤ) (c : ℂ), y t = Sum.elim z.1 (R.w z b) ∧ (Φ.fr z).tors N b = c • P t := by
    filter_upwards [h, (dP i).continuousAt.eventually_ne hi] with t ⟨z, b, hz, h0, c, hc⟩ ht
    have c0 : c ≠ 0 := fun c0 => h0 (by rw [hc, c0, zero_smul])
    refine ⟨z, b, c⁻¹, ?_, by rw [hc, inv_smul_smul₀ c0]⟩
    have : W t = R.w z b := funext fun k => by
      refine (div_eq_iff (pow_ne_zero _ ht)).2 ?_
      rw [hz, hc, eval_smul ((hG k).map _), ← hw, Pi.smul_apply, smul_eq_mul, mul_pow]
      ring
    simp only [y, hz, this]
  have dy (s) : HasDerivAt (fun t => y t s) (Sum.elim (0 : Fin X.m → ℂ) (fun k => deriv (fun t => W t k) 0) s) 0 := by
    rcases s with s | k
    · exact hasDerivAt_pi.1 hx s
    · exact (dW k).hasDerivAt
  obtain ⟨z₀, b₀, c₀, y₀, t₀⟩ := H.self_of_nhds
  have W0 : (fun k => deriv (fun t => W t k) 0) = 0 := by
    refine R.unram z₀ b₀ _ fun F hF => ?_
    have z1 : (fun t => aeval (y t) F) =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [H] with t ⟨z, b, _, hy, _⟩
      rw [hy]
      exact R.mem z b F hF
    have := (hasDerivAt_aeval dy F).unique ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq z1)
    simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add,
      y₀] using this
  have dQ (F : MvPolynomial (Fin X.m ⊕ Fin R.κ) ℚ) : HasDerivAt (fun t => aeval (y t) F) 0 0 := by
    simpa only [W0, Sum.elim_zero_zero, Pi.zero_apply, mul_zero, Finset.sum_const_zero] using hasDerivAt_aeval dy F
  obtain ⟨r, p, hp⟩ := R.toPoint
  obtain ⟨j, i₀, h₀⟩ := (hp z₀ b₀).2
  rw [← y₀] at h₀
  have K : ∀ᶠ t in 𝓝 0, ∃ c : ℂ, ∀ l, aeval (y t) (p j l) = c * P t l := by
    filter_upwards [H] with t ⟨z, b, c, hy, hc⟩
    obtain ⟨c', hc'⟩ := (hp z b).1 j
    refine ⟨c' * c, fun l => ?_⟩
    rw [hy, congrFun hc' l, hc, smul_smul, Pi.smul_apply, smul_eq_mul]
  obtain ⟨c, hc⟩ := K.self_of_nhds
  refine ⟨c * P' i₀ / aeval (y 0) (p j i₀), funext fun l => ?_⟩
  have z1 : (fun t => aeval (y t) (p j l) * P t i₀) =ᶠ[𝓝 0] fun t => aeval (y t) (p j i₀) * P t l := by
    filter_upwards [K] with t ⟨c, hc⟩
    rw [hc, hc]
    ring
  have := ((dQ (p j l)).fun_mul (dP i₀)).unique (((dQ (p j i₀)).fun_mul (dP l)).congr_of_eventuallyEq z1)
  rw [zero_mul, zero_mul, zero_add, zero_add, hc l] at this
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff h₀]
  linear_combination -this

end TorsionFirstOrderStationary
open TorsionFirstOrderStationary

theorem still : StSeries → StStill := by
  intro hS ℓ _ g d X M μ x hμ hx h h0 j a
  obtain ⟨_, _, -, hr⟩ := h.self_of_nhds
  have dP := (diff_Pt hS (lt_of_lt_of_le two_pos M.two) hr.1.1 fun i => a i / ℓ ^ j).hasFDerivAt.comp_hasDerivAt 0
    hμ.differentiableAt.hasDerivAt
  refine key (M.tor j) (h0 ▸ hx.differentiableAt.hasDerivAt) dP ?_
  filter_upwards [h] with t ⟨z, T, hz, hT⟩
  refine ⟨z, T *ᵥ a, hz, ?_⟩
  have e1 : (intMat ℝ T *ᵥ fun i => (a i : ℝ) / ℓ ^ j) = fun i => ((T *ᵥ a) i : ℝ) / (ℓ ^ j : ℕ) := by
    funext i
    simp [mulVec, dotProduct, add_div, Finset.sum_div, mul_div_assoc]
  have := hT.2.2.2 fun i => a i / ℓ ^ j
  rw [chg, e1] at this
  exact this

end AbelianMotives.ClassicalResults₂.SiegelFamily
