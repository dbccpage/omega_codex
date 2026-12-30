import Gln.GaussianModel.MaassForms.TwoLegs.Reciprocity.Sign.ZerosDetermineFactors

noncomputable section
namespace Maass.Legs.ReciprocityClassField.Sign
open GaussianFoundations Complex Filter Set GaussianFoundations.Zeros GaussianFoundations.Zeros.LFun GaussianFoundations.Statement
open GaussianFoundations.Motives.Conductors (Completes logLocalFactorProduct)
variable {a b b₀ b₁ : ℝ → ℂ} {s x y : ℂ} {r r' r₀ r₁ p : ℕ} {f g Λ Λ' Λ₀ Λ₁ : ℂ → ℂ}

theorem factorAt_sum {n : ℕ} (x : Fin n → ℂ) (u : ∀ i, ‖x i‖ = 1) (hp : p.Prime) (l : 0 < s.re) (e : ∀ j : ℕ, 0 < j → a (j * Real.log p) = ∑ i, x i ^ j) :
    factorAt a p s = (∏ i, (1 - x i * p ^ (-s)))⁻¹ := by
  rw [factorAt_unitary (U := Matrix.diagonal x) (Matrix.mem_unitaryGroup_iff.2 (by simp [Matrix.star_eq_conjTranspose, mul_conj', u])) hp
    (by simpa [Matrix.diagonal_pow]) l, ← Matrix.diagonal_smul, ← Matrix.diagonal_one, Matrix.diagonal_sub]
  simp [mul_comm]

theorem factorAt_rat (u : ‖x‖ = 1) (hp : p.Prime) (l : 0 < s.re) (e : ∀ j : ℕ, 0 < j → a (j * Real.log p) = x ^ j) : factorAt a p s = (1 - x * p ^ (-s))⁻¹ := by
  simpa using factorAt_sum (a := a) ![x] (by simpa) hp l (by simpa)

theorem factorAt_inert (u : ‖x‖ = 1) (hp : p.Prime) (l : 0 < s.re) (e : ∀ j : ℕ, 0 < j → a (j * Real.log p) = if Even j then 2 * x ^ (j / 2) else 0) :
    factorAt a p s = (1 - x * p ^ (-(2 * s)))⁻¹ := by
  obtain ⟨y, rfl⟩ := IsAlgClosed.exists_pow_nat_eq x two_pos
  rw [norm_pow, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero] at u
  rw [factorAt_sum ![y, -y] (by simpa) hp l fun j pos => ?_, ← mul_neg, cpow_ofNat_mul]
  · congr 1; simp; ring
  rw [e j pos]
  obtain ⟨k, rfl | rfl⟩ := j.even_or_odd'
  · simp [pow_mul, ← two_mul]
  · simp [pow_succ _ (2 * k)]

theorem exists_tail (h : Completes a r Λ) (N : ℕ) : ∃ E : ℂ → ℂ, (∀ s : ℂ, 0 < s.re → AnalyticAt ℂ E s) ∧
    (∀ s : ℂ, 1 < s.re → HasProd (fun p : {p : ℕ // p.Prime ∧ N ≤ p} => factorAt a p s) (E s / (s - 1) ^ r)) ∧
      ∀ s : ℂ, 0 < s.re → analyticOrderAt E s = analyticOrderAt Λ s := by
  obtain ⟨B, A, e⟩ := h.eq
  obtain ⟨d, b⟩ := h.bound
  let u (s : ℂ) := s ^ r * exp (arch k0 a s + B * s + A) * ∏ p ∈ N.primesBelow, factorAt a p s
  have n (s : ℂ) : ∏ p ∈ N.primesBelow, factorAt a p s ≠ 0 := Finset.prod_ne_zero_iff.2 fun _ _ => exp_ne_zero _
  have nz (s : ℂ) (l : 0 < s.re) : u s ≠ 0 := by simp [u, n, ne_zero_of_re_pos l]
  have an (s : ℂ) (l : 0 < s.re) : AnalyticAt ℂ u⁻¹ s := by
    have : DifferentiableOn ℂ (arch k0 a) {s | 0 < s.re} := fun s p => (hasDerivAt_archimedean_k0 h.measurable b p).differentiableAt.differentiableWithinAt
    exact (DifferentiableOn.analyticOnNhd (f := u) (.fun_mul (by fun_prop) (.fun_finsetProd fun p m =>
      (differentiableOn_loc (b := fun j => a (j * Real.log p)) (Nat.prime_of_mem_primesBelow m) fun _ _ => b _).cexp)) (isOpen_re 0) s l).inv (nz s l)
  refine ⟨Λ * u⁻¹, fun s l => (h.entire.analyticAt s).mul (an s l), fun s l => ?_, fun s l => ?_⟩
  · convert hasProd_factorAt b l N using 1
    have := slitPlane_ne_zero (slit l).1; have := slitPlane_ne_zero (slit l).2; have := n s
    simp only [Pi.mul_apply, Pi.inv_apply, u, e s l, logLocalFactorProduct, exp_add, mul_pow]; field_simp
  · rw [analyticOrderAt_mul (h.entire.analyticAt s) (an s l), (an s l).analyticOrderAt_eq_zero.2 (inv_ne_zero (nz s l)), add_zero]

theorem order_eq {P Q : ℂ → ℂ} (hf : ∀ s : ℂ, 0 < s.re → AnalyticAt ℂ f s) (hg : ∀ s : ℂ, 0 < s.re → AnalyticAt ℂ g s)
    (e : ∀ s : ℂ, 1 < s.re → f s / P s = g s / Q s) (dP : Differentiable ℂ P) (dQ : Differentiable ℂ Q) (n : ∀ z, z = s ∨ 1 < z.re → P z ≠ 0 ∧ Q z ≠ 0)
    (l : 0 < s.re) : analyticOrderAt f s = analyticOrderAt g s := by
  have := analyticOrderAt_congr (eventuallyEq_of_mem ((isOpen_re 0).mem_nhds l) (AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (z₀ := 2)
    (fun s l => (hf s l).mul (dQ.analyticAt s)) (fun s l => (hg s l).mul (dP.analyticAt s)) (convex_halfSpace_re_gt 0).isPreconnected (by simp)
      (((isOpen_re 1).eventually_mem (by simp)).mono fun s l => (div_eq_div_iff (n s (.inr l)).1 (n s (.inr l)).2).1 (e s l))))
  rwa [analyticOrderAt_mul (hf s l) (dQ.analyticAt s), analyticOrderAt_mul (hg s l) (dP.analyticAt s),
    (dP.analyticAt s).analyticOrderAt_eq_zero.2 (n s (.inl rfl)).1, (dQ.analyticAt s).analyticOrderAt_eq_zero.2 (n s (.inl rfl)).2, add_zero, add_zero] at this

theorem pole_ne (l : s.re ≠ 1) : (s - 1) ^ r ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 (ne_of_apply_ne re l))

theorem same_zeros (h : Completes a r Λ) (k : Completes b r' Λ') (e : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ j : ℕ, 0 < j → a (j * Real.log p) = b (j * Real.log p))
    (s : ℂ) (l : 0 < s.re) (u : s.re < 1) : analyticOrderAt Λ s = analyticOrderAt Λ' s := by
  obtain ⟨N, e⟩ := eventually_atTop.1 e
  obtain ⟨E, d, P, o⟩ := exists_tail h N; obtain ⟨E', d', P', o'⟩ := exists_tail k N
  rw [← o s l, ← o' s l]
  refine order_eq d d' (fun s l => (P s l).unique ((P' s l).congr_fun fun p => by simp only [factorAt, e p p.2.2 p.2.1 _ (PNat.pos _)]))
    (by fun_prop) (by fun_prop) (fun z m => ?_) l
  have : z.re ≠ 1 := m.elim (· ▸ u.ne) ne_of_gt
  exact ⟨pole_ne this, pole_ne this⟩

theorem same_zeros_of_ratio (h : Completed a r Λ) (k : Completed b r' Λ') (h₀ : Completes b₀ r₀ Λ₀) (h₁ : Completes b₁ r₁ Λ₁)
    (e : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ s : ℂ, 1 < s.re → factorAt b p s / factorAt a p s = factorAt b₀ p (2 * s) / factorAt b₁ p (2 * s))
    (s : ℂ) (l : 0 < s.re) (u : s.re < 1) : analyticOrderAt Λ₀ s = analyticOrderAt Λ₁ s := by
  obtain ⟨N, e⟩ := eventually_atTop.1 e
  obtain ⟨E, d, P, o⟩ := exists_tail h.toCompletes N; obtain ⟨E', d', P', o'⟩ := exists_tail k.toCompletes N
  obtain ⟨E₀, d₀, P₀, o₀⟩ := exists_tail h₀ N; obtain ⟨E₁, d₁, P₁, o₁⟩ := exists_tail h₁ N
  rw [← o₀ s l, ← o₁ s l]
  obtain ⟨s, rfl⟩ : ∃ t, s = 2 * t := ⟨s / 2, by ring⟩
  have re (s : ℂ) : (2 * s).re = 2 * s.re := by simp
  rw [re] at l u
  replace l : 0 < s.re := by linarith
  have two {E : ℂ → ℂ} (d : ∀ s : ℂ, 0 < s.re → AnalyticAt ℂ E s) (s : ℂ) (l : 0 < s.re) : AnalyticAt ℂ (E ∘ (2 * ·)) s := (d _ (by simpa)).comp (by fun_prop)
  have := order_eq (s := s) (P := fun s => (s - 1) ^ r' * (2 * s - 1) ^ r₁) (Q := fun s => (2 * s - 1) ^ r₀ * (s - 1) ^ r)
    (fun s l => (d' s l).mul (two d₁ s l)) (fun s l => (two d₀ s l).mul (d s l)) (fun s l => by
      have l' : 1 < (2 * s).re := by rw [re]; linarith
      simpa only [div_mul_div_comm] using! ((P' s l).mul (P₁ _ l')).unique (((P₀ _ l').mul (P s l)).congr_fun fun p =>
        (div_eq_div_iff (exp_ne_zero _) (exp_ne_zero _)).1 (e p p.2.2 p.2.1 s l))) (by fun_prop) (by fun_prop) (fun z m => by
      have : z.re ≠ 1 ∧ (2 * z).re ≠ 1 := by rw [re]; obtain rfl | m := m <;> constructor <;> linarith
      exact ⟨mul_ne_zero (pole_ne this.1) (pole_ne this.2), mul_ne_zero (pole_ne this.2) (pole_ne this.1)⟩) l
  have off : s.re ≠ 1 / 2 := by linarith
  rwa [analyticOrderAt_mul (d' s l) (two d₁ s l), analyticOrderAt_mul (two d₀ s l) (d s l), o s l, o' s l,
    (h.entire.analyticAt s).analyticOrderAt_eq_zero.2 (mt (h.riemann s) off), (k.entire.analyticAt s).analyticOrderAt_eq_zero.2 (mt (k.riemann s) off),
    zero_add, add_zero, analyticOrderAt_comp_of_deriv_ne_zero (by fun_prop) (by simp), analyticOrderAt_comp_of_deriv_ne_zero (by fun_prop) (by simp),
    eq_comm] at this

end Maass.Legs.ReciprocityClassField.Sign
