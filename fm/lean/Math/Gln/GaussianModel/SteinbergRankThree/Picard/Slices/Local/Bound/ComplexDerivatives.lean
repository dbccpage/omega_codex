import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Local.Bound.GridDerivatives
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Ideal

namespace SteinbergRankThree.Picard.Local.Bound
open Filter Finset MvPolynomial

variable {σ κ : Type} (τ : σ → ℂ) (p q g : MvPolynomial σ ℝ)

noncomputable def shift : MvPolynomial σ ℝ →ₐ[ℝ] MvPolynomial σ ℂ := aeval fun j => X j + C (τ j)

noncomputable def twist : MvPolynomial σ ℝ →ₗ[ℝ] MvPolynomial σ ℝ →ₗ[ℝ] ℝ := ((basisMonomials σ ℝ).constr ℝ).toLinearMap ∘ₗ
  ⟨⟨fun p m => fact m * ((shift τ p).coeff m).re, fun p q => by ext; simp [mul_add]⟩, fun c p => by ext; simp [mul_left_comm]⟩

theorem twist_monomial (m c) : twist τ p (monomial m c) = c * (fact m * ((shift τ p).coeff m).re) := by
  have : monomial m c = c • basisMonomials σ ℝ m := by simp [smul_monomial]
  rw [this, map_smul, twist, LinearMap.comp_apply, LinearEquiv.coe_coe, Module.Basis.constr_basis]; rfl

theorem eval_shift (y) : eval y (shift τ p) = aeval (fun j => y j + τ j) p := by
  induction p using MvPolynomial.induction_on <;> simp_all [shift]

theorem pderiv_shift (j) : pderiv j (shift τ p) = shift τ (pderiv j p) := by
  classical
  induction p using MvPolynomial.induction_on <;> simp_all [shift, Pi.single_apply, apply_ite (aeval _)]

theorem exists_rescaled {s : ℝ} (ne : s ≠ 0) (u : ℝ) : ∃ Q : MvPolynomial σ ℝ, (∀ j, Q.degreeOf j ≤ (shift τ p).degreeOf j) ∧
    (∀ y, eval y Q = u * (aeval (fun j => y j / s + τ j) p).re) ∧ ∀ g, jet s Q g = u * twist τ p g := by
  classical
  refine ⟨∑ m ∈ (shift τ p).support, monomial m (u * ((shift τ p).coeff m).re / s ^ m.degree), fun j => ?_, fun y => ?_, fun g => ?_⟩
  · refine degreeOf_le_iff.2 fun m h => monomial_le_degreeOf _ ?_
    contrapose h; simp_all [coeff_sum, coeff_monomial]
  · rw [← eval_shift, eval_eq (R := ℂ), map_sum, Complex.re_sum, mul_sum]
    refine sum_congr rfl fun m _ => ?_
    norm_cast
    simp only [Complex.re_mul_ofReal, eval_monomial, div_pow, prod_div_distrib, prod_pow_eq_pow_sum, Finsupp.prod, Finsupp.degree_apply]
    ring
  · induction g using MvPolynomial.induction_on' with
    | add => simp_all [mul_add]
    | monomial m c =>
      rw [jet_monomial, twist_monomial]
      by_cases h : (shift τ p).coeff m = 0 <;> simp [coeff_sum, coeff_monomial, h]
      field_simp

theorem fact_succ (m : σ →₀ ℕ) (j) : fact (m + .single j 1) = fact m * (m j + 1) := by
  unfold fact
  rw [← Finsupp.mul_prod_erase' _ j _ (by simp), ← Finsupp.mul_prod_erase' m j _ (by simp)]
  simp [Nat.factorial_succ]; ring

theorem jet_mul_X (j) : jet 1 p (g * X j) = jet 1 (pderiv j p) g := by
  induction g using MvPolynomial.induction_on' with
  | add => simp_all [add_mul]
  | monomial m c => simp only [X, monomial_mul_monomial, jet_monomial, coeff_pderiv, fact_succ]; ring

theorem twist_mul_X (j) : twist τ p (g * X j) = twist τ (pderiv j p) g := by
  induction g using MvPolynomial.induction_on' with
  | add => simp_all [add_mul]
  | monomial m c =>
    simp only [X, monomial_mul_monomial, twist_monomial, ← pderiv_shift, coeff_pderiv, fact_succ]
    rw [show (m j + 1 : ℂ) = (m j + 1 : ℝ) by simp, Complex.re_mul_ofReal]; ring

variable {τ p} {F : Finset σ} {N : ℕ}

variable (F N τ) in
noncomputable def truncatedExpRealPart : MvPolynomial σ ℝ := ∑ m ∈ F.finsupp fun _ => range (N + 1), ((m.prod (τ · ^ ·)).re / fact m) • monomial m 1

theorem twist_eq (off : ∀ j ∉ F, τ j = 0) (deg : p.totalDegree ≤ N) : twist τ p g = jet 1 p (g * truncatedExpRealPart τ F N) := by
  replace deg m (h : p.coeff m ≠ 0) j : m j ≤ N := (monomial_le_degreeOf j (mem_support_iff.2 h)).trans ((degreeOf_le_totalDegree ..).trans deg)
  induction g using MvPolynomial.induction_on generalizing p with
  | add f g a b => simp [add_mul, a deg, b deg]
  | mul_X g j ih =>
    rw [mul_right_comm, twist_mul_X, jet_mul_X, ih fun m h i => le_self_add.trans (deg (m + .single j 1) (left_ne_zero_of_mul (coeff_pderiv p m ▸ h)) i)]
  | C c =>
    rw [C_mul', map_smul, C_apply, twist_monomial, ← constantCoeff_eq, ← eval_zero, eval_shift, aeval_def, eval₂_eq, truncatedExpRealPart, map_sum]
    simp only [show fact (0 : σ →₀ ℕ) = 1 by simp [fact], Complex.re_sum, map_smul, jet_monomial, one_pow, one_mul, smul_eq_mul, Pi.zero_apply, zero_add,
      Complex.coe_algebraMap, Complex.re_ofReal_mul]
    congr 1
    classical
    refine sum_congr_of_eq_on_inter (fun m a b => ?_) (fun m _ b => by simp [notMem_support_iff.1 b]) fun m _ _ => ?_
    · obtain ⟨j, x, y⟩ := not_subset.1 fun s => b (mem_finsupp_iff.2 ⟨s, fun j _ => mem_range_succ_iff.2 (deg m (mem_support_iff.1 a) j)⟩)
      rw [prod_eq_zero x (by simpa [off j y] using x)]; simp
    · have := fact_pos m
      rw [Finsupp.prod]; field_simp

theorem continuous_twist {τ : ℝ → σ → ℂ} (cont : ∀ j, Continuous (τ · j)) (off : ∀ t, ∀ j ∉ F, τ t j = 0) : Continuous fun t => twist (τ t) p g := by
  simp only [fun t => twist_eq (p := p) g (off t) le_rfl, truncatedExpRealPart, mul_sum, map_sum, mul_smul_comm, map_smul, Finsupp.prod]
  fun_prop

variable (N) in
theorem exists_untwist (off : ∀ j ∉ F, τ j = 0) : ∃ w ∈ supported ℝ (F : Set σ), ∀ p g, totalDegree p ≤ N → twist τ p (w * g) = jet 1 p g := by
  classical
  refine ⟨∑ k ∈ range (N + 1), (1 - truncatedExpRealPart τ F N) ^ k, sum_mem fun k _ => pow_mem (sub_mem (one_mem _) (sum_mem fun m h => ?_)) _, fun p g deg => ?_⟩
  · exact Subalgebra.smul_mem _ (mem_supported.2 (by rw [vars_monomial one_ne_zero]; exact (mem_finsupp_iff.1 h).1)) _
  have low : 1 - truncatedExpRealPart τ F N ∈ idealOfVars σ ℝ := by
    rw [← pow_one (idealOfVars σ ℝ), mem_pow_idealOfVars_iff']
    simp [Finsupp.degree_eq_zero_iff, truncatedExpRealPart, coeff_sum, coeff_monomial, mem_finsupp_iff, fact]
  have kill f (h : f ∈ idealOfVars σ ℝ ^ (N + 1)) : jet 1 p f = 0 := by
    rw [f.as_sum, map_sum]
    refine sum_eq_zero fun m hm => ?_
    rw [jet_monomial, coeff_eq_zero_of_totalDegree_lt (deg.trans_lt ((mem_pow_idealOfVars_iff _ _).1 h m hm))]; simp
  rw [twist_eq _ off deg, ← sub_eq_zero, ← map_sub, ← kill _ (Ideal.mul_mem_left _ (-g) (Ideal.pow_mem_pow low _))]
  congr 1
  linear_combination g * geom_sum_mul_neg (1 - truncatedExpRealPart τ F N) (N + 1)

theorem jet_rename {f : κ → σ} (inj : f.Injective) (p g : MvPolynomial κ ℝ) : jet 1 (rename f p) (rename f g) = jet 1 p g := by
  induction g using MvPolynomial.induction_on' with
  | add => simp_all
  | monomial m c => simp [rename_monomial, jet_monomial, coeff_rename_mapDomain _ inj, fact, Finsupp.prod_mapDomain_index_inj inj]

theorem ext_nat {p q : MvPolynomial σ ℝ} (h : ∀ a : σ → ℕ, eval (fun j => (a j : ℝ)) p = eval (fun j => (a j : ℝ)) q) : p = q :=
  funext_set (fun _ => Set.range Nat.cast) (fun _ => Set.infinite_range_of_injective Nat.cast_injective) fun x hx => by
    choose a e using fun j => hx j trivial
    simpa [e] using h a

theorem exists_jet_eq [Fintype κ] (ψ : MvPolynomial κ ℝ →ₗ[ℝ] ℝ) (high : ∀ a : κ → ℕ, ∀ k ≥ N, ψ ((∑ j, (a j : ℝ) • X j) ^ k) = 0) :
    ∃ p, totalDegree p ≤ N ∧ (∀ g, jet 1 p g = ψ g) ∧
      ∀ a : κ → ℕ, eval (fun j => (a j : ℝ)) p = ∑ k ∈ range N, ψ ((∑ j, (a j : ℝ) • X j) ^ k) / k.factorial := by
  classical
  let A N := (Finsupp.finite_of_degree_lt (σ := κ) N).toFinset
  let p N : MvPolynomial κ ℝ := ∑ m ∈ A N, monomial m (ψ (monomial m 1) / fact m)
  have co N m : (p N).coeff m = if m.degree < N then ψ (monomial m 1) / fact m else 0 := by simp [p, A, coeff_sum, coeff_monomial]
  have ev N (a : κ → ℝ) : eval a (p N) = ∑ k ∈ range N, ψ ((∑ j, a j • X j) ^ k) / k.factorial := by
    have : ∑ m ∈ A N, (m.prod (a · ^ ·) / fact m) • monomial m (1 : ℝ) = ∑ k ∈ range N, (k.factorial : ℝ)⁻¹ • (∑ j, a j • X j) ^ k := by
      ext m
      have e : (m.degree.factorial : ℝ) = fact m * m.multinomial := by
        rw [Finsupp.multinomial_eq, fact, Finsupp.prod]; exact mod_cast (Nat.multinomial_spec ..).symm
      have ne : (m.multinomial : ℝ) ≠ 0 := right_ne_zero_of_mul (a := fact m) (by rw [← e]; positivity)
      simp only [coeff_sum, coeff_smul, coeff_linearCombination_X_pow_of_fintype, show (m.sum fun _ k => k) = m.degree from rfl, coeff_monomial,
        smul_eq_mul, mul_ite, mul_zero, sum_ite_eq, sum_ite_eq']
      exact if_congr (by simp [A]) (by rw [e]; field_simp) rfl
    convert congr(ψ $this) using 1 <;> simp only [p, map_sum, map_smul, eval_monomial, smul_eq_mul] <;> exact sum_congr rfl fun _ _ => by ring
  refine ⟨p N, Finset.sup_le fun m h => ?_, fun g => ?_, fun a => ev ..⟩
  · rw [mem_support_iff, co] at h; exact (ite_ne_right_iff.1 h).1.le
  induction g using MvPolynomial.induction_on' with
  | add f g a b => simp only [map_add, a, b]
  | monomial m c =>
    have : p N = p (N + m.degree + 1) := ext_nat fun a => by
      rw [ev, ev]; exact sum_subset (range_mono (by lia)) fun k _ h => by rw [high a k (by simpa using h), zero_div]
    rw [jet_monomial, this, co, ite_eq_left (by lia), one_pow, one_mul, mul_div_cancel₀ _ (fact_pos m).ne', ← smul_eq_mul, ← map_smul, smul_monomial]
    simp

end SteinbergRankThree.Picard.Local.Bound
