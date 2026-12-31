import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.PrimePowers

noncomputable section
namespace AutomorphicGLn.Converse
open AutomorphicGLn.Statement MvPolynomial

variable {k : Type} [Field k] [NumberField k] (c : ℂ) (n n' : Power k) (b B : Poly k)

theorem field_apply : field c n B = X n * B + C c * (C (drift n) * B + C ((n.2 : ℕ) : ℂ) * pderiv (conjPower n) B) := by
  simp only [field, C_mul']; rfl

omit [NumberField k] in
theorem pderiv_swap : pderiv n (pderiv n' B) = pderiv n' (pderiv n B) := by
  classical
  induction B using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p m h =>
    simp only [pderiv_mul, map_add, h, pderiv_X, Pi.single_apply]
    split_ifs <;> simp; ring

omit [NumberField k] in
@[simp] theorem translate_X (a : Power k → ℂ) : translate a (X n) = X n + C (a n) := aeval_X _ _

omit [NumberField k] in
theorem translate_C (a : Power k → ℂ) : translate a (C c) = C c := aeval_C _ _

omit [NumberField k] in
theorem pderiv_translate (a : Power k → ℂ) : pderiv n (translate a B) = translate a (pderiv n B) := by
  classical
  induction B using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p m h => simp [h, pderiv_X, Pi.single_apply, apply_ite (translate a)]

theorem wick_monomial (m : Power k →₀ ℕ) : wick c (monomial m 1) = (m.toMultiset.toList.map (field c)).prod 1 :=
  (basisMonomials (Power k) ℂ).constr_basis ℂ _ m

@[simp] theorem wick_one : wick c (1 : Poly k) = 1 := by simpa using wick_monomial (k := k) c 0

theorem wick_C_mul (a : ℂ) : wick c (C a * B) = C a * wick c B := by simp only [C_mul', map_smul]

@[simp] theorem wick_C (a : ℂ) : wick c (C a : Poly k) = C a := by simpa using wick_C_mul (k := k) c 1 a

theorem gauss_apply : gauss B = constantCoeff (wick 1 B) := rfl

@[simp] theorem gauss_C (a : ℂ) : gauss (C a : Poly k) = a := by simp [gauss_apply]

@[simp] theorem gauss_one : gauss (1 : Poly k) = 1 := by simp [gauss_apply]

theorem gauss_C_mul (a : ℂ) : gauss (C a * B) = a * gauss B := by rw [C_mul', map_smul, smul_eq_mul]

@[simp] theorem normal_C (a : ℂ) : normal (C a : Poly k) = C a := wick_C _ _

@[simp] theorem normal_one : normal (1 : Poly k) = 1 := wick_one _

theorem normal_C_mul (a : ℂ) : normal (C a * B) = C a * normal B := wick_C_mul _ _ _

variable [IsImaginaryQuadratic k]

theorem commute_field : Commute (field c n) (field c n') := by
  have : (C ((n.2 : ℕ) : ℂ) : Poly k) * pderiv (conjPower n) (X n') = C ((n'.2 : ℕ) : ℂ) * pderiv (conjPower n') (X n) := by
    by_cases h : n' = conjPower n
    · simp [h]
    · rw [pderiv_X_of_ne h, pderiv_X_of_ne fun e => h (by simp [e])]; simp
  refine LinearMap.ext fun B => ?_
  simp only [Module.End.mul_apply]
  rw [field_apply c n, field_apply c n' (field c n B), field_apply, field_apply]
  simp only [map_add, pderiv_mul, pderiv_C, pderiv_swap (conjPower n)]
  linear_combination C c * B * this

theorem wick_X_mul : wick c (X n * B) = field c n (wick c B) := by
  suffices wick c ∘ₗ LinearMap.mulLeft ℂ (X n) = field c n ∘ₗ wick c by
    simpa only [LinearMap.comp_apply, LinearMap.mulLeft_apply] using LinearMap.congr_fun this B
  refine (basisMonomials (Power k) ℂ).ext fun m => ?_
  have : ((Finsupp.single n 1 + m).toMultiset.toList).Perm (n :: m.toMultiset.toList) := by
    rw [← Multiset.coe_eq_coe, ← Multiset.cons_coe]; simp
  simp only [coe_basisMonomials, LinearMap.comp_apply, LinearMap.mulLeft_apply]
  rw [X, monomial_mul_monomial, one_mul, wick_monomial, wick_monomial,
    (this.map _).prod_eq' (List.pairwise_map.2 (List.pairwise_of_forall (commute_field c · ·))),
    List.map_cons, List.prod_cons, Module.End.mul_apply]

theorem pderiv_wick : pderiv n (wick c B) = wick c (pderiv n B) := by
  classical
  induction B using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p m h =>
    obtain ⟨a, ha⟩ : ∃ a, pderiv n (X m : Poly k) = C a := ⟨if m = n then 1 else 0, by simp [pderiv_X, Pi.single_apply]⟩
    rw [mul_comm]
    simp only [pderiv_mul, map_add, wick_X_mul, field_apply, pderiv_C, pderiv_swap n, h, ha, wick_C_mul]
    ring

theorem translate_wick (a : Power k → ℂ) : translate a (wick c B) = wick c (translate a B) := by
  induction B using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p m h =>
    rw [mul_comm]
    simp only [map_add, map_mul, translate_X, translate_C, add_mul, wick_X_mul, field_apply, ← pderiv_translate, h, wick_C_mul]
    ring

theorem translate_normal (a : Power k → ℂ) : translate a (normal b) = normal (translate a b) := translate_wick _ _ _

theorem pderiv_normal : pderiv n (normal b) = normal (pderiv n b) := pderiv_wick _ _ _

theorem normal_X_mul :
    normal (X n * b) = (X n - C (drift n)) * normal b - C ((n.2 : ℕ) : ℂ) * normal (pderiv (conjPower n) b) := by
  simp only [normal, wick_X_mul, field_apply, pderiv_wick, map_neg, map_one]; ring

@[simp] theorem normal_X : normal (X n) = X n - C (drift n) := by simpa using normal_X_mul n 1

theorem gauss_X_mul : gauss (X n * B) = drift n * gauss B + (n.2 : ℕ) * gauss (pderiv (conjPower n) B) := by
  simp [gauss_apply, wick_X_mul, field_apply, pderiv_wick]

@[simp] theorem gauss_X : gauss (X n) = drift n := by simpa using gauss_X_mul n 1

theorem gauss_normal_X_mul : gauss (normal (X n * b) * B) = (n.2 : ℕ) * gauss (normal b * pderiv (conjPower n) B) := by
  simp only [normal_X_mul, sub_mul, mul_assoc, map_sub, gauss_C_mul, gauss_X_mul, pderiv_mul, map_add, pderiv_normal]
  ring

end AutomorphicGLn.Converse
