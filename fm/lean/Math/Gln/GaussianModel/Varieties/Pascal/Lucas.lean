import Mathlib

noncomputable section

namespace GaussianVarieties.Pascal
open Polynomial Matrix
open scoped Kronecker

variable {A B : Type} [CommRing A] [CommRing B] {M n q p k l K : ℕ} {a b : A} {f : A[X]}

theorem exists_expand (h : p.Prime) (j : ℕ) (d : (p : A) ∣ b ^ p ^ j - a) : ∃ g, expand A (p ^ j) (X - C a) + C (p : A) * g = (X - C b) ^ p ^ j := by
  obtain ⟨c, d⟩ := d
  obtain ⟨r, e⟩ := exists_add_pow_prime_pow_eq h (X - C b) (C b) j
  replace d := congrArg C d
  exact ⟨-C c - (X - C b) * C b * r, by simp at d e ⊢; linear_combination e + d⟩

def matrixOf (n : ℕ) (T : A[X] →ₗ[A] A[X]) : Matrix (Fin n) (Fin n) A := .of fun u v => (T (X ^ v.1)).coeff u

abbrev remainder (a : A) (k : ℕ) : A[X] →ₗ[A] A[X] := modByMonicHom ((X - C a) ^ k)

def check (o : Option A) (k : ℕ) : A[X] →ₗ[A] A[X] := o.elim (1 - remainder 0 k) (remainder · k)

theorem matrixOf_one_sub (T : A[X] →ₗ[A] A[X]) : matrixOf n (1 - T) = 1 - matrixOf n T := by ext; simp [matrixOf, one_apply, Fin.ext_iff]

theorem remainder_zero [Nontrivial A] : matrixOf n (remainder (0 : A) k) = diagonal fun u => if u.1 < k then 1 else 0 := by
  ext u v
  obtain l | l := lt_or_ge v.1 k
  · simp +contextual [matrixOf, (modByMonic_eq_self_iff (monic_X_pow k) (p := (X ^ v.1 : A[X]))).2 (by simpa), diagonal_apply, Fin.ext_iff, l]
  · simp +contextual [matrixOf, (modByMonic_eq_zero_iff_dvd (monic_X_pow k)).2 (pow_dvd_pow (X : A[X]) l), diagonal_apply, l.not_gt]

theorem map_check (φ : A →+* B) (o) : (matrixOf n (check o k)).map φ = matrixOf n (check (o.map φ) k) := by
  have (a : A) (v u) : φ ((X ^ v %ₘ (X - C a) ^ k).coeff u) = (X ^ v %ₘ (X - C (φ a)) ^ k).coeff u := by
    rw [← coeff_map, map_modByMonic _ ((monic_X_sub_C a).pow k)]; simp
  ext u v; cases o
  · simpa [matrixOf, check] using this 0 v u
  · exact this ..

theorem sum_monomials (T : A[X] →ₗ[A] A) (h : f.degree < n) : ∑ r : Fin n, T (X ^ r.1) * f.coeff r = T f := by
  conv_rhs => rw [← sum_monomial_eq f, ← sum_fin _ (by simp) h]
  simp [← smul_X_eq_monomial, mul_comm]

theorem degree_remainder (v : Fin n) : (remainder a k (X ^ v.1)).degree < n := degree_modByMonic_le_left.trans_lt ((degree_X_pow_le _).trans_lt (by simp))

theorem remainder_mul [Nontrivial A] (a b : A) : matrixOf n (remainder a k) * matrixOf n (remainder b k) = matrixOf n (remainder b k) := by
  have monic (a : A) := (monic_X_sub_C a).pow k
  ext u v
  refine (sum_monomials (lcoeff A u ∘ₗ remainder a k) (degree_remainder v)).trans (congrArg (coeff · u) ((modByMonic_eq_self_iff (monic a)).2 ?_))
  simpa [degree_eq_natDegree (monic _).ne_zero, (monic_X_sub_C _).natDegree_pow] using degree_modByMonic_lt (X ^ v.1) (monic b)

theorem remainder_min [Nontrivial A] : matrixOf n (remainder a (min k n)) = matrixOf n (remainder a k) := by
  obtain l | l := le_total k n
  · simp [l]
  have monic := (monic_X_sub_C a).pow
  have {k} (l : n ≤ k) (v : Fin n) : X ^ v.1 %ₘ (X - C a) ^ k = X ^ v.1 := (modByMonic_eq_self_iff (monic k)).2 <| by
    simpa [degree_eq_natDegree (monic _).ne_zero, (monic_X_sub_C _).natDegree_pow] using v.2.trans_le l
  ext; simp [matrixOf, l, this]

def spread (M : ℕ) (c : Matrix (Fin n) (Fin n) A) : Matrix (Fin M) (Fin M) A :=
  .of fun u v => if h : u / (M / n) < n ∧ v / (M / n) < n ∧ u % (M / n) = v % (M / n) then c ⟨_, h.1⟩ ⟨_, h.2.1⟩ else 0

theorem spread_eq (c : Matrix (Fin n) (Fin n) A) : spread (n * q) c = (c ⊗ₖ 1).submatrix finProdFinEquiv.symm finProdFinEquiv.symm := by
  ext u v
  have a := u.divNat.2; have b := v.divNat.2
  simp only [Fin.coe_divNat] at a b
  simp [spread, Nat.mul_div_cancel_left q u.divNat.pos, a, b, one_apply, Fin.ext_iff]; rfl

def lucas (M n p : ℕ) : Matrix (Fin M) (Fin M) A := .of fun u v => if u = p * (v / (M / n)) + v % (M / n) then 1 else 0

def lucasIndexMatrix (M n p K : ℕ) : Matrix (Fin M) (Fin M) A := .of fun u v => if u = M / n * (v / p) + v % p ∧ v < K then 1 else 0

theorem lucas_mul (a : p ≤ q) (b : K ≤ p * n) : lucas (n * q) n p * lucasIndexMatrix (n * q) n p K = diagonal fun u => if u.1 < K then (1 : A) else 0 := by
  ext u v
  simp only [mul_apply, lucas, lucasIndexMatrix, of_apply, Nat.mul_div_cancel_left q u.divNat.pos]
  by_cases l : v < K
  · have r : v % p < q := (Nat.mod_lt _ (by nlinarith)).trans_le a
    have := Nat.div_lt_of_lt_mul (l.trans_le b)
    rw [Fintype.sum_eq_single ⟨q * (v / p) + v % p, by nlinarith⟩ (by simp +contextual [Fin.ext_iff])]
    simp +contextual [l, Nat.mul_add_div (Nat.zero_lt_of_lt r), Nat.div_eq_of_lt r, Nat.mod_eq_of_lt r, Nat.div_add_mod, diagonal_apply, Fin.ext_iff]
  · simp +contextual [l, diagonal_apply]

theorem check_lucas [Nontrivial A] (prime : p.Prime) (le : p ≤ q) (o : Option A) (h : o.elim (q * k ≤ K) fun b => (p : A) ∣ b ^ p - b ∧ K ≤ p * (k - l)) (u v) :
    (p : A) ^ l ∣ (matrixOf (n * q) (check o K) * lucas (n * q) n p * spread (n * q) (1 - matrixOf n (check o k)) : Matrix _ _ A) u v := by
  obtain ⟨⟨r, s⟩, rfl⟩ := finProdFinEquiv.surjective v
  let T := lcoeff A u ∘ₗ check o K ∘ₗ LinearMap.mulRight A (X ^ s.1) ∘ₗ (expand A p).toLinearMap
  have e (r : Fin n) : (matrixOf (n * q) (check o K) * lucas (n * q) n p : Matrix _ _ A) u (finProdFinEquiv (r, s)) = T (X ^ r.1) := by
    have w : p * ((s + q * r) / q) + (s + q * r) % q = p * r + s := by simp [Nat.add_mul_div_left _ _ s.pos, Nat.div_eq_of_lt s.2, Nat.mod_eq_of_lt s.2]
    simp only [mul_apply, lucas, of_apply, Nat.mul_div_cancel_left q r.pos, finProdFinEquiv_apply_val, w]
    rw [Fintype.sum_eq_single ⟨p * r + s, by nlinarith [r.2, s.2]⟩ (by simp +contextual [Fin.ext_iff])]
    simp [T, matrixOf, pow_add, pow_mul]
  suffices (p : A) ^ l ∣ T ((1 - check o k) (X ^ r.1)) by
    rw [← sum_monomials (n := n) T] at this
    · rw [mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, ← matrixOf_one_sub]
      generalize 1 - check o k = U at *
      simpa [-finProdFinEquiv_symm_apply, spread_eq, one_apply, e] using! this
    cases o
    · simpa [check] using degree_remainder (a := (0 : A)) (k := k) r
    · exact (degree_sub_le ..).trans_lt (max_lt (by simp) (degree_remainder r))
  obtain _ | b := o
  · have d := degree_modByMonic_lt (X ^ r.1) (monic_X_pow (R := A) k)
    suffices (expand A p (X ^ r.1 %ₘ X ^ k) * X ^ s.1).degree < (X ^ K : A[X]).degree by simp [T, check, (modByMonic_eq_self_iff (monic_X_pow K)).2 this]
    rw [degree_X_pow, degree_lt_iff_coeff_zero] at d ⊢
    intro j l
    simp only [coeff_mul_X_pow', coeff_expand prime.pos, ite_eq_right_iff]
    rintro a ⟨c, e⟩
    rw [e, Nat.mul_div_cancel_left _ prime.pos]
    exact d _ (by by_contra! n; have : j = p * c + s := (by omega); have h : q * k ≤ K := h; nlinarith [s.2])
  obtain ⟨g, e⟩ := exists_expand (a := b) (b := b) prime 1 (by simpa using h.1)
  have : expand A p ((1 - remainder b k) (X ^ r.1)) * X ^ s.1 ∈ Ideal.span {(X - C b) ^ K, C (p : A) ^ l} := by
    rw [pow_one, ← eq_sub_iff_add_eq, sub_eq_add_neg _ (_ * g), ← mul_neg] at e
    rw [LinearMap.sub_apply, modByMonicHom_apply, modByMonic_eq_sub_mul_div, Module.End.one_apply, sub_sub_cancel, map_mul, map_pow, e]
    have x : ((X - C b) ^ p) ^ (k - l) ∈ Ideal.span {(X - C b) ^ K, C (p : A) ^ l} := pow_mul (X - C b) p _ ▸ Ideal.pow_mem_of_pow_mem _ (Ideal.subset_span (by simp)) h.2
    obtain small | large := le_total k l
    · exact Ideal.mem_of_one_mem (by simpa [small] using x) _
    refine Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.add_pow_mem_of_pow_mem_of_le (n := l) _ x ?_ (by omega)))
    rw [mul_pow]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
  obtain ⟨x, y, e⟩ := Ideal.mem_span_pair.1 this
  refine ⟨(remainder b K y).coeff u, .trans (congrArg (lcoeff A u ∘ₗ remainder b K) e.symm) ?_⟩
  rw [← C_pow, mul_comm y, C_mul', map_add, map_smul]; simp [mul_self_modByMonic ((monic_X_sub_C b).pow K)]

end GaussianVarieties.Pascal
