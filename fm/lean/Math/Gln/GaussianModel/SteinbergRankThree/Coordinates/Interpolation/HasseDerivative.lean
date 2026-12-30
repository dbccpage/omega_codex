import Gln.GaussianModel.SteinbergRankThree.Coordinates.Interpolation.Defs

noncomputable section

namespace SteinbergRankThree.Coordinates
open MvPolynomial

variable {R S : Type} [CommRing R] [CommRing S] {f g : Pol R} {d d' : ℝ}

@[simp] theorem shifted_X (v : Fin 3 → R) (j) : shifted v (X j) = X j + C (v j) := aeval_X ..

@[simp] theorem shifted_C (v : Fin 3 → R) (c) : shifted v (C c) = C c := aeval_C ..

@[simp] theorem shifted_zero (f : Pol R) : shifted 0 f = f := by simp [shifted]

theorem shifted_shifted (u v : Fin 3 → R) (f) : shifted u (shifted v f) = shifted (u + v) f := by
  induction f using MvPolynomial.induction_on <;> simp [add_assoc, *]

theorem eval_shifted (u v : Fin 3 → R) (f) : eval u (shifted v f) = eval (u + v) f := by induction f using MvPolynomial.induction_on <;> simp [*]

theorem coeff_zero_shifted (v : Fin 3 → R) (f) : (shifted v f).coeff 0 = eval v f := by
  simpa [constantCoeff_eq] using eval_shifted 0 v f

theorem map_shifted (φ : R →+* S) (v : Fin 3 → R) (f) : map φ (shifted v f) = shifted (fun j => φ (v j)) (map φ f) := by
  induction f using MvPolynomial.induction_on <;> simp [*]

theorem shifted_aeval (v : Fin 3 → R) (j) (p : Polynomial R) : shifted v (p.aeval (X j)) = (p.taylor (v j)).aeval (X j) := by
  rw [← Polynomial.aeval_algHom_apply]; simp [Polynomial.taylor_apply, Polynomial.aeval_comp]

def pure₃ (p : Fin 3 → Polynomial R) : Pol R := ∏ j, Polynomial.aeval (X j : Pol R) (p j)

theorem coeff_pure₃ (p : Fin 3 → Polynomial R) (n) : (pure₃ p).coeff n = ∏ j, (p j).coeff (n j) := by
  simp only [pure₃, Fin.prod_univ_three]
  generalize p 0 = a, p 1 = b, p 2 = c
  induction a using Polynomial.induction_on' with
  | add _ _ u v => simp [add_mul, u, v]
  | monomial i a =>
  induction b using Polynomial.induction_on' with
  | add _ _ u v => simp only [map_add, add_mul, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Polynomial.coeff_add, u, v]
  | monomial j b =>
  induction c using Polynomial.induction_on' with
  | add _ _ u v => simp only [map_add, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Polynomial.coeff_add, u, v]
  | monomial k c =>
    simp only [Polynomial.aeval_monomial, algebraMap_eq, C_mul_X_pow_eq_monomial, monomial_mul_monomial, coeff_monomial, Polynomial.coeff_monomial]
    simp [Finsupp.ext_iff, Fin.forall_fin_succ]; grind

theorem shifted_pure₃ (v : Fin 3 → R) (p) : shifted v (pure₃ p) = pure₃ fun j => (p j).taylor (v j) := by simp [pure₃, shifted_aeval]

theorem eval_pure₃ (v : Fin 3 → R) (p) : eval v (pure₃ p) = ∏ j, (p j).eval (v j) := by
  simp [← coeff_zero_shifted, shifted_pure₃, coeff_pure₃]

theorem monomial_eq_pure₃ (n : Fin 3 →₀ ℕ) (c : R) : monomial n c = c • pure₃ fun j => .X ^ n j := by
  simp [monomial_eq, pure₃, smul_eq_C_mul]

@[elab_as_elim] theorem pure₃_induction {P : Pol R → Prop} (f) (add : ∀ f g, P f → P g → P (f + g))
    (pure : ∀ (c : R) (n : Fin 3 →₀ ℕ), P (c • pure₃ fun j => .X ^ n j)) : P f :=
  MvPolynomial.induction_on' f (fun n c => monomial_eq_pure₃ n c ▸ pure c n) add

theorem mem_below : f ∈ below R d ↔ ∀ n, f.coeff n ≠ 0 → ∀ j, (n j : ℝ) < d := by
  rw [below, mem_restrictSupport_iff]; simp [Set.subset_def]

theorem below_mono : Monotone (below R) := fun _ _ l _ h => mem_below.2 fun n e j => (mem_below.1 h n e j).trans_le l

theorem below_ceil (d : ℝ) : below R ⌈d⌉₊ = below R d := by ext; simp [mem_below, Nat.lt_ceil]

theorem mem_below_of_degreeOf (h : ∀ j, f.degreeOf j < d) : f ∈ below R d :=
  mem_below.2 fun _ e j => lt_of_le_of_lt (Nat.cast_le.2 (monomial_le_degreeOf j (mem_support_iff.2 e))) (h j)

theorem exists_mem_below (f : Pol R) : ∃ d : ℕ, f ∈ below R d :=
  ⟨f.totalDegree + 1, mem_below_of_degreeOf fun j => Nat.cast_lt.2 (Nat.lt_succ_of_le (f.degreeOf_le_totalDegree j))⟩

theorem mul_mem_below (h : f ∈ below R d) (h' : g ∈ below R d') : f * g ∈ below R (d + d') := mem_below.2 fun n e j => by
  rw [coeff_mul] at e
  obtain ⟨p, m, k⟩ := Finset.exists_ne_zero_of_sum_ne_zero e
  obtain rfl : p.1 + p.2 = n := by simpa using m
  simpa using add_lt_add (mem_below.1 h _ (left_ne_zero_of_mul k) j) (mem_below.1 h' _ (right_ne_zero_of_mul k) j)

theorem pure₃_mem_below {p : Fin 3 → Polynomial R} (h : ∀ j, (p j).natDegree < d) : pure₃ p ∈ below R d := mem_below.2 fun n e j =>
  lt_of_le_of_lt (Nat.cast_le.2 (Polynomial.le_natDegree_of_ne_zero fun z => e (coeff_pure₃ p n ▸ Finset.prod_eq_zero (Finset.mem_univ j) z))) (h j)

theorem map_mem_of_below {M : Type*} [AddCommGroup M] [Module R M] {N : Submodule R M} (φ : Pol R →ₗ[R] M) (h : f ∈ below R d)
    (k : ∀ n : Fin 3 → ℕ, (∀ j, n j < d) → φ (pure₃ fun j => .X ^ n j) ∈ N) : φ f ∈ N := by
  rw [f.as_sum, map_sum]
  exact sum_mem fun n m => by rw [monomial_eq_pure₃, map_smul]; exact N.smul_mem _ (k _ (mem_below.1 h n (mem_support_iff.1 m)))

theorem shifted_mem_below (h : f ∈ below R d) (v) : shifted v f ∈ below R d :=
  map_mem_of_below (shifted v).toLinearMap h fun n l => by
    rw [AlgHom.toLinearMap_apply, shifted_pure₃]
    exact pure₃_mem_below fun j => lt_of_le_of_lt (Nat.cast_le.2 (by rw [Polynomial.natDegree_taylor]; exact Polynomial.natDegree_X_pow_le _)) (l j)

def hasse (e : Fin 3 →₀ ℕ) : Pol R →ₗ[R] Pol R :=
  (basisMonomials (Fin 3) R).constr R fun n => pure₃ fun j => Polynomial.hasseDeriv (e j) (.X ^ n j)

private theorem hasse_pure₃_pow (e n : Fin 3 →₀ ℕ) : hasse e (pure₃ fun j => .X ^ n j : Pol R) = pure₃ fun j => Polynomial.hasseDeriv (e j) (.X ^ n j) := by
  rw [← one_smul R (pure₃ _), ← monomial_eq_pure₃]; exact (basisMonomials (Fin 3) R).constr_basis R _ n

theorem coeff_hasse (e n) (f : Pol R) : (hasse e f).coeff n = (∏ j, (n j + e j).choose (e j) : ℕ) * f.coeff (n + e) := by
  induction f using pure₃_induction with
  | add f g a b => simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, a, b, mul_add]
  | pure c k => simp only [map_smul, hasse_pure₃_pow, coeff_smul, coeff_pure₃, Polynomial.hasseDeriv_coeff, Finset.prod_mul_distrib]; simp [mul_left_comm]

theorem hasse_pure₃ (e) (p : Fin 3 → Polynomial R) : hasse e (pure₃ p) = pure₃ fun j => (p j).hasseDeriv (e j) := by
  ext n; simp [coeff_hasse, coeff_pure₃, Polynomial.hasseDeriv_coeff, Finset.prod_mul_distrib]

theorem shifted_hasse (v : Fin 3 → R) (e f) : shifted v (hasse e f) = hasse e (shifted v f) := by
  induction f using pure₃_induction with
  | add f g a b => simp only [map_add, a, b]
  | pure c k =>
    have (a k) (p : Polynomial R) : (p.hasseDeriv k).taylor a = (p.taylor a).hasseDeriv k := by
      ext n
      rw [Polynomial.taylor_coeff, ← LinearMap.comp_apply, Polynomial.hasseDeriv_comp, Nat.choose_symm_add]
      simp [Polynomial.hasseDeriv_coeff, Polynomial.taylor_coeff]
    simp only [map_smul, hasse_pure₃, shifted_pure₃, this]

theorem eval_hasse (v : Fin 3 → R) (e f) : eval v (hasse e f) = (shifted v f).coeff e := by
  rw [← coeff_zero_shifted, shifted_hasse, coeff_hasse]; simp

theorem hasse_mem_below (h : f ∈ below R d) (e) : hasse e f ∈ below R d := mem_below.2 fun n k j =>
  lt_of_le_of_lt (by simp) (mem_below.1 h _ (right_ne_zero_of_mul (coeff_hasse e n f ▸ k)) j)

end SteinbergRankThree.Coordinates
