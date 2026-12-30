import Mathlib

noncomputable section
namespace SteinbergForms.Local.Residue
open MvPolynomial Matrix Finset

variable {R B μ : Type} [CommRing R] [CommRing B]

theorem hom_sub_mem (φ ψ : MvPolynomial μ R →+* B) {I : Ideal B} (c : ∀ r, φ (C r) - ψ (C r) ∈ I) (x : ∀ j, φ (X j) - ψ (X j) ∈ I) (f) :
    φ f - ψ f ∈ I :=
  Ideal.Quotient.eq.1 <| RingHom.congr_fun (ringHom_ext (f := (Ideal.Quotient.mk I).comp φ) (g := (Ideal.Quotient.mk I).comp ψ)
    (fun r => Ideal.Quotient.eq.2 (c r)) fun j => Ideal.Quotient.eq.2 (x j)) f

theorem map_mem_of_span (φ : R →+* B) {I : Ideal B} {s : Set R} {f} (m : f ∈ Ideal.span s) (h : ∀ f ∈ s, φ f ∈ I) : φ f ∈ I :=
  (Ideal.span_le (I := I.comap φ)).2 h m

def off (x : μ → R) (j : μ) : MvPolynomial μ R := X j - C (x j)

theorem aeval_off (x : μ → R) (f : MvPolynomial μ R) : aeval (off x) (aeval (fun j => X j + C (x j)) f) = f := by
  rw [comp_aeval_apply]; simp [off]

theorem koszul {x : μ → R} {I : Ideal (MvPolynomial μ R)} {c : μ → MvPolynomial μ R} (h : ∀ i j, off x i * c j - off x j * c i ∈ I) (S : Finset μ)
    (s : μ → MvPolynomial μ R) (e : ∑ j ∈ S, s j * off x j = 0) : ∑ j ∈ S, s j * c j ∈ I := by
  classical
  induction S using Finset.cons_induction generalizing s with
  | empty => simp
  | cons i S n ih =>
    let φ := aeval (R := R) (Function.update X i (C (x i) : MvPolynomial μ R))
    have dv (j : μ) : off x i ∣ s j - φ (s j) := Ideal.mem_span_singleton.1 <| hom_sub_mem (.id _) φ.toRingHom (by simp) (fun j => by
      by_cases e : j = i <;> simp [φ, e, off, Ideal.mem_span_singleton]) _
    choose q hq using dv
    rw [sum_cons] at e ⊢
    have a : ∑ j ∈ S, φ (s j) * off x j = 0 := by
      have e := congr(φ $e)
      rw [map_add, map_mul, show φ (off x i) = 0 by simp [φ, off], mul_zero, zero_add, map_sum, map_zero] at e
      exact (sum_congr rfl fun j m => by simp [φ, off, ne_of_mem_of_not_mem m n]).trans e
    have b : off x i * (s i + ∑ j ∈ S, q j * off x j) = 0 := by
      simp only [mul_add, mul_sum, ← mul_assoc, ← hq, sub_mul, sum_sub_distrib]; linear_combination e - a
    replace b : s i + ∑ j ∈ S, q j * off x j = 0 := by
      generalize s i + _ = f at b
      have : aeval (fun j => X j + C (x j)) f = 0 := by
        have b := congr(aeval (fun j => X j + C (x j)) $b)
        rw [map_mul, map_zero, show aeval (fun j => X j + C (x j)) (off x i) = X i by simp [off]] at b
        exact (isRegular_X (n := i)).left.mul_left_eq_zero_iff.1 b
      rw [← aeval_off x f, this, map_zero]
    convert add_mem (ih _ a) (I.sum_mem (t := S) fun j _ => I.mul_mem_left (q j) (h i j)) using 1
    rw [eq_neg_of_add_eq_zero_left b, ← sum_neg_distrib, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by linear_combination c j * hq j

variable [Fintype μ]

theorem exists_taylor (x : μ → R) (f : MvPolynomial μ R) : ∃ q : μ → MvPolynomial μ R, ∑ j, q j * off x j = f - C (eval x f) :=
  Ideal.mem_span_range_iff_exists_fun.1 <| hom_sub_mem (I := .span (.range (off x))) (.id _) (C.comp (eval x)) (by simp) (fun j => Ideal.subset_span ⟨j, by simp [off]⟩) f

theorem det_mul_eq [DecidableEq μ] (A : Matrix μ μ R) (t : μ → R) (i) : A.det * t i = ∑ k, A.adjugate i k * (A *ᵥ t) k := by
  change _ = (A.adjugate *ᵥ (A *ᵥ t)) i
  simp [adjugate_mul, smul_mulVec]

theorem wiebe [DecidableEq μ] {x : μ → R} {I : Ideal (MvPolynomial μ R)} {A A' : Matrix μ μ (MvPolynomial μ R)} (e : A *ᵥ off x = A' *ᵥ off x)
    (h : ∀ k, (A' *ᵥ off x) k ∈ I) : A.det - A'.det ∈ I := by
  obtain ⟨S, H⟩ : ∃ S : Finset μ, ∀ k ∉ S, A k = A' k := ⟨univ, by simp⟩
  induction S using Finset.induction_on generalizing A with
  | empty => simp [show A = A' from funext fun k => H k (by simp)]
  | insert k S _ ih =>
    have a := @ih (A.updateRow k (A' k)) (by rw [updateRow_mulVec, e]; exact Function.update_eq_self k (A' *ᵥ off x)) fun j n => by
      by_cases e : j = k <;> simp [e, H, n]
    have row (s) : (A.updateRow k s).det = ∑ j, s j * A.adjugate j k := by
      simp [det_eq_sum_mul_adjugate_row (A.updateRow k s) k, adjugate_apply]
    have b := koszul (x := x) (I := I) (c := (A.adjugate · k)) (fun i j => by
      rw [adjugate_apply A j, mul_comm, det_mul_eq _ (off x), ← add_sum_erase _ _ (mem_univ k), add_sub_right_comm]
      refine add_mem (by simp [updateRow_mulVec, adjugate_apply, mul_comm]) (sum_mem fun l m => I.mul_mem_left _ ?_)
      simpa [updateRow_mulVec, ne_of_mem_erase m, e] using h l) univ (fun j => A k j - A' k j) (by
        simp only [sub_mul, sum_sub_distrib]; exact sub_eq_zero.2 (congrFun e k))
    simp only [sub_mul, sum_sub_distrib, ← row] at b
    simpa using add_mem b a

def top (L : ℕ) : μ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => L

@[simp] theorem top_apply (L) (j : μ) : top L j = L := rfl

omit [Fintype μ] in
theorem coeff_mul_X_pow {d : μ →₀ ℕ} {j n} (h : d j < n) (f : MvPolynomial μ R) : (f * X j ^ n).coeff d = 0 := by
  classical
  simp [X_pow_eq_monomial, coeff_mul_monomial', h.not_ge]

theorem coeff_top_eq_zero {L} {f : MvPolynomial μ R} (m : f ∈ Ideal.span (.range (X · ^ (L + 1)))) : f.coeff (top L) = 0 := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 m
  rw [coeff_sum]; exact sum_eq_zero fun j _ => coeff_mul_X_pow (by simp) _

theorem prod_X_pow (d : μ → ℕ) : ∏ j, (X j : MvPolynomial μ R) ^ d j = monomial (Finsupp.equivFunOnFinite.symm d) 1 := by
  simp [monomial_eq]

theorem coeff_mul_det [DecidableEq μ] {x : μ → R} {A : Matrix μ μ (MvPolynomial μ R)} {c L} (e : A *ᵥ off x = fun j => C c * X j ^ (L + 1))
    (f : MvPolynomial μ R) : (f * A.det).coeff (top L) = c ^ Fintype.card μ * eval x f := by
  let I := Ideal.span (.range fun j => (X j : MvPolynomial μ R) ^ (L + 1))
  have m (k) : (A *ᵥ off x) k ∈ I := e ▸ I.mul_mem_left _ (Ideal.subset_span ⟨k, rfl⟩)
  let h (j) : MvPolynomial μ R := ∑ i ∈ range (L + 1), X j ^ i * C (x j) ^ (L - i)
  have d : A *ᵥ off x = diagonal (fun j => C c * h j) *ᵥ off x := funext fun j => by
    have z : 0 = c * x j ^ (L + 1) := by simpa [mulVec, dotProduct, off] using congr(eval x ($e j))
    replace z := congr((C $z : MvPolynomial μ R))
    have : h j * off x j = _ := geom_sum₂_mul (X j) (C (x j)) (L + 1)
    rw [map_zero, map_mul, map_pow] at z
    rw [e, mulVec_diagonal, mul_assoc, this, mul_sub, ← z, sub_zero]
  have one : (∏ j, h j).coeff (top L) = 1 := by
    simp only [h, prod_univ_sum, prod_mul_distrib, prod_X_pow, ← C_pow, ← map_prod, mul_comm (monomial _ _), C_mul_monomial, coeff_sum, coeff_monomial]
    simp [top]
  obtain ⟨q, t⟩ := exists_taylor x f
  have a : (f - C (eval x f)) * A.det ∈ I := by
    rw [← t, sum_mul]
    exact sum_mem fun j _ => by
      rw [mul_assoc, mul_comm (off x j), det_mul_eq]; exact I.mul_mem_left _ (sum_mem fun k _ => I.mul_mem_left _ (m k))
  have b := coeff_top_eq_zero (wiebe d (d ▸ m))
  replace a := coeff_top_eq_zero a
  rw [det_diagonal, prod_mul_distrib, ← map_prod, coeff_sub, coeff_C_mul, one, prod_const, card_univ] at b
  rw [sub_mul, coeff_sub, coeff_C_mul] at a
  linear_combination a + eval x f * b

end SteinbergForms.Local.Residue
