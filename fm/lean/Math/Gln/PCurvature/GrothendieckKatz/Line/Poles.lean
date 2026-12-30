import Gln.PCurvature.GrothendieckKatz.Line.Defs

noncomputable section

open Polynomial
open scoped Matrix

namespace GrothendieckKatz

namespace Poles

open Filter

variable {R ι : Type} [CommRing R] [Fintype ι]

section Denominators

variable {Q g h : R[X]} {B : Matrix ι ι R[X]} {u U : ι → R[X]}

def IsNumerator (Q : R[X]) (B : Matrix ι ι R[X]) (m : ℕ) (U : ι → R[X]) : Prop :=
  ∀ i, Q * derivative (U i) = (B *ᵥ U) i + (m : R[X]) * derivative Q * U i

theorem mul_derivative_pow (Q : R[X]) (m : ℕ) :
    Q * derivative (Q ^ m) = (m : R[X]) * derivative Q * Q ^ m := by
  cases m with
  | zero => simp
  | succ m =>
    rw [derivative_pow, Nat.add_sub_cancel, C_eq_natCast]
    ring

theorem iterate_derivative_natDegree (hh : h.Monic) :
    derivative^[h.natDegree] h = (h.natDegree.factorial : R[X]) := by
  rw [eq_C_of_natDegree_le_zero
    ((natDegree_iterate_derivative h h.natDegree).trans (Nat.sub_self _).le)]
  simp [coeff_iterate_derivative, Nat.descFactorial_self, hh.leadingCoeff]

theorem mul_derivative_mul_eq (hh : h.Monic) (hu : IsRationalSolution Q B h u)
    (hU : ∀ i, g * u i = h * U i) (i : ι) :
    Q * derivative g * u i = h * (Q * derivative (U i) - (B *ᵥ U) i) := by
  have hder := congrArg derivative (hU i)
  rw [derivative_mul, derivative_mul] at hder
  have hB : g * (B *ᵥ u) i = h * (B *ᵥ U) i := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by linear_combination B i j * hU j
  refine sub_eq_zero.1 (hh.mul_right_eq_zero_iff.1 ?_)
  linear_combination h * Q * hder - Q * derivative h * hU i - g * hu i - h * hB

theorem isNumerator_of_pow_mul_eq (hh : h.Monic) (hu : IsRationalSolution Q B h u) {m : ℕ}
    (hU : ∀ i, Q ^ m * u i = h * U i) : IsNumerator Q B m U := by
  refine fun i => sub_eq_zero.1 (hh.mul_right_eq_zero_iff.1 ?_)
  linear_combination u i * mul_derivative_pow Q m + (m : R[X]) * derivative Q * hU i -
    mul_derivative_mul_eq hh hu hU i

theorem dvd_pow_mul_iterate_derivative_mul (hh : h.Monic) (hu : IsRationalSolution Q B h u)
    (m : ℕ) : ∀ i, h ∣ Q ^ m * derivative^[m] h * u i := by
  induction m with
  | zero => simp
  | succ m ih =>
    choose U hU using ih
    refine fun i => ⟨Q * derivative (U i) - (B *ᵥ U) i - (m : R[X]) * derivative Q * U i, ?_⟩
    have hder := mul_derivative_mul_eq hh hu hU i
    rw [derivative_mul] at hder
    rw [Function.iterate_succ_apply']
    linear_combination hder - (m : R[X]) * derivative Q * hU i -
      derivative^[m] h * u i * mul_derivative_pow Q m

theorem dvd_pow_mul [Algebra ℚ R] (hh : h.Monic) (hu : IsRationalSolution Q B h u) {m : ℕ}
    (hm : h.natDegree ≤ m) (i : ι) : h ∣ Q ^ m * u i := by
  have hunit : IsUnit (h.natDegree.factorial : R[X]) := .natCast_factorial_of_algebra ℚ _
  have hdvd := dvd_pow_mul_iterate_derivative_mul hh hu h.natDegree i
  rw [iterate_derivative_natDegree hh, mul_right_comm, hunit.dvd_mul_right] at hdvd
  exact hdvd.trans (mul_dvd_mul_right (pow_dvd_pow Q hm) _)

theorem dvd_pow_mul_of_forall_dvd [Algebra ℚ R] (hQ : Q.Monic) (hh : h.Monic)
    (hu : IsRationalSolution Q B h u) {c : ℕ}
    (hc : ∀ m, c ≤ m → ∀ U, IsNumerator Q B m U → ∀ i, Q ∣ U i) : ∀ i, h ∣ Q ^ c * u i := by
  refine Nat.decreasingInduction' (P := fun m => ∀ i, h ∣ Q ^ m * u i) (fun m _ hm ih i => ?_)
    (le_max_left c h.natDegree) (dvd_pow_mul hh hu (le_max_right _ _))
  choose U hU using ih
  obtain ⟨V, hV⟩ := hc (m + 1) (by omega) U (isNumerator_of_pow_mul_eq hh hu hU) i
  refine ⟨V, sub_eq_zero.1 (hQ.mul_right_eq_zero_iff.1 ?_)⟩
  linear_combination hU i + h * hV

end Denominators

section Infinity

variable {Q : R[X]} {B : Matrix ι ι R[X]} {U : ι → R[X]} {w : ι → ℕ}

theorem coeff_X_mul_derivative (P : R[X]) (n : ℕ) :
    (X * derivative P).coeff n = n * P.coeff n := by
  cases n with
  | zero => simp
  | succ n => rw [coeff_X_mul, coeff_derivative, mul_comm, Nat.cast_succ]

theorem natDegree_X_mul_derivative_le {P : R[X]} {n : ℕ} (hP : P.natDegree ≤ n) :
    (X * derivative P).natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero] at hP ⊢
  intro m hm
  rw [coeff_X_mul_derivative, hP m hm, mul_zero]

theorem coeff_X_mul_mul {b P : R[X]} {d e t : ℕ} (hb : ∀ m, b.coeff m ≠ 0 → m + e + 1 ≤ d)
    (hP : P.natDegree ≤ t + e) :
    (X * (b * P)).coeff (t + d) = b.coeff (d - e - 1) * P.coeff (t + e) := by
  obtain rfl | hne := eq_or_ne b 0
  · simp
  have hdeg := hb b.natDegree (leadingCoeff_ne_zero.2 hne)
  rw [show t + d = d - e - 1 + (t + e) + 1 by omega, coeff_X_mul,
    coeff_mul_add_eq_of_natDegree_le (by omega) hP]

theorem IsNumerator.indicial_eq {c d t : ℕ} (hU : IsNumerator Q B c U) (hQ : Q.natDegree ≤ d)
    (hB : ∀ i j m, (B i j).coeff m ≠ 0 → m + w j + 1 ≤ d + w i)
    (ht : ∀ j, (U j).natDegree ≤ t + w j) (i : ι) :
    Q.coeff d * ((t : R) + w i - c * d) * (U i).coeff (t + w i) =
      ∑ j, (B i j).coeff (d + w i - w j - 1) * (U j).coeff (t + w j) := by
  have heuler : ∑ j, X * (B i j * U j) =
      Q * (X * derivative (U i)) - (c : R[X]) * (X * derivative Q * U i) := by
    rw [← Finset.mul_sum, show ∑ j, B i j * U j = (B *ᵥ U) i from rfl]
    linear_combination -(X : R[X]) * hU i
  rw [← Finset.sum_congr rfl fun j _ => coeff_X_mul_mul (hB i j) (ht j), ← finsetSum_coeff,
    heuler, add_left_comm t d, coeff_sub, coeff_natCast_mul,
    coeff_mul_add_eq_of_natDegree_le hQ (natDegree_X_mul_derivative_le (ht i)),
    coeff_mul_add_eq_of_natDegree_le (natDegree_X_mul_derivative_le hQ) (ht i),
    coeff_X_mul_derivative, coeff_X_mul_derivative, Nat.cast_add]
  ring

theorem natDegree_le_of_forall_coeff_eq_zero {δ : ℕ}
    (hδ : ∀ t, δ ≤ t → (∀ j, (U j).natDegree ≤ t + w j) → ∀ i, (U i).coeff (t + w i) = 0) :
    ∀ i, (U i).natDegree ≤ δ + w i := by
  obtain ⟨n, hn⟩ := Finite.exists_le fun i => (U i).natDegree
  refine Nat.decreasingInduction' (P := fun t => ∀ i, (U i).natDegree ≤ t + w i)
    (fun t _ ht ih i => ?_) (le_max_left δ n) fun i => (hn i).trans (by omega)
  exact (natDegree_le_pred (ih i) (hδ (t + 1) (by omega) ih i)).trans (by omega)

end Infinity

section Exponents

variable [Algebra ℚ R] (𝔪 : Ideal R) [𝔪.IsMaximal] {Q : R[X]}

theorem eventually_eval_notMem {p : R[X]} (hp : p.Monic) :
    ∀ᶠ m : ℕ in atTop, p.eval (m : R) ∉ 𝔪 := by
  have : CharZero (R ⧸ 𝔪) := algebraRat.charZero _
  rw [← Nat.cofinite_eq_atTop]
  filter_upwards [(Nat.cast_injective (R := R ⧸ 𝔪)).tendsto_cofinite.eventually
    (eventually_cofinite_not_isRoot (hp.map (Ideal.Quotient.mk 𝔪)).ne_zero)] with m hm
  rwa [IsRoot, eval_natCast_map, Ideal.Quotient.eq_zero_iff_mem] at hm

theorem eventually_eigenvector_eq_zero {S : Type} [CommRing S] [Algebra R S] [Module.Finite R S]
    (M : Matrix ι ι S) :
    ∀ᶠ m : ℕ in atTop, ∀ (T : Type) [CommRing T] (f : S →+* T),
      (∀ r ∉ 𝔪, IsUnit (f (algebraMap R S r))) →
      ∀ x : ι → T, (∀ i, ∑ j, f (M i j) * x j = m * x i) → ∀ i, x i = 0 := by
  classical
  have : Module.Finite R (Matrix ι ι S) := inferInstanceAs (Module.Finite R (ι → ι → S))
  obtain ⟨p, hp, hM⟩ := IsIntegral.of_finite R M
  filter_upwards [eventually_eval_notMem 𝔪 hp] with m hm T _ f hf x hx i
  obtain ⟨q, hq⟩ := X_sub_C_dvd_sub_C_eval (p := p) (a := (m : R))
  have hpoly : C (p.eval (m : R)) = p + q * (C (m : R) - X) := by linear_combination -hq
  have hmat : algebraMap R (Matrix ι ι S) (p.eval (m : R)) = aeval M q * (m - M) := by
    rw [← aeval_C M, hpoly, map_add, show aeval M p = 0 from hM]
    simp
  have hzero : f.mapMatrix (algebraMap R (Matrix ι ι S) (p.eval (m : R))) *ᵥ x = 0 := by
    rw [hmat, map_mul, map_sub, map_natCast, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec,
      show f.mapMatrix M *ᵥ x = (m : T) • x from funext hx, Matrix.natCast_mulVec, sub_self,
      Matrix.mulVec_zero]
  refine (hf _ hm).mul_right_eq_zero.1 ?_
  simpa [Matrix.algebraMap_eq_diagonal, Matrix.mulVec_diagonal] using congrFun hzero i

theorem eventually_dvd_numerator (hQ : Q.Monic) (hsep : Q.Separable) (B : Matrix ι ι R[X]) :
    ∀ᶠ m : ℕ in atTop, ∀ (T : Type) [CommRing T] (φ : R →+* T), (∀ r ∉ 𝔪, IsUnit (φ r)) →
      ∀ U, IsNumerator (Q.map φ) (B.map (Polynomial.map φ)) m U → ∀ i, Q.map φ ∣ U i := by
  have := hQ.finite_adjoinRoot
  obtain ⟨a, b, hab⟩ := hsep
  filter_upwards [eventually_eigenvector_eq_zero 𝔪 (B.map fun P => AdjoinRoot.mk Q (-b * P))]
    with m hm T _ φ hφ U hU i
  have hmap (P : R[X]) : AdjoinRoot.map φ Q (Q.map φ) dvd_rfl (AdjoinRoot.mk Q P) =
      AdjoinRoot.mk (Q.map φ) (P.map φ) := by
    rw [AdjoinRoot.map, AdjoinRoot.lift_mk, ← eval₂_map]
    exact AdjoinRoot.aeval_eq _
  have hbezout : a.map φ * Q.map φ + b.map φ * derivative (Q.map φ) = 1 := by
    simpa using congrArg (Polynomial.map φ) hab
  refine AdjoinRoot.mk_eq_zero.1 (hm _ (AdjoinRoot.map φ Q (Q.map φ) dvd_rfl) (fun r hr => ?_)
    (fun j => AdjoinRoot.mk (Q.map φ) (U j)) (fun j => ?_) i)
  · rw [AdjoinRoot.algebraMap_eq, AdjoinRoot.map_of]
    exact (hφ r hr).map _
  · have hdvd : Q.map φ ∣ -b.map φ * (B.map (Polynomial.map φ) *ᵥ U) j - (m : T[X]) * U j :=
      ⟨-b.map φ * derivative (U j) - (m : T[X]) * a.map φ * U j, by
        linear_combination b.map φ * hU j + (m : T[X]) * U j * hbezout⟩
    simpa [Matrix.mulVec, dotProduct, hmap, Finset.mul_sum, mul_assoc]
      using AdjoinRoot.mk_eq_mk.2 hdvd

theorem exists_natDegree_numerator_le (hQ : Q.Monic) {B : Matrix ι ι R[X]} {w : ι → ℕ}
    (hB : IsFuchsianAtInfinity Q B w) (c : ℕ) :
    ∃ δ : ℕ, ∀ (T : Type) [CommRing T] (φ : R →+* T), (∀ r ∉ 𝔪, IsUnit (φ r)) →
      ∀ U, IsNumerator (Q.map φ) (B.map (Polynomial.map φ)) c U →
      ∀ i, (U i).natDegree ≤ δ + w i := by
  classical
  obtain ⟨δ, hδ⟩ := eventually_atTop.1 <| eventually_eigenvector_eq_zero 𝔪 (S := R) <|
    Matrix.of fun i j => (B i j).coeff (Q.natDegree + w i - w j - 1) +
      if i = j then (c : R) * Q.natDegree - w i else 0
  refine ⟨δ, fun T _ φ hφ U hU => natDegree_le_of_forall_coeff_eq_zero fun t ht hdeg => ?_⟩
  refine hδ t ht T φ hφ (fun i => (U i).coeff (t + w i)) fun i => ?_
  have hind := hU.indicial_eq (w := w) natDegree_map_le
    (fun i j m hm => hB i j m fun h => hm (by simp [h])) hdeg i
  simp only [Matrix.map_apply, coeff_map, hQ.coeff_natDegree, map_one] at hind
  simp only [Matrix.of_apply, map_add, apply_ite φ, map_sub, map_mul, map_natCast, map_zero,
    add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Fintype.sum_ite_eq]
  linear_combination -hind

end Exponents

end Poles

theorem exists_pole_bound {R : Type} [CommRing R] [Algebra ℚ R] {ι : Type} [Fintype ι]
    [DecidableEq ι] (𝔪 : Ideal R) [𝔪.IsMaximal] {Q : R[X]} (hQ : Q.Monic) (hsep : Q.Separable)
    {B : Matrix ι ι R[X]} {w : ι → ℕ} (hB : IsFuchsianAtInfinity Q B w) :
    ∃ c δ : ℕ, ∀ (N : ℕ) (h : (R ⧸ 𝔪 ^ N)[X]) (u : ι → (R ⧸ 𝔪 ^ N)[X]), h.Monic →
      IsRationalSolution (Q.map (Ideal.Quotient.mk _))
        (B.map (Polynomial.map (Ideal.Quotient.mk _))) h u →
      ∀ i, ∃ P : (R ⧸ 𝔪 ^ N)[X], P.natDegree ≤ δ ∧
        Q.map (Ideal.Quotient.mk _) ^ c * u i = h * P := by
  obtain ⟨c, hc⟩ := Filter.eventually_atTop.1 (Poles.eventually_dvd_numerator 𝔪 hQ hsep B)
  obtain ⟨δ, hδ⟩ := Poles.exists_natDegree_numerator_le 𝔪 hQ hB c
  obtain ⟨n, hn⟩ := Finite.exists_le w
  refine ⟨c, δ + n, fun N h u hh hu i => ?_⟩
  have hunit : ∀ r ∉ 𝔪, IsUnit (Ideal.Quotient.mk (𝔪 ^ N) r) := fun r hr =>
    Ideal.Quotient.isUnit_mk_pow_of_notMem 𝔪 hr
  choose U hU using Poles.dvd_pow_mul_of_forall_dvd (c := c) (hQ.map _) hh hu
    fun m hm => hc m hm _ _ hunit
  have hdeg := hδ _ _ hunit U (Poles.isNumerator_of_pow_mul_eq hh hu hU) i
  exact ⟨U i, hdeg.trans (Nat.add_le_add_left (hn i) δ), hU i⟩

end GrothendieckKatz
