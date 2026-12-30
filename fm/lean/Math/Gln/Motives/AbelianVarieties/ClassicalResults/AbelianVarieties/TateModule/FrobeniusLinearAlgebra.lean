import Mathlib

set_option autoImplicit false

namespace AbelianMotives.ClassicalResults₂
open Polynomial

theorem separable_expand {k : Type*} [Field k] [CharZero k] {R : k[X]} {m : ℕ} (hm : 0 < m) (hR : R.Separable)
    (h0 : R.eval 0 ≠ 0) : (expand k m R).Separable := by
  rw [separable_def, derivative_expand]
  refine IsCoprime.mul_right (IsCoprime.map hR (expand k m).toRingHom) (IsCoprime.mul_right ?_ (IsCoprime.pow_right ?_))
  · rw [← map_natCast (C : k →+* k[X])]
    have hu : IsUnit (C (m : k)) := isUnit_C.2 (Ne.isUnit (Nat.cast_ne_zero.2 hm.ne'))
    obtain ⟨u, hu⟩ := hu.exists_left_inv
    exact ⟨0, u, by rw [zero_mul, zero_add, hu]⟩
  · refine (irreducible_X.coprime_iff_not_dvd.2 fun h => h0 ?_).symm
    rw [X_dvd_iff, coeff_zero_eq_eval_zero, expand_eval, zero_pow hm.ne'] at h
    exact h

theorem aeval_apply_eq_zero_of_squarefree {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {π : Module.End k V}
    {D Q : k[X]} (hD : Squarefree D) (nil : IsNilpotent (aeval π Q)) {v : V} (hv : aeval π D v = 0) :
    aeval π Q v = 0 := by
  classical
  obtain ⟨N, hN⟩ := nil
  have h1 : aeval π (EuclideanDomain.gcd D (Q ^ N)) v = 0 := by
    rw [EuclideanDomain.gcd_eq_gcd_ab, mul_comm D, map_add, map_mul, map_mul, map_pow, hN, zero_mul, add_zero,
      Module.End.mul_apply, hv, map_zero]
  obtain ⟨c, hc⟩ : EuclideanDomain.gcd D (Q ^ N) ∣ Q :=
    (hD.squarefree_of_dvd (EuclideanDomain.gcd_dvd_left _ _)).isRadical N _ (EuclideanDomain.gcd_dvd_right _ _)
  have h2 : aeval π Q = aeval π c * aeval π (EuclideanDomain.gcd D (Q ^ N)) := by rw [← map_mul, mul_comm, ← hc]
  rw [h2, Module.End.mul_apply, h1, map_zero]

theorem isSemisimple_of_retraction {k V : Type*} [Field k] [CharZero k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {π e : Module.End k V} {Q : k[X]} {m : ℕ} (hπ : Function.Injective π) (hQ : Squarefree Q)
    (nil : IsNilpotent (aeval π Q)) (hm : 0 < m) (c : Commute e (π ^ m)) (r : aeval π Q * e = 0)
    (f : ∀ v, aeval π Q v = 0 → e v = 0 → v = 0) : π.IsSemisimple := by
  obtain ⟨R, N, hR, hd, hN⟩ := exists_squarefree_dvd_pow_of_ne_zero (minpoly.ne_zero_of_finite k (π ^ m))
  have h0 : R.eval 0 ≠ 0 := fun h => by
    obtain ⟨v, hv⟩ := (Module.End.hasEigenvalue_of_isRoot (IsRoot.dvd h hd)).exists_hasEigenvector
    refine hv.2 (Module.End.iterate_injective hπ m ?_)
    rw [hv.apply_eq_smul, zero_smul, map_zero]
  have hD : Squarefree (expand k m R) := (separable_expand hm (PerfectField.separable_iff_squarefree.2 hR) h0).squarefree
  have hY : aeval (π ^ m) R ^ N = 0 := by
    obtain ⟨c, hc⟩ := hN
    rw [← map_pow, hc, map_mul, minpoly.aeval, zero_mul]
  have hc : Commute e (aeval (π ^ m) R) := by
    rw [aeval_eq_sum_range]
    exact Commute.sum_right _ _ _ fun i _ => (c.pow_right i).smul_right _
  have key : ∀ (i : ℕ) (v : V), e v = 0 → (aeval (π ^ m) R ^ i) v = 0 → v = 0 := by
    intro i
    induction i with
    | zero => exact fun v _ h => h
    | succ i ih =>
      intro v hv h
      rw [pow_succ, Module.End.mul_apply] at h
      have h1 := ih _ (by rw [← Module.End.mul_apply, hc.eq, Module.End.mul_apply, hv, map_zero]) h
      exact f v (aeval_apply_eq_zero_of_squarefree hD nil (by rwa [expand_aeval])) hv
  have hinj : Function.Injective e := (injective_iff_map_eq_zero e).2 fun v hv => key N v hv (by rw [hY]; rfl)
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero hQ (LinearMap.ext fun v => ?_)
  obtain ⟨w, rfl⟩ := LinearMap.injective_iff_surjective.1 hinj v
  rw [← Module.End.mul_apply, r]
  rfl

theorem exists_int_squarefree {k A : Type*} [Field k] [CharZero k] [Ring A] [Algebra k A] {P : ℤ[X]} (hP : P ≠ 0) {F : A}
    (hF : aeval F P = 0) : ∃ Q : ℤ[X], Squarefree (Q.map (algebraMap ℤ k)) ∧ IsNilpotent (aeval F Q) := by
  obtain ⟨Q, N, hQ, -, c, hc⟩ := exists_squarefree_dvd_pow_of_ne_zero
    ((Polynomial.map_ne_zero_iff (algebraMap ℤ ℚ).injective_int).2 hP)
  obtain ⟨b, hb0, hb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) Q
  set Q₀ := IsLocalization.integerNormalization (nonZeroDivisors ℤ) Q
  have hcomp : (algebraMap ℚ k).comp (algebraMap ℤ ℚ) = algebraMap ℤ k := RingHom.ext_int _ _
  have h1 : Q₀.map (algebraMap ℤ k) = C (b : k) * Q.map (algebraMap ℚ k) := by
    rw [← hcomp, ← Polynomial.map_map, hb, zsmul_eq_mul, Polynomial.map_mul, Polynomial.map_intCast, map_intCast]
  refine ⟨Q₀, ?_, N, ?_⟩
  · rw [h1]
    exact (Separable.unit_mul (isUnit_C.2 (Ne.isUnit (Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero hb0))))
      (PerfectField.separable_iff_squarefree.2 hQ).map).squarefree
  · rw [← aeval_map_algebraMap k, h1, ← map_pow, mul_pow, ← Polynomial.map_pow, hc, Polynomial.map_mul,
      Polynomial.map_map, hcomp, map_mul, map_mul, aeval_map_algebraMap, hF, zero_mul, mul_zero]

theorem isSemisimple_toLin'_of_retraction {k n : Type*} [Field k] [CharZero k] [Fintype n] [DecidableEq n]
    {F E : Matrix n n k} {Q : ℤ[X]} {m : ℕ} (hF : ∀ v, F.mulVec v = 0 → v = 0) (hQ : Squarefree (Q.map (algebraMap ℤ k)))
    (nil : IsNilpotent (aeval F Q)) (hm : 0 < m) (c : Commute E (F ^ m)) (r : aeval F Q * E = 0)
    (f : ∀ v, (aeval F Q).mulVec v = 0 → E.mulVec v = 0 → v = 0) : Module.End.IsSemisimple (Matrix.toLin' F) := by
  let T := Matrix.toLinAlgEquiv' (R := k) (n := n)
  have h1 : aeval (T F) (Q.map (algebraMap ℤ k)) = T (aeval F Q) := by
    rw [aeval_algHom_apply, aeval_map_algebraMap]
  refine isSemisimple_of_retraction (π := T F) (e := T E) ((injective_iff_map_eq_zero _).2 hF) hQ ?_ hm ?_ ?_ ?_
  · rw [h1]
    exact nil.map T
  · rw [← map_pow]
    exact c.map T
  · rw [h1, ← map_mul, r, map_zero]
  · rw [h1]
    exact f

end AbelianMotives.ClassicalResults₂
