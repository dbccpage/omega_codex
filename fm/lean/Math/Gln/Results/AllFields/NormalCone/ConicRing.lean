import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Localization.FractionRing

set_option autoImplicit false

open Polynomial

namespace MainClauses.ArithmeticGeometry.Mixed.DeformExists

variable {A : Type} [CommRing A] {u : A} {P : A[X][X]}

theorem rel (hP : P = C X * X - C (C u)) : AdjoinRoot.of P X * AdjoinRoot.root P = AdjoinRoot.of P (C u) := by
  have h : AdjoinRoot.mk P (C X * X - C (C u)) = 0 := by rw [← hP]; exact AdjoinRoot.mk_self
  rwa [map_sub, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_C, AdjoinRoot.mk_X, sub_eq_zero] at h

theorem univ (hP : P = C X * X - C (C u)) (B : Type) [CommRing B] (g : A →+* B) (σ τ : B) (h : σ * τ = g u) :
    ∃! φ : AdjoinRoot P →+* B, φ.comp ((AdjoinRoot.of P).comp C) = g ∧ φ (AdjoinRoot.of P X) = σ ∧ φ (AdjoinRoot.root P) = τ := by
  have e : P.eval₂ (eval₂RingHom g σ) τ = 0 := by simp [hP, h]
  refine existsUnique_of_exists_of_unique ⟨AdjoinRoot.lift _ τ e, RingHom.ext fun a => ?_, ?_, ?_⟩ ?_
  · simp [AdjoinRoot.lift_of]
  · simp [AdjoinRoot.lift_of]
  · simp
  · rintro φ ψ ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
    exact AdjoinRoot.ringHom_ext (Polynomial.ringHom_ext' (a1.trans b1.symm) (a2.trans b2.symm)) (a3.trans b3.symm)

theorem regular [IsDomain A] (hP : P = C X * X - C (C u)) (hu : u ≠ 0) (r : AdjoinRoot P) (h : AdjoinRoot.of P X * r = 0) : r = 0 := by
  induction r using AdjoinRoot.induction_on with
  | ih f =>
    rw [← AdjoinRoot.mk_C, ← map_mul, AdjoinRoot.mk_eq_zero] at h
    obtain ⟨g, hg⟩ := h
    have hp : Prime (C X : A[X][X]) := prime_C_iff.2 prime_X
    obtain h | ⟨g', rfl⟩ := hp.dvd_or_dvd (a := P) (b := g) ⟨f, hg.symm⟩
    · have := (C_dvd_iff_dvd_coeff _ _).1 h 0
      simp [hP, X_dvd_iff, hu] at this
    · rw [AdjoinRoot.mk_eq_zero]
      exact ⟨g', mul_left_cancel₀ hp.ne_zero (by rw [hg]; ring)⟩

theorem clears (hP : P = C X * X - C (C u)) (r : AdjoinRoot P) : ∃ (n : ℕ) (b : A[X]), AdjoinRoot.of P X ^ n * r = AdjoinRoot.of P b := by
  induction r using AdjoinRoot.induction_on with
  | ih f =>
    induction f using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨n, b, hb⟩ := hp
      obtain ⟨k, c, hc⟩ := hq
      refine ⟨n + k, X ^ k * b + X ^ n * c, ?_⟩
      rw [map_add, map_add, map_mul, map_mul, map_pow, map_pow, ← hb, ← hc]
      ring
    | monomial n a =>
      refine ⟨n, a * C u ^ n, ?_⟩
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, ← rel hP]
      ring

theorem domain [IsDomain A] (hP : P = C X * X - C (C u)) (hu : u ≠ 0) : IsDomain (AdjoinRoot P) := by
  have hi := IsFractionRing.injective A[X] (FractionRing A[X])
  have hx : algebraMap A[X] (FractionRing A[X]) X ≠ 0 := (map_ne_zero_iff _ hi).2 X_ne_zero
  obtain ⟨φ, ⟨h1, h2, -⟩, -⟩ := univ hP (FractionRing A[X]) ((algebraMap A[X] _).comp C) (algebraMap A[X] _ X)
    (algebraMap A[X] _ (C u) / algebraMap A[X] _ X) (mul_div_cancel₀ _ hx)
  have h3 : φ.comp (AdjoinRoot.of P) = algebraMap A[X] _ := Polynomial.ringHom_ext' h1 h2
  refine Function.Injective.isDomain φ ((injective_iff_map_eq_zero φ).2 fun r hr => ?_)
  obtain ⟨n, b, hb⟩ := clears hP r
  have h4 : algebraMap A[X] (FractionRing A[X]) b = 0 := by
    rw [← h3, RingHom.comp_apply, ← hb, map_mul, hr, mul_zero]
  rw [(map_eq_zero_iff _ hi).1 h4, map_zero] at hb
  clear hr
  induction n with
  | zero => simpa using hb
  | succ n ih => exact ih (regular hP hu _ (by rw [← hb]; ring))

theorem exists_ring [IsDomain A] (hu : u ≠ 0) : ∃ (R : Type) (_ : CommRing R) (i : A →+* R) (s t : R), IsDomain R ∧ s * t = i u ∧
    ∀ (B : Type) [CommRing B] (g : A →+* B) (σ τ : B), σ * τ = g u → ∃! φ : R →+* B, φ.comp i = g ∧ φ s = σ ∧ φ t = τ :=
  ⟨_, _, _, _, _, domain rfl hu, rel rfl, fun B _ => univ rfl B⟩

end MainClauses.ArithmeticGeometry.Mixed.DeformExists
