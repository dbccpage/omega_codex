import Mathlib.RingTheory.Ideal.GoingUp
import Gln.ForMathlib.Compatibility.Lemmas
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Localization.Away.Basic

namespace ChangeOfWeight.SubringAction
open Polynomial

variable {R D K : Type} [CommRing R] [CommRing D] [IsDomain D] [Field K] [IsAlgClosed K]

theorem extHom (φ : R →+* D) (x : R →+* K) (u : R) (hu : IsUnit (φ u)) (hxu : x u ≠ 0)
    (hk : RingHom.ker φ ≤ RingHom.ker x) (hint : ∀ t, ∃ N : ℕ, φ.IsIntegralElem (φ u ^ N * t)) :
    ∃ z : D →+* K, z.comp φ = x := by
  classical
  let M := Submonoid.powers u
  let SL := Localization M
  have hM : ∀ y : M, IsUnit (φ y) := by
    rintro ⟨_, n, rfl⟩; simpa using hu.pow n
  have hM' : ∀ y : M, IsUnit (x y) := by
    rintro ⟨_, n, rfl⟩; simpa using (IsUnit.mk0 _ hxu).pow n
  let φL : SL →+* D := IsLocalization.lift (M := M) hM
  let xL : SL →+* K := IsLocalization.lift (M := M) hM'
  have hφ : φL.comp (algebraMap R SL) = φ := IsLocalization.lift_comp hM
  have hx : xL.comp (algebraMap R SL) = x := IsLocalization.lift_comp hM'
  let v : SL := IsLocalization.mk' SL (1 : R) (⟨u, 1, pow_one u⟩ : M)
  have hinv : φL v * φ u = 1 := by
    have e : algebraMap R SL u * v = 1 := by
      simpa using IsLocalization.mk'_spec' SL (1 : R) (⟨u, 1, pow_one u⟩ : M)
    rw [← hφ, RingHom.comp_apply, ← map_mul, mul_comm, e, map_one]
  let _ : Algebra SL D := φL.toAlgebra
  have hI : Algebra.IsIntegral SL D := ⟨fun t => by
    obtain ⟨N, hN⟩ := hint t
    have h1 : IsIntegral SL (φ u ^ N * t) := RingHom.isIntegralElem.of_comp (algebraMap R SL)
      (algebraMap SL D) (by rw [show (algebraMap SL D).comp (algebraMap R SL) = φ from hφ]; exact hN)
    have h2 : t = algebraMap SL D (v ^ N) * (φ u ^ N * t) := by
      rw [map_pow, ← mul_assoc, ← mul_pow]
      change t = (φL v * φ u) ^ N * t
      rw [hinv, one_pow, one_mul]
    rw [h2]; exact isIntegral_algebraMap.mul h1⟩
  have hker : RingHom.ker (algebraMap SL D) ≤ RingHom.ker xL := fun y hy => by
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective M y
    have h0 : φL (IsLocalization.mk' SL a s) = 0 := hy
    rw [IsLocalization.lift_mk'_spec, mul_zero] at h0
    have h3 : x a = 0 := hk h0
    show xL (IsLocalization.mk' SL a s) = 0
    rw [IsLocalization.lift_mk'_spec, mul_zero]; exact h3
  have : (RingHom.ker xL).IsPrime := RingHom.ker_isPrime xL
  obtain ⟨Q, hQ, hQc⟩ := CompatibilityTheory.Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (RingHom.ker xL) hker
  have : Q.IsPrime := hQ
  let p := Q.comap (algebraMap SL D)
  have hp : p ≤ RingHom.ker xL := hQc.le
  let xq : SL ⧸ p →+* K := Ideal.Quotient.lift p xL hp
  let _ : Algebra (SL ⧸ p) K := xq.toAlgebra
  have : Q.LiesOver p := ⟨rfl⟩
  have : Algebra.IsIntegral (SL ⧸ p) (D ⧸ Q) := inferInstance
  have : Module.IsTorsionFree (SL ⧸ p) (D ⧸ Q) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 Ideal.algebraMap_quotient_injective
  have : Module.IsTorsionFree (SL ⧸ p) K := by
    refine Module.isTorsionFree_iff_algebraMap_injective.2 fun a b h => ?_
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    have h' : xL a = xL b := h
    rw [Ideal.Quotient.eq]
    change a - b ∈ Ideal.comap (algebraMap SL D) Q
    rw [hQc, RingHom.mem_ker, map_sub, sub_eq_zero]; exact h'
  have : Nontrivial (SL ⧸ p) :=
    Ideal.Quotient.nontrivial_iff.2 (Ideal.comap_ne_top _ hQ.ne_top)
  have : Algebra.IsAlgebraic (SL ⧸ p) (D ⧸ Q) := Algebra.IsIntegral.isAlgebraic
  let L : D ⧸ Q →ₐ[SL ⧸ p] K := IsAlgClosed.lift
  refine ⟨(L : D ⧸ Q →+* K).comp (Ideal.Quotient.mk Q), RingHom.ext fun a => ?_⟩
  have e1 : φ a = algebraMap SL D (algebraMap R SL a) := by rw [← hφ]; rfl
  have e2 : Ideal.Quotient.mk Q (algebraMap SL D (algebraMap R SL a)) =
      algebraMap (SL ⧸ p) (D ⧸ Q) (Ideal.Quotient.mk p (algebraMap R SL a)) := rfl
  simp only [RingHom.comp_apply, e1, AlgHom.coe_toRingHom, e2, AlgHom.commutes]
  rw [← hx]; rfl

end ChangeOfWeight.SubringAction
