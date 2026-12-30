import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalLifts.ConjugateThetaPointDefs

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.CanonicalLiftHeight
open ShtukaTheory.Abelian Matrix
open scoped Real

theorem lOnto : ConjugationMatrixInvertibleMod := by
  intro g σ τ τ' u N y' mk hN
  obtain ⟨k, hk, w, hw⟩ := mk.mul N hN
  have prim : IsPrimitiveRoot (ex (1 / N)) N := by
    have := Complex.isPrimitiveRoot_exp N hN.ne'
    rwa [ex, mul_one_div]
  have pow : ex (k / N) = ex (1 / N) ^ k := by
    rw [ex, ex, ← Complex.exp_int_mul]
    congr 1
    ring
  have prim' : IsPrimitiveRoot (ex (1 / N) ^ k) N := pow ▸ hk ▸ prim.map_of_injective σ.injective
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨i, -, hi⟩ := prim'.eq_pow_of_pow_eq_one prim.pow_eq_one
  have dvd : (N : ℤ) ∣ k * i - 1 := (prim.zpow_eq_one_iff_dvd _).1 (by
    rw [zpow_sub₀ (prim.ne_zero hN.ne'), _root_.zpow_mul, zpow_natCast, hi, zpow_one, div_self (prim.ne_zero hN.ne')])
  obtain ⟨c, hc⟩ := dvd
  let φ := (Int.castRingHom (ZMod N)).mapMatrix (m := HomologyBasisIndex g)
  let v : ComplexMultiplication.Mx g ℤ := -((i : ℤ) • (J (Fin g) ℤ * ((u N)ᵀ * J (Fin g) ℤ)))
  have zero (A : ComplexMultiplication.Mx g ℤ) : φ (N • A) = 0 := by
    ext a b
    simp [φ, -nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul (ZMod N)]
  have h1 : v * u N = 1 + N • (c • 1 - (i : ℤ) • (J (Fin g) ℤ * w)) := by
    rw [neg_mul, smul_mul_assoc, mul_assoc, sub_eq_iff_eq_add.1 hw, mul_add, Matrix.mul_smul, Matrix.mul_smul, J_squared,
      ← natCast_zsmul, ← natCast_zsmul, smul_sub, smul_smul (N : ℤ) c, ← hc]
    module
  have h2 : φ (u N) * φ v = 1 := by
    rw [mul_eq_one_comm, ← map_mul, h1, map_add, map_one, zero, add_zero]
  have h3 (a b) : (N : ℤ) ∣ (1 - u N * v) a b := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have : φ (1 - u N * v) = 0 := by rw [map_sub, map_mul, h2, map_one, sub_self]
    exact congrFun (congrFun this a) b
  choose B hB using h3
  refine ⟨v *ᵥ y', Matrix.of B *ᵥ y', ?_⟩
  have : 1 - u N * v = N • Matrix.of B := Matrix.ext fun a b => by
    rw [hB, Matrix.smul_apply, nsmul_eq_mul, Matrix.of_apply]
  rw [← smul_mulVec, ← this, mulVec_mulVec, ← add_mulVec, add_sub_cancel, one_mulVec]

end AbelianMotives.ClassicalResults₂.CanonicalLiftHeight
