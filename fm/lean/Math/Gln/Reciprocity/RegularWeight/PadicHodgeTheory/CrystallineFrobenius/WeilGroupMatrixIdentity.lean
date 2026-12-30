import Mathlib
section

open scoped Matrix

namespace EichlerShimuraIwahori.WeilRelationMatrixIdentity
variable {T : Type} [CommRing T] {n : ℕ}

theorem key_rel (u fa : T →+* T) {Aa Ab c0 c1 Yt R' : Matrix (Fin n) (Fin n) T} {pa pb : T}
    (hc10 : c1 * c0 = 1) (fr : Ab * c1.map u = Aa * c1.map fa * R')
    (hYa : Aa * Yt.map fa = pa • (Yt * Aa)) (hYb : Ab * Yt.map u = pb • (Yt * Ab))
    (hunit : IsUnit (Aa * c1.map fa).det) :
    pa • (R' * (c0 * Yt * c1).map u) = pb • ((c0 * Yt * c1).map fa * R') := by
  have hu : c1.map u * c0.map u = 1 := by
    rw [← Matrix.map_mul, hc10, Matrix.map_one _ (map_zero _) (map_one _)]
  have hf : c1.map fa * c0.map fa = 1 := by
    rw [← Matrix.map_mul, hc10, Matrix.map_one _ (map_zero _) (map_one _)]
  have L : (Aa * c1.map fa) * (pa • (R' * (c0 * Yt * c1).map u)) = (pa * pb) • (Yt * (Ab * c1.map u)) := by
    calc (Aa * c1.map fa) * (pa • (R' * (c0 * Yt * c1).map u))
        = pa • (Aa * c1.map fa * R' * c0.map u * Yt.map u * c1.map u) := by
          simp only [Matrix.map_mul, Matrix.mul_smul, Matrix.mul_assoc]
      _ = pa • (Ab * (c1.map u * c0.map u) * Yt.map u * c1.map u) := by
          rw [← fr]; simp only [Matrix.mul_assoc]
      _ = pa • ((Ab * Yt.map u) * c1.map u) := by rw [hu, Matrix.mul_one]
      _ = (pa * pb) • (Yt * (Ab * c1.map u)) := by
          rw [hYb, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
  have R : (Aa * c1.map fa) * (pb • ((c0 * Yt * c1).map fa * R')) = (pa * pb) • (Yt * (Ab * c1.map u)) := by
    calc (Aa * c1.map fa) * (pb • ((c0 * Yt * c1).map fa * R'))
        = pb • (Aa * (c1.map fa * c0.map fa) * Yt.map fa * (c1.map fa * R')) := by
          simp only [Matrix.map_mul, Matrix.mul_smul, Matrix.mul_assoc]
      _ = pb • ((Aa * Yt.map fa) * (c1.map fa * R')) := by rw [hf, Matrix.mul_one]
      _ = (pa * pb) • (Yt * (Ab * c1.map u)) := by
          rw [hYa, fr, Matrix.smul_mul, smul_smul, mul_comm pb pa]
          simp only [Matrix.mul_assoc]
  have e := congrArg ((Aa * c1.map fa)⁻¹ * ·) (L.trans R.symm)
  simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul] at e
  exact e

end EichlerShimuraIwahori.WeilRelationMatrixIdentity
end
section

open Matrix

namespace EichlerShimuraIwahori.TraceFormNondegenerate
variable {F R : Type} [Field F] [CharZero F] [CommRing R] [Algebra F R] [FiniteDimensional F R] [IsReduced R]

omit [CharZero F] [FiniteDimensional F R] in
theorem vonNeumann [IsArtinianRing R] (x : R) : ∃ y, x = x ^ 2 * y := by
  obtain ⟨k, hk⟩ := IsArtinian.monotone_stabilizes (R := R) (M := R)
    ⟨fun k => OrderDual.toDual (Ideal.span {x ^ k}), fun a b h => by
      change Ideal.span {x ^ b} ≤ Ideal.span {x ^ a}
      exact Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow x h)⟩
  have e : Ideal.span {x ^ k} = Ideal.span {x ^ (k + 1)} := hk (k + 1) k.le_succ
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 (e ▸ Ideal.mem_span_singleton_self (x ^ k))
  have h0 : x ^ k * (1 - x * z) = 0 := by
    have : x ^ k * (1 - x * z) = x ^ k - z * x ^ (k + 1) := by ring
    rw [this, hz, sub_self]
  have hn : (x - x ^ 2 * z) ^ (k + 1) = 0 := by
    have e1 : x - x ^ 2 * z = x * (1 - x * z) := by ring
    rw [e1, mul_pow, pow_succ' x k, pow_succ (1 - x * z) k,
      show x * x ^ k * ((1 - x * z) ^ k * (1 - x * z)) = x * (x ^ k * (1 - x * z)) * (1 - x * z) ^ k by ring, h0,
      mul_zero, zero_mul]
  exact ⟨z, sub_eq_zero.1 (IsNilpotent.eq_zero ⟨k + 1, hn⟩)⟩

theorem nondeg {x : R} (hx : x ≠ 0) : ∃ y, Algebra.trace F R (x * y) ≠ 0 := by
  have : IsArtinianRing R := IsArtinianRing.of_finite F R
  obtain ⟨y, hy⟩ := vonNeumann x
  refine ⟨y, fun h => hx ?_⟩
  have he : IsIdempotentElem (Algebra.lmul F R (x * y)) := by
    rw [IsIdempotentElem, ← map_mul]
    congr 1
    calc x * y * (x * y) = x ^ 2 * y * y := by ring
      _ = x * y := by rw [← hy]
  rw [Algebra.trace_apply] at h
  have h0 := (LinearMap.IsIdempotentElem.trace_eq_zero_iff he).1 h
  have : x * y = 0 := by simpa using congrArg (fun f => f 1) h0
  rw [hy, pow_two, mul_assoc, this, mul_zero]

omit [CharZero F] [FiniteDimensional F R] [IsReduced R] in
theorem trace_aut (σ : R ≃ₐ[F] R) (x : R) : Algebra.trace F R (σ x) = Algebra.trace F R x := by
  rw [Algebra.trace_apply, Algebra.trace_apply, ← LinearMap.trace_conj' (Algebra.lmul F R x) σ.toLinearEquiv]
  congr 1
  ext y
  simp [LinearEquiv.conj_apply]

end EichlerShimuraIwahori.TraceFormNondegenerate
end
section

open Matrix

namespace EichlerShimuraIwahori.TracePairingSurjective
open EichlerShimuraIwahori.TraceFormNondegenerate
variable {F R : Type} [Field F] [CharZero F] [CommRing R] [Algebra F R] [FiniteDimensional F R] [IsReduced R]
  {n : ℕ}

theorem pair_zero {W : Matrix (Fin n) (Fin n) R} (h : ∀ Z, Algebra.trace F R (trace (W * Z)) = 0) : W = 0 := by
  ext i j
  by_contra hne
  obtain ⟨y, hy⟩ := nondeg (F := F) hne
  apply hy
  have := h (single j i y)
  rwa [trace_mul_single, op_smul_eq_mul] at this

omit [CharZero F] [FiniteDimensional F R] [IsReduced R] in
noncomputable def matrixTracePairing : Matrix (Fin n) (Fin n) R →ₗ[F] Module.Dual F (Matrix (Fin n) (Fin n) R) :=
  LinearMap.mk₂ F (fun Y Z => Algebra.trace F R (trace (Y * Z)))
    (fun Y Y' Z => by simp [add_mul, trace_add])
    (fun c Y Z => by simp [Matrix.smul_mul, trace_smul])
    (fun Y Z Z' => by simp [mul_add, trace_add])
    (fun c Y Z => by simp [Matrix.mul_smul, trace_smul])

theorem pair_surj (f : Module.Dual F (Matrix (Fin n) (Fin n) R)) :
    ∃ Y : Matrix (Fin n) (Fin n) R, ∀ Z, f Z = Algebra.trace F R (trace (Y * Z)) := by
  have inj : Function.Injective (matrixTracePairing (F := F) (R := R) (n := n)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro Y hY
    exact pair_zero fun Z => by simpa [matrixTracePairing] using LinearMap.congr_fun hY Z
  obtain ⟨Y, hY⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq).symm).1 inj f
  exact ⟨Y, fun Z => by rw [← hY]; rfl⟩

end EichlerShimuraIwahori.TracePairingSurjective
end
section

open Matrix

namespace EichlerShimuraIwahori.TraceCommutationSurjective
open EichlerShimuraIwahori.TraceFormNondegenerate EichlerShimuraIwahori.TracePairingSurjective
variable {F R : Type} [Field F] [CharZero F] [CommRing R] [Algebra F R] [FiniteDimensional F R] [IsReduced R]
  {n : ℕ}

theorem tr_comm (Y Z N : Matrix (Fin n) (Fin n) R) :
    trace (Y * (Z * N - N * Z)) = trace ((N * Y - Y * N) * Z) := by
  rw [mul_sub, sub_mul, trace_sub, trace_sub, ← Matrix.mul_assoc, trace_mul_comm (Y * Z) N, ← Matrix.mul_assoc,
    Matrix.mul_assoc Y N Z]

theorem tr_sigma (σ : R ≃ₐ[F] R) (W Z : Matrix (Fin n) (Fin n) R) :
    Algebra.trace F R (trace (W * Z.map σ)) = Algebra.trace F R (trace (W.map σ.symm * Z)) := by
  have e : W * Z.map σ = (W.map σ.symm * Z).map σ := by
    rw [Matrix.map_mul, Matrix.map_map]
    congr 1
    exact Matrix.ext fun i j => (σ.apply_symm_apply _).symm
  have e2 : trace ((W.map σ.symm * Z).map σ) = σ (trace (W.map σ.symm * Z)) := by
    rw [Matrix.trace, Matrix.trace, map_sum]
    rfl
  rw [e, e2, trace_aut]

theorem surj (σ : R ≃ₐ[F] R) (a a' N : Matrix (Fin n) (Fin n) R) (haa : a * a' = 1) (q : F)
    (h : ∀ Y : Matrix (Fin n) (Fin n) R, a * Y.map σ = q • (Y * a) → Y * N = N * Y → Y = 0)
    (Z : Matrix (Fin n) (Fin n) R) :
    ∃ Z1 Z2 : Matrix (Fin n) (Fin n) R, Z = (Z1 * N - N * Z1) - (q • (a * Z2.map σ * a') - Z2) := by
  let σM : Matrix (Fin n) (Fin n) R →ₗ[F] Matrix (Fin n) (Fin n) R := σ.toLinearMap.mapMatrix
  let L : Matrix (Fin n) (Fin n) R × Matrix (Fin n) (Fin n) R →ₗ[F] Matrix (Fin n) (Fin n) R :=
    (LinearMap.mulRight F N - LinearMap.mulLeft F N) ∘ₗ LinearMap.fst F _ _ -
      (q • (LinearMap.mulLeft F a ∘ₗ LinearMap.mulRight F a' ∘ₗ σM) - LinearMap.id) ∘ₗ LinearMap.snd F _ _
  have hLv : ∀ Z1 Z2, L (Z1, Z2) = (Z1 * N - N * Z1) - (q • (a * Z2.map σ * a') - Z2) := fun Z1 Z2 => by
    simp [L, σM, Matrix.mul_assoc]
  by_contra hZ
  have hlt : LinearMap.range L < ⊤ := lt_top_iff_ne_top.2 fun htop => hZ (by
    obtain ⟨⟨Z1, Z2⟩, hz⟩ := LinearMap.range_eq_top.1 htop Z
    exact ⟨Z1, Z2, by rw [← hz, hLv]⟩)
  obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
  obtain ⟨Y, hY⟩ := pair_surj f
  have hL : ∀ Z1 Z2, Algebra.trace F R (trace (Y * ((Z1 * N - N * Z1) - (q • (a * Z2.map σ * a') - Z2)))) = 0 :=
    fun Z1 Z2 => by rw [← hY, ← hLv]; exact hf (LinearMap.mem_range_self L (Z1, Z2))
  have h1 : N * Y - Y * N = 0 := pair_zero (F := F) fun Z1 => by
    have := hL Z1 0
    rw [← tr_comm]
    simpa using this
  have h2 : (q • (a' * Y * a)).map σ.symm - Y = 0 := pair_zero (F := F) fun Z2 => by
    have e1 : trace (Y * ((0 * N - N * 0) - (q • (a * Z2.map σ * a') - Z2))) =
        trace (Y * Z2) - q • trace ((a' * Y * a) * Z2.map σ) := by
      rw [Matrix.zero_mul, Matrix.mul_zero, sub_zero, zero_sub, mul_neg, mul_sub, trace_neg, trace_sub,
        Matrix.mul_smul, trace_smul, neg_sub]
      congr 2
      simp only [← Matrix.mul_assoc]
      rw [trace_mul_cycle (Y * a) (Z2.map σ) a']
      simp only [← Matrix.mul_assoc]
    have := hL 0 Z2
    rw [e1, LinearMap.map_sub, LinearMap.map_smul, tr_sigma] at this
    have e2 : (q • (a' * Y * a)).map σ.symm = q • (a' * Y * a).map σ.symm :=
      Matrix.ext fun i j => by simp only [Matrix.map_apply, Matrix.smul_apply, map_smul]
    rw [e2, sub_mul, trace_sub, Matrix.smul_mul, trace_smul, LinearMap.map_sub, LinearMap.map_smul, ← neg_eq_zero,
      neg_sub]
    exact this
  have h3 : a * Y.map σ = q • (Y * a) := by
    have e := congrArg (·.map σ) (sub_eq_zero.1 h2)
    simp only [Matrix.map_map] at e
    rw [show (⇑σ ∘ ⇑σ.symm : R → R) = id from funext σ.apply_symm_apply, Matrix.map_id] at e
    rw [← e, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, haa, Matrix.one_mul]
  have hY0 := h Y h3 (sub_eq_zero.1 h1).symm
  exact hf0 (LinearMap.ext fun Z => by simp [hY, hY0])

end EichlerShimuraIwahori.TraceCommutationSurjective
end
