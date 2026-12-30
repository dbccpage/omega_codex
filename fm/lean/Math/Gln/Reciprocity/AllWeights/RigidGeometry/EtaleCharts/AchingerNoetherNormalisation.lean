import Gln.Reciprocity.AllWeights.RigidGeometry.Normalisation.Defs
import Gln.Reciprocity.AllWeights.RigidGeometry.EtaleCharts.JacobianCriterion
import Gln.Reciprocity.AllWeights.Schemes.IntegralModels.NoetherNormalisation

noncomputable section

open MvPolynomial

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {p : ℕ} [Fact p.Prime]

namespace Achinger

theorem finite_expand {O : Type} [CommRing O] {d N : ℕ} (hN : N ≠ 0) :
    (expand (σ := Fin d) (R := O) N).toRingHom.Finite := by
  refine RingHom.IsIntegral.to_finite (fun f => ?_) ?_
  · induction f using MvPolynomial.induction_on with
    | C a =>
      have := (expand (σ := Fin d) (R := O) N).toRingHom.isIntegralElem_map (x := C a)
      simpa using this
    | add f g hf hg => exact hf.add _ hg
    | mul_X f j hf =>
      exact hf.mul _ ⟨Polynomial.X ^ N - Polynomial.C (X j), Polynomial.monic_X_pow_sub_C _ hN, by simp⟩
  · refine RingHom.FiniteType.of_comp_finiteType (f := algebraMap O _) ?_
    rw [AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap]
    exact RingHom.finiteType_algebraMap.2 inferInstance

theorem etale_away {A R : Type} [CommRing A] [CommRing R] (f : A →+* R) (r : R) (T T' : Type) [CommRing T] [CommRing T']
    [Algebra R T] [Algebra R T'] [IsLocalization.Away r T] [IsLocalization.Away r T']
    (h : ((algebraMap R T).comp f).Etale) : ((algebraMap R T').comp f).Etale := by
  let e := IsLocalization.algEquiv (Submonoid.powers r) T T'
  have := RingHom.Etale.stableUnderComposition _ _ h (RingHom.Etale.of_bijective (f := e.toAlgHom.toRingHom) e.bijective)
  convert this using 1
  exact RingHom.ext fun a => (e.commutes (f a)).symm

theorem exists_nearFinite {d : ℕ} {R : Type} [CommRing R] [Algebra ℤ_[p] R] (h : Framed p d R)
    (tf : ∀ x : R, (p : R) * x = 0 → x = 0) : ∃ z : Fin d → R, NearFinite p (aeval (R := ℤ_[p]) z).toRingHom := by
  obtain ⟨y, hy⟩ := h.exists_finite tf
  obtain ⟨ft, x, hx⟩ := h
  obtain ⟨D, hD⟩ := exists_derivations hx
  let S := Localization.Away (p : R)
  obtain ⟨⟨_, a, rfl⟩, ha⟩ := IsLocalization.exist_integer_multiples_of_finite (Submonoid.powers (p : R)) x
  obtain ⟨⟨_, m, rfl⟩, hm⟩ := IsLocalization.exist_integer_multiples_of_finite (Submonoid.powers (p : R))
    fun i : Fin d × Fin d => D i.1 (algebraMap R S (y i.2))
  choose u hu using ha
  choose c hc using hm
  simp only [Algebra.smul_def, map_pow, map_natCast] at hu hc
  let N := p ^ (a + m + 2)
  have hN : N ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  let z : Fin d → R := fun j => y j ^ N + p * u j
  let M : Matrix (Fin d) (Fin d) R := Matrix.of fun l j => y j ^ (N - 1) * c (l, j)
  obtain ⟨w, hw⟩ : ∃ w : R, (1 + (p : R) • M).det = 1 + p * w :=
    ⟨_, by rw [Matrix.det_one_add_smul, add_assoc, sq, ← mul_assoc, ← add_mul, mul_comm]⟩
  have hJ : (Matrix.of fun l j => D l (algebraMap R S (z j))) =
      (p : S) ^ (a + 1) • (algebraMap R S).mapMatrix (1 + (p : R) • M) := by
    ext l j
    have h1 : algebraMap R S (z j) = algebraMap R S (y j) ^ N + (p ^ (a + 1) : ℕ) • x j := by
      simp only [z, map_add, map_mul, map_pow, map_natCast, nsmul_eq_mul, Nat.cast_pow]
      rw [hu j]
      ring
    have h2 : (algebraMap R S).mapMatrix (1 + (p : R) • M) l j =
        (if l = j then 1 else 0) + p * (algebraMap R S (y j) ^ (N - 1) * (p ^ m * D l (algebraMap R S (y j)))) := by
      rw [← hc (l, j)]
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        map_add, map_mul, map_natCast, show M l j = y j ^ (N - 1) * c (l, j) from rfl,
        map_mul, map_pow, apply_ite (algebraMap R S), map_one, map_zero]
    rw [Matrix.of_apply, Matrix.smul_apply, h2, h1, map_add, map_nsmul, hD, Derivation.leibniz_pow]
    simp only [nsmul_eq_mul, smul_eq_mul, N, Nat.cast_pow]
    ring
  refine ⟨z, ?_, ?_, w, ?_⟩
  · refine RingHom.FiniteType.of_comp_finiteType (f := algebraMap ℤ_[p] _) ?_
    rw [AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap]
    exact RingHom.finiteType_algebraMap.2 ft
  · convert hy.comp (finite_expand hN) using 1
    refine MvPolynomial.ringHom_ext (fun c => by simp) fun j => ?_
    have : Ideal.Quotient.mk (Ideal.span {(p : R)}) (z j) = Ideal.Quotient.mk _ (y j ^ N) := by
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
      exact ⟨u j, by simp [z]⟩
    simpa using this
  · let T := Localization.Away (algebraMap R S (1 + p * w))
    have : IsLocalization.Away ((p : R) * (1 + p * w)) T := IsLocalization.Away.mul' S T _ _
    refine etale_away _ ((p : R) * (1 + p * w)) T _ ?_
    have hp : IsUnit (p : S) := by simpa using IsLocalization.Away.algebraMap_isUnit (S := S) (p : R)
    have := etale_of_jacobian hx D hD (fun j => algebraMap R S (z j)) (algebraMap R S (1 + p * w)) T (by
      rw [hJ, Matrix.det_smul, ← RingHom.map_det, hw, map_mul]
      exact (((hp.pow _).pow _).map _).mul (IsLocalization.Away.algebraMap_isUnit _))
    convert this using 1
    refine RingHom.ext fun f => ?_
    change algebraMap R T (aeval z f) = algebraMap S T (aeval (algebraMap R S ∘ z) f)
    rw [MvPolynomial.aeval_algebraMap_apply, ← IsScalarTower.algebraMap_apply]

end Achinger

theorem Framed.exists_nearFinite {d : ℕ} {R : Type} [CommRing R] [Algebra ℤ_[p] R] (h : Framed p d R) :
    ∃ (K : Ideal R) (z : Fin d → R ⧸ K), SamePoints p (Ideal.Quotient.mk K) ∧ NearFinite p (aeval (R := ℤ_[p]) z).toRingHom := by
  obtain ⟨ft, x, hx⟩ := h
  let S := Localization.Away (p : R)
  let K := RingHom.ker (algebraMap R S)
  let _ : Algebra (R ⧸ K) S := (RingHom.kerLift (algebraMap R S)).toAlgebra
  have hinj : Function.Injective (algebraMap (R ⧸ K) S) := RingHom.kerLift_injective _
  have hp : IsUnit (p : S) := by simpa using IsLocalization.Away.algebraMap_isUnit (S := S) (p : R)
  have : IsLocalization.Away (p : R ⧸ K) S := by
    refine .mk _ (by simpa using hp) (fun s => ?_) fun a b e => ⟨0, by rw [hinj e]⟩
    obtain ⟨n, a, e⟩ := IsLocalization.Away.surj (p : R) s
    exact ⟨n, Ideal.Quotient.mk K a, e⟩
  have : IsScalarTower ℤ_[p] (R ⧸ K) S := .of_algebraMap_eq fun c => IsScalarTower.algebraMap_apply ℤ_[p] R S c
  let e := (IsLocalization.algEquiv (Submonoid.powers (p : R ⧸ K)) S (Localization.Away (p : R ⧸ K))).restrictScalars ℤ_[p]
  have h' : Framed p d (R ⧸ K) := by
    refine ⟨inferInstance, fun j => e.toAlgHom (x j), ?_⟩
    rw [← comp_aeval]
    exact RingHom.Etale.stableUnderComposition _ _ hx
      (RingHom.Etale.of_bijective (f := e.toAlgHom.toRingHom) e.bijective)
  obtain ⟨z, hz⟩ := Achinger.exists_nearFinite h' fun t ht => hinj (by
    have := congrArg (algebraMap (R ⧸ K) S) ht
    rw [map_mul, map_natCast, map_zero] at this
    rw [map_zero]
    exact hp.mul_right_eq_zero.1 this)
  refine ⟨K, z, fun A _ _ tf => ⟨fun f g e => Ideal.Quotient.ringHom_ext e, fun f => ⟨Ideal.Quotient.lift K f fun a ha => ?_, rfl⟩⟩, hz⟩
  obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq (S := S) (p : R) (ha.trans (map_zero _).symm)
  have hn := congrArg f hn
  rw [mul_zero, map_zero, map_mul, map_pow, map_natCast] at hn
  exact (pow_mem (mem_nonZeroDivisors_iff_left.2 tf) n).1 _ hn

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
