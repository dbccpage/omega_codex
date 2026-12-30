import Gln.PCurvature.GrothendieckKatz.Line.Laurent
import Gln.PCurvature.GrothendieckKatz.StatementLine

noncomputable section

open Polynomial
open scoped PowerSeries RatFunc Matrix

namespace GrothendieckKatz

namespace AnyPoint

variable {k K L M Ω ι : Type} [Field k] [Field K] [Field L] [Field M] [Field Ω] [Algebra K L]
  [Algebra K M] [Algebra K Ω] [Fintype ι] [DecidableEq ι] {D : Derivation K L L}

theorem derivation_coeff_minpoly [Algebra L M] {D' : Derivation K M M} (hD' : Extends D D') {c : M}
    (hc : IsIntegral L c) (h : D' c = 0) (i : ℕ) : D ((minpoly L c).coeff i) = 0 := by
  have hlead : D ((minpoly L c).coeff (minpoly L c).natDegree) = 0 := by
    rw [(minpoly.monic hc).coeff_natDegree, D.map_one_eq_zero]
  have hterm (a : L) (j : ℕ) : D' (a • c ^ j) = D a • c ^ j := by
    rw [Algebra.smul_def, Algebra.smul_def, D'.leibniz, hD' a, D'.leibniz_pow, h]
    simp [mul_comm]
  have hsum := congrArg D' (minpoly.aeval L c)
  simp only [aeval_eq_sum_range, map_sum, hterm, map_zero] at hsum
  rw [Finset.sum_range_succ, hlead, zero_smul, add_zero, Finset.sum_range] at hsum
  rcases lt_trichotomy i (minpoly L c).natDegree with hi | rfl | hi
  · exact Fintype.linearIndependent_iff.1 (linearIndependent_pow (K := L) c) _ hsum ⟨i, hi⟩
  · exact hlead
  · rw [coeff_eq_zero_of_natDegree_lt hi, map_zero]

theorem isAlgebraic_of_derivation_eq_zero [Algebra k L] [Algebra k M] [Algebra L M]
    [IsScalarTower k L M] [Algebra.IsAlgebraic L M] {D' : Derivation K M M} (hD' : Extends D D')
    (hconst : ∀ f, D f = 0 → f ∈ Set.range (algebraMap k L)) {c : M} (h : D' c = 0) :
    IsAlgebraic k c := by
  have hc : IsIntegral L c := Algebra.IsIntegral.isIntegral c
  obtain ⟨P, hP⟩ := (mem_lifts _).1 ((lifts_iff_coeff_lifts (minpoly L c)).2 fun i =>
    hconst _ (derivation_coeff_minpoly hD' hc h i))
  refine ⟨P, fun h0 => minpoly.ne_zero hc ?_, ?_⟩
  · rw [← hP, h0, Polynomial.map_zero]
  · rw [← aeval_map_algebraMap L, hP, minpoly.aeval]

theorem derivation_algHom [CharZero L] [Algebra L M] [Algebra L Ω] [Algebra.IsAlgebraic L M]
    {D' : Derivation K M M} {δ : Derivation K Ω Ω} (hD' : Extends D D') (hδ : Extends D δ)
    (σ : M →ₐ[L] Ω) (z : M) : δ (σ z) = σ (D' z) := by
  obtain ⟨Q, hQ, hQ'⟩ :=
    exists_simple_root (algebraMap L M).injective (Algebra.IsAlgebraic.isAlgebraic (R := L) z)
  have h := derivation_aeval δ (z := σ z) (Q := Q) (by rw [aeval_algHom_apply, hQ, map_zero])
  have h' := congrArg σ (derivation_aeval D' hQ)
  simp only [hδ _, aeval_algHom_apply, smul_eq_mul] at h
  simp only [hD' _, smul_eq_mul, map_add, map_sum, map_mul, map_pow, σ.commutes, map_zero] at h'
  exact mul_left_cancel₀ ((_root_.map_ne_zero σ).2 hQ') (add_left_cancel (h.trans h'.symm))

theorem exists_eq_constant_vecMul {B Z : Matrix ι ι L} (hdet : IsUnit Z.det) (hZ : Z.map D = Z * B)
    {y : ι → L} (hy : D ∘ y = y ᵥ* B) : ∃ c : ι → L, D ∘ c = 0 ∧ y = c ᵥ* Z := by
  obtain ⟨c, rfl⟩ : ∃ c, y = c ᵥ* Z :=
    ⟨y ᵥ* Z⁻¹, by rw [Matrix.vecMul_vecMul, Z.nonsing_inv_mul hdet, Matrix.vecMul_one]⟩
  have hleibniz : D ∘ (c ᵥ* Z) = c ᵥ* Z.map D + (D ∘ c) ᵥ* Z := by
    ext j
    simp [Matrix.vecMul, dotProduct, Finset.sum_add_distrib, mul_comm (Z _ _)]
  rw [hleibniz, hZ, Matrix.vecMul_vecMul, add_eq_left] at hy
  exact ⟨c, Matrix.eq_zero_of_vecMul_eq_zero hdet.ne_zero hy, rfl⟩

theorem isAlgebraic_of_isAlgClosed [CharZero K] [Algebra L Ω] [IsAlgClosed Ω]
    {A : Derivation K L L → Matrix ι ι L} {Z : Matrix ι ι (AlgebraicClosure L)}
    (hZ : IsFundamental A Z) {δ : Derivation K Ω Ω} (hδ : Extends D δ)
    (hconst : ∀ c, δ c = 0 → IsAlgebraic L c) {y : ι → Ω}
    (hy : δ ∘ y = y ᵥ* (A D).map (algebraMap L Ω)) (i : ι) : IsAlgebraic L (y i) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  obtain ⟨D', hD'⟩ := exists_extension_field (AlgebraicClosure L) D
  have σ : AlgebraicClosure L →ₐ[L] Ω := IsAlgClosed.lift
  have hdet : IsUnit (σ.mapMatrix Z).det := σ.map_det Z ▸ hZ.1.map σ
  have hσZ : (σ.mapMatrix Z).map δ = σ.mapMatrix Z * (A D).map (algebraMap L Ω) := by
    ext a b
    simpa [Matrix.mul_apply, derivation_algHom hD' hδ σ] using
      congrArg σ (Matrix.ext_iff.2 (hZ.2 D D' hD') a b)
  obtain ⟨c, hc, rfl⟩ := exists_eq_constant_vecMul hdet hσZ hy
  have hterm (j : ι) : IsIntegral L (c j * σ (Z j i)) :=
    (hconst (c j) (congrFun hc j)).isIntegral.mul ((Algebra.IsIntegral.isIntegral (Z j i)).map σ)
  exact (IsIntegral.sum (s := Finset.univ) _ fun j _ => hterm j).isAlgebraic

theorem isAlgebraic_of_isFundamental {F : Type} [CharZero K] [Field F] [Algebra L F]
    {A : Derivation K L L → Matrix ι ι L} {Z : Matrix ι ι (AlgebraicClosure L)}
    (hZ : IsFundamental A Z) {d : F → F} (hadd : ∀ f g, d (f + g) = d f + d g)
    (hmul : ∀ f g, d (f * g) = f * d g + g * d f)
    (hd : ∀ z, d (algebraMap L F z) = algebraMap L F (D z))
    (hconst : ∀ f, d f = 0 → f ∈ Set.range (algebraMap L F)) {y : ι → F}
    (hy : ∀ i, d (y i) = ∑ j, y j * algebraMap L F (A D j i)) (i : ι) : IsAlgebraic L (y i) := by
  let _ : Algebra K F := ((algebraMap L F).comp (algebraMap K L)).toAlgebra
  have hK (c : K) : d (algebraMap K F c) = 0 := (hd (algebraMap K L c)).trans (by simp)
  obtain ⟨δ, rfl⟩ : ∃ δ : Derivation K F F, ⇑δ = d :=
    ⟨.mk' ⟨⟨d, hadd⟩, fun c f => by simp [Algebra.smul_def, hmul, hK]⟩ hmul, rfl⟩
  obtain ⟨δ', hδ'⟩ := exists_extension_field (AlgebraicClosure F) δ
  have htower := IsScalarTower.algebraMap_apply L F (AlgebraicClosure F)
  have hext : Extends D δ' := fun z => by rw [htower, htower, hδ', hd]
  rw [← isAlgebraic_algebraMap_iff (algebraMap F (AlgebraicClosure F)).injective]
  refine isAlgebraic_of_isAlgClosed hZ hext
    (fun _ hc => isAlgebraic_of_derivation_eq_zero hδ' hconst hc)
    (y := algebraMap F (AlgebraicClosure F) ∘ y) (funext fun j => ?_) i
  simp only [Function.comp_apply, hδ', hy]
  simp only [Matrix.vecMul, dotProduct, Function.comp_apply, Matrix.map_apply, htower, map_sum,
    map_mul]

theorem map_higherMatrix {φ : k[X] →+* L} (hφ : ∀ f, φ (derivative f) = D (φ f)) {n : ℕ} {q : k[X]}
    {A : Matrix (Fin n) (Fin n) k[X]} {B : Matrix (Fin n) (Fin n) L}
    (hB : ∀ i j, φ (A i j) = φ q * B j i) (m : ℕ) (i j : Fin n) :
    φ (higherMatrix q A m i j) = φ q ^ m * iterMatrix D B m j i := by
  induction m generalizing i j with
  | zero => simp [higherMatrix, iterMatrix, Matrix.one_apply, apply_ite φ, eq_comm]
  | succ m ih =>
    have hpow : φ q * D (φ q ^ m) = m * D (φ q) * φ q ^ m := by
      rcases m with _ | m
      · simp
      · rw [D.leibniz_pow, Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul]
        ring
    have hmul : φ ((higherMatrix q A m * A) i j) = φ q ^ (m + 1) * (B * iterMatrix D B m) j i := by
      simp only [Matrix.mul_apply, map_sum, map_mul, ih, hB, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    simp only [higherMatrix, iterMatrix, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.map_apply, smul_eq_mul, map_add, map_sub, map_mul, map_natCast, hmul, hφ, ih,
      D.leibniz]
    linear_combination iterMatrix D B m j i * hpow

theorem zeroModP_of_coeff (φ : k[X] →+* L) {R : Subalgebra ℤ k} (hR : R.FG) {p₀ : ℕ} {f : ℕ → k[X]}
    (h : ∀ p ≥ p₀, p.Prime → ∀ m, ∃ r ∈ R, (f p).coeff m = p * r) : ZeroModP fun p => φ (f p) := by
  refine ⟨R.map (φ.comp C).toIntAlgHom ⊔ Algebra.adjoin ℤ {φ X}, p₀,
    (hR.map _).sup (Subalgebra.fg_def.2 ⟨_, Set.finite_singleton _, rfl⟩), fun p hle hp => ?_⟩
  choose r hr hcoeff using h p hle hp
  refine ⟨∑ m ∈ (f p).support, φ (C (r m)) * φ X ^ m, sum_mem fun m _ => mul_mem ?_ ?_, ?_⟩
  · exact Algebra.mem_sup_left (Subalgebra.mem_map.2 ⟨r m, hr m, rfl⟩)
  · exact pow_mem (Algebra.mem_sup_right (Algebra.self_mem_adjoin_singleton ℤ _)) m
  · refine (congrArg φ (f p).as_sum_support_C_mul_X_pow).trans ?_
    simp only [map_sum, map_mul, map_pow, map_natCast, hcoeff, Finset.mul_sum, mul_assoc]

variable [CharZero K]

omit [DecidableEq ι] in
theorem isConnection_smul {x : L} (hx : IsTranscendenceBasis K fun _ : Fin 1 => x)
    (B : Matrix ι ι L) : IsConnection fun E : Derivation K L L => E x • B where
  add E E' := add_smul (E x) (E' x) B
  smul a E := mul_smul a (E x) B
  lie E E' := by
    obtain ⟨δ, hδ⟩ := exists_dual hx
    ext i j
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_apply, Matrix.sub_apply,
      Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Derivation.commutator_apply,
      Derivation.leibniz, chain_rule hx hδ E (B i j), chain_rule hx hδ E' (B i j), Fin.sum_univ_one]
    ring

theorem mem_range_of_derivative_eq_zero (f : LaurentSeries K)
    (h : LaurentSeries.derivative K f = 0) :
    f ∈ Set.range (algebraMap (RatFunc K) (LaurentSeries K)) := by
  refine ⟨_, (RatFunc.coe_coe (C (f.coeff 0))).symm.trans ?_⟩
  rw [Polynomial.coe_C, HahnSeries.ofPowerSeries_C]
  ext m
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · have hf : f.coeff m = 0 := by simpa [hm] using congrArg (HahnSeries.coeff · (m - 1)) h
    simp [hm, hf]

theorem isAlgebraic_laurentSeries (hG : CoordinateForm) {D : Derivation K (RatFunc K) (RatFunc K)}
    (hD : ∀ f : K[X], D (algebraMap _ _ f) = algebraMap _ _ (derivative f))
    {B : Matrix ι ι (RatFunc K)} (hB : ∀ i j, ZeroModP fun p => iterMatrix D B p i j)
    {y : ι → LaurentSeries K}
    (hy : ∀ i, LaurentSeries.derivative K (y i) = ∑ j, y j * algebraMap _ (LaurentSeries K) (B j i))
    (i : ι) : IsAlgebraic (RatFunc K) (y i) := by
  have := IsLocalization.isAlgebraic (RatFunc K) (nonZeroDivisors K[X])
  have := Algebra.EssFiniteType.of_isLocalization (RatFunc K) (nonZeroDivisors K[X])
  have := Algebra.EssFiniteType.comp K K[X] (RatFunc K)
  have hx : IsTranscendenceBasis K fun _ : Fin 1 => (RatFunc.X : RatFunc K) :=
    (IsTranscendenceBasis.polynomial (Fin 1) K).algebraMap_comp (A := RatFunc K)
  have hDx : D RatFunc.X = 1 := by simpa using hD X
  obtain ⟨Z, hZ⟩ := hG K (RatFunc K) ι 1 _ (fun _ => D) _ hx
    (fun a b => hDx.trans (if_pos (Subsingleton.elim a b)).symm) (isConnection_smul hx B)
    fun _ => by simpa only [hDx, one_smul] using hB
  exact isAlgebraic_of_isFundamental hZ (D := D) (d := LaurentSeries.derivative K) (map_add _)
    laurent_derivative_mul (laurent_derivative_ratFunc hD) mem_range_of_derivative_eq_zero
    (by simpa only [hDx, one_smul] using hy) i

omit [CharZero K] in
theorem isAlgebraic_of_coe {f : K⟦X⟧} (h : IsAlgebraic (RatFunc K) (f : LaurentSeries K)) :
    IsAlgebraic K[X] f :=
  (isAlgebraic_algHom_iff (⟨HahnSeries.ofPowerSeries ℤ K, fun _ => rfl⟩ :
    K⟦X⟧ →ₐ[K[X]] LaurentSeries K) HahnSeries.ofPowerSeries_injective).1
    ((IsFractionRing.isAlgebraic_iff K[X] (RatFunc K) (LaurentSeries K)).2 h)

end AnyPoint

open AnyPoint in
theorem CoordinateForm.onLine (hG : CoordinateForm) : GrothendieckOnLine := by
  rintro k _ _ n q A hq ⟨R, p₀, hR, hzero⟩ K _ _ a y expand hy l
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨D, hD⟩ := exists_ratFunc_derivation K
  obtain ⟨φ, hφ⟩ : ∃ φ : k[X] →+* RatFunc K,
      ∀ f, φ f = algebraMap K[X] _ (taylor a (f.map (algebraMap k K))) :=
    ⟨(algebraMap K[X] _).comp ((taylorAlgHom a).toRingHom.comp (mapRingHom (algebraMap k K))),
      fun _ => rfl⟩
  have hφD (f : k[X]) : φ (derivative f) = D (φ f) := by
    rw [hφ, hφ, hD, taylor_apply, taylor_apply, derivative_comp, derivative_X_add_C, one_mul,
      derivative_map]
  have hφq : φ q ≠ 0 := hφ q ▸ RatFunc.algebraMap_ne_zero (by simpa using hq)
  have hexpand (f : k[X]) : (expand f : LaurentSeries K) = algebraMap _ (LaurentSeries K) (φ f) :=
    hφ f ▸ RatFunc.coe_coe _
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin n) (Fin n) (RatFunc K), ∀ i j, φ (A i j) = φ q * B j i :=
    ⟨.of fun j i => (φ q)⁻¹ * φ (A i j), fun i j => (mul_inv_cancel_left₀ hφq _).symm⟩
  refine isAlgebraic_of_coe (isAlgebraic_laurentSeries hG hD (B := B) (fun i j => ?_)
    (y := fun i => (y i : LaurentSeries K)) (fun i => ?_) l)
  · have h := zeroModP_of_coeff φ hR fun p hle hp => hzero p hle hp j i
    refine zeroModP_congr (zeroModP_pow_mul h (φ q)⁻¹ fun p => p) fun p => ?_
    rw [map_higherMatrix hφD hB, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero p hφq)]
  · have h := congrArg (HahnSeries.ofPowerSeries ℤ K) (hy i)
    simp only [map_sum, map_mul, hexpand, hB] at h
    apply mul_left_cancel₀ ((_root_.map_ne_zero (algebraMap _ (LaurentSeries K))).2 hφq)
    rw [laurent_derivative_coe, h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

end GrothendieckKatz
