import Mathlib

noncomputable section

open Polynomial

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc.KummerRamification

variable {Ω Γ : Type} [Field Ω] [LinearOrderedCommGroupWithZero Γ] (v : Valuation Ω Γ)

theorem exists_centre {A : Type} [CommRing A] [Algebra A Ω] (inj : Function.Injective (algebraMap A Ω)) (P : Ideal A) [P.IsPrime] :
    ∃ V : ValuationSubring Ω, (∀ a, V.valuation (algebraMap A Ω a) ≤ 1) ∧ ∀ a, V.valuation (algebraMap A Ω a) < 1 ↔ a ∈ P := by
  have unit : ∀ s : P.primeCompl, IsUnit (algebraMap A Ω s) := fun s => by
    refine IsUnit.mk0 _ fun h => s.2 ?_
    rw [(map_eq_zero_iff _ inj).mp h]
    exact P.zero_mem
  obtain ⟨V, h, loc⟩ := IsLocalRing.exists_factor_valuationRing (IsLocalization.lift (S := Localization.AtPrime P) unit)
  have mem : ∀ a, algebraMap A Ω a ∈ V := fun a => by
    have := h (algebraMap A _ a)
    rwa [IsLocalization.lift_eq] at this
  refine ⟨V, fun a => (V.valuation_le_one_iff _).mpr (mem a), fun a => ?_⟩
  have e : ((IsLocalization.lift (S := Localization.AtPrime P) unit).codRestrict V.toSubring h) (algebraMap A _ a) = ⟨_, mem a⟩ :=
    Subtype.ext (IsLocalization.lift_eq unit a)
  rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime P) P, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    ← isUnit_map_iff ((IsLocalization.lift (S := Localization.AtPrime P) unit).codRestrict V.toSubring h), e]
  exact (V.valuation_lt_one_iff ⟨_, mem a⟩).symm

theorem exists_denominator {A : Type} [CommRing A] [Algebra A Ω] (closed : ∀ z : Ω, IsIntegral A z → ∃ a, algebraMap A Ω a = z)
    {z : Ω} (le : v z ≤ 1) (n : ℕ) : ∀ P : A[X], P.natDegree ≤ n → aeval z P = 0 → (∃ i, ¬ v (algebraMap A Ω (P.coeff i)) < 1) →
      ∃ a s : A, ¬ v (algebraMap A Ω s) < 1 ∧ algebraMap A Ω s * z = algebraMap A Ω a := by
  induction n with
  | zero =>
    rintro P deg root ⟨i, hi⟩
    rw [eq_C_of_natDegree_le_zero deg] at root hi
    rw [aeval_C] at root
    rw [coeff_C] at hi
    split_ifs at hi <;> simp [root] at hi
  | succ n ih =>
    rintro P deg root ⟨i, hi⟩
    by_cases hn : P.natDegree ≤ n
    · exact ih P hn root ⟨i, hi⟩
    have hd : P.natDegree = n + 1 := by omega
    obtain ⟨a, ha⟩ := closed _ (isIntegral_leadingCoeff_smul P z root)
    rw [Algebra.smul_def] at ha
    by_cases lead : v (algebraMap A Ω P.leadingCoeff) < 1
    swap
    · exact ⟨a, _, lead, ha.symm⟩
    refine ih (P.eraseLead + monomial n a) ?_ ?_ ⟨i, ?_⟩
    · refine (natDegree_add_le _ _).trans (max_le ?_ (natDegree_monomial_le _))
      have := eraseLead_natDegree_le P
      omega
    · rw [← eraseLead_add_monomial_natDegree_leadingCoeff P, map_add, aeval_monomial, hd] at root
      rw [map_add, aeval_monomial, ← root, ha]
      ring
    · have hne : i ≠ P.natDegree := by
        rintro rfl
        exact hi lead
      have small : v (algebraMap A Ω a) < 1 := by
        rw [ha, map_mul]
        exact (mul_le_of_le_one_right' le).trans_lt lead
      rw [coeff_add, eraseLead_coeff_of_ne _ hne, coeff_monomial]
      intro lt
      apply hi
      split_ifs at lt
      · simpa using v.map_sub_lt lt small
      · simpa using lt

variable {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] [Algebra R Ω] {t : R}

theorem exists_primitive (ne : algebraMap R Ω t ≠ 0) (nonunit : ¬ IsUnit t) {z : Ω} (alg : IsAlgebraic R z) :
    ∃ P : R[X], aeval z P = 0 ∧ ∃ i, ¬ t ∣ P.coeff i := by
  obtain ⟨Q, Q0, root⟩ := alg
  obtain ⟨n, P, ndvd, rfl⟩ := WfDvdMonoid.max_power_factor' (x := C t) Q0 (by rwa [isUnit_C])
  rw [map_mul, map_pow, aeval_C] at root
  exact ⟨P, (mul_eq_zero.mp root).resolve_left (pow_ne_zero _ ne), by rwa [C_dvd_iff_dvd_coeff, not_forall] at ndvd⟩

variable (le : ∀ r, v (algebraMap R Ω r) ≤ 1) (lt : ∀ r, v (algebraMap R Ω r) < 1 ↔ t ∣ r)
include le lt

omit le [IsDomain R] [IsNoetherianRing R] in
theorem not_isUnit : ¬ IsUnit t := fun h => by simpa using (lt 1).mpr h.dvd

theorem exists_eq_pow {r : R} (ne : r ≠ 0) : ∃ n : ℕ, v (algebraMap R Ω r) = v (algebraMap R Ω t) ^ n := by
  obtain ⟨n, s, ndvd, rfl⟩ := WfDvdMonoid.max_power_factor' ne (not_isUnit v lt)
  have : v (algebraMap R Ω s) = 1 := (le s).antisymm (not_lt.mp fun h => ndvd ((lt s).mp h))
  exact ⟨n, by simp [this]⟩

theorem exists_pow_le (ne : algebraMap R Ω t ≠ 0) {z : Ω} (alg : IsAlgebraic R z) (small : v z < 1) :
    ∃ n : ℕ, v z ^ n ≤ v (algebraMap R Ω t) := by
  classical
  obtain ⟨P, root, ex⟩ := exists_primitive ne (not_isUnit v lt) alg
  refine ⟨Nat.find ex, not_lt.mp fun big => ?_⟩
  have one : v (algebraMap R Ω (P.coeff (Nat.find ex))) = 1 :=
    (le _).antisymm (not_lt.mp fun h => Nat.find_spec ex ((lt _).mp h))
  have pos : 0 < v z ^ Nat.find ex := zero_le.trans_lt big
  have mem : Nat.find ex ∈ P.support := mem_support_iff.mpr fun h => Nat.find_spec ex (h ▸ dvd_zero t)
  have := v.map_sum_eq_of_lt (f := fun i => algebraMap R Ω (P.coeff i) * z ^ i) mem fun i hi => by
    have hne : i ≠ Nat.find ex := by simpa using (Finset.mem_sdiff.mp hi).2
    simp only [map_mul, map_pow, one, one_mul]
    rcases hne.lt_or_gt with h | h
    · obtain ⟨s, hs⟩ := not_not.mp (Nat.find_min ex h)
      refine lt_of_le_of_lt ?_ big
      rw [hs, map_mul, map_mul, mul_assoc]
      exact mul_le_of_le_one_right' (mul_le_one' (le s) (pow_le_one' small.le _))
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
      refine (mul_le_of_le_one_left' (le _)).trans_lt ?_
      rw [add_assoc, pow_add]
      exact mul_lt_of_lt_one_right pos (pow_lt_one₀ zero_le small (Nat.succ_ne_zero k))
  rw [aeval_def, eval₂_eq_sum, sum_def] at root
  rw [root] at this
  simp only [map_mul, map_pow, one, one_mul, map_zero] at this
  exact pos.ne this

variable {K : Type} [Field K] [Algebra R K] [IsFractionRing R K] [Algebra K Ω] [IsScalarTower R K Ω]

theorem val_ne_one (ne : algebraMap R Ω t ≠ 0) {p e : ℕ} (prime : p.Prime) (order : ¬ p ∣ e) {w : Ω}
    (root : v w ^ p = v (algebraMap R Ω t) ^ e) (a : K) {i : ℕ} (pos : 0 < i) (hi : i < p) : v (algebraMap K Ω a * w ^ i) ≠ 1 := by
  intro h
  obtain ⟨r, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := R) a
  have r0 : r ≠ 0 := by
    rintro rfl
    simp at h
  obtain ⟨m, hm⟩ := exists_eq_pow v le lt r0
  obtain ⟨n, hn⟩ := exists_eq_pow v le lt (nonZeroDivisors.ne_zero hs)
  have t0 : 0 < v (algebraMap R Ω t) := zero_lt_iff.mpr (by simpa using ne)
  rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, map_mul, map_div₀, hm, hn, map_pow,
    div_mul_eq_mul_div, div_eq_one_iff_eq (pow_pos t0 n).ne'] at h
  have h' := congrArg (· ^ p) h
  simp only [mul_pow] at h'
  rw [pow_right_comm (v w), root, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add] at h'
  have := pow_right_injective₀ t0 ((lt t).mpr dvd_rfl).ne h'
  have dvd : p ∣ e * i := (Nat.dvd_add_right (dvd_mul_left p m)).mp (this ▸ dvd_mul_left p n)
  exact ((Nat.Prime.dvd_mul prime).mp dvd).elim order (Nat.not_dvd_of_pos_of_lt pos hi)

omit le lt in
theorem val_sub_lt {p : ℕ} {w w' : Ω} (same : v w' = v w)
    (ne : ∀ (a : K) (i : ℕ), 0 < i → i < p → v (algebraMap K Ω a * w ^ i) ≠ 1) {P : K[X]} (deg : P.natDegree < p)
    (int : v (aeval w P) ≤ 1) : v (aeval w' P - aeval w P) < 1 := by
  classical
  have distinct : ∀ i j, i < j → j < p → v (algebraMap K Ω (P.coeff i) * w ^ i) = v (algebraMap K Ω (P.coeff j) * w ^ j) →
      v (algebraMap K Ω (P.coeff i) * w ^ i) = 0 := fun i j h hj eq => by
    by_contra nz
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
    refine ne (P.coeff (i + k + 1) / P.coeff i) (k + 1) k.succ_pos (by omega) ?_
    have nz' : algebraMap K Ω (P.coeff i) * w ^ i ≠ 0 := fun h => nz (by rw [h, map_zero])
    have h1 := left_ne_zero_of_mul nz'
    have h2 := right_ne_zero_of_mul nz'
    rw [← div_self nz]
    nth_rw 1 [eq]
    rw [← map_div₀ v, map_div₀ (algebraMap K Ω), add_assoc i, pow_add]
    congr 1
    field_simp
    ring
  rw [aeval_eq_sum_range' deg] at int
  simp only [Algebra.smul_def] at int
  obtain ⟨j, hj, max⟩ := (Finset.range p).exists_max_image (fun i => v (algebraMap K Ω (P.coeff i) * w ^ i))
    ⟨0, Finset.mem_range.mpr (by omega)⟩
  have top : v (algebraMap K Ω (P.coeff j) * w ^ j) ≤ 1 := by
    by_contra big
    have nz : v (algebraMap K Ω (P.coeff j) * w ^ j) ≠ 0 := fun h => big (h ▸ zero_le)
    rw [v.map_sum_eq_of_lt (f := fun i => algebraMap K Ω (P.coeff i) * w ^ i) hj fun i hi => ?_] at int
    · exact big int
    have hi' := (Finset.mem_sdiff.mp hi).1
    have hne : i ≠ j := by simpa using (Finset.mem_sdiff.mp hi).2
    refine (max i hi').lt_of_ne fun eq => nz ?_
    rcases hne.lt_or_gt with h | h
    · exact eq ▸ distinct i j h (Finset.mem_range.mp hj) eq
    · exact distinct j i h (Finset.mem_range.mp hi') eq.symm
  rw [aeval_eq_sum_range' deg, aeval_eq_sum_range' deg, ← Finset.sum_sub_distrib]
  refine v.map_sum_lt one_ne_zero fun i hi => ?_
  rcases i.eq_zero_or_pos with rfl | pos
  · simp
  have small := ((max i hi).trans top).lt_of_ne (ne _ i pos (Finset.mem_range.mp hi))
  simp only [Algebra.smul_def]
  refine v.map_sub_lt ?_ small
  simpa only [map_mul, map_pow, same] using small

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc.KummerRamification
