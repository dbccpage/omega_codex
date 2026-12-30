import Gln.Results.Clauses.Motives.Projectors.WeightSeparation

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain AlgebraicGeometry CategoryTheory Filter Polynomial UnitarySimilitudeShimura ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace MainClauses.ArithmeticGeometry.Chow

open Projector

theorem exists_value (P : ℕ → ℚ[X]) {n i : ℕ} (lt : i < n) (unit : IsCoprime (P i) X) (coprime : ∀ j, j ≠ i → IsCoprime (P i) (P j))
    (N : ℕ → ℚ) (r M : ℕ) : ∃ t : ℚ, ∀ (K : Type) [Field K] [CharZero K] (V : ℕ → Type) [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
      (u F : ∀ j, Module.End K (V j)), (∀ j, aeval (F j) ((P j).map (Rat.castHom K)) = 0) →
      (∀ s, M ≤ s → ∑ j ∈ Finset.range n, (-1) ^ j * LinearMap.trace K _ (u j * F j ^ s) = N s) → LinearMap.trace K _ (u i * F i ^ r) = t := by
  classical
  obtain ⟨a, b, bezout⟩ : IsCoprime (P i) (X ^ M * ∏ j ∈ (Finset.range n).erase i, P j) :=
    unit.pow_right.mul_right (IsCoprime.prod_right fun j hj => coprime j (Finset.ne_of_mem_erase hj))
  obtain ⟨H, hH⟩ : ∃ H, H = b * ∏ j ∈ (Finset.range n).erase i, P j := ⟨_, rfl⟩
  refine ⟨(-1) ^ i * ∑ m ∈ Finset.range (H.natDegree + 1), H.coeff m * N (r + M + m), fun K _ _ V _ _ u F kill sums => ?_⟩
  have one : F i ^ M * aeval (F i) (H.map (Rat.castHom K)) = 1 := by
    have := congrArg (fun Q => aeval (F i) (Q.map (Rat.castHom K))) (show a * P i + X ^ M * H = 1 by rw [← bezout, hH]; ring)
    simpa [kill i] using this
  have zero (j) (hj : j ∈ Finset.range n) (ne : j ≠ i) : aeval (F j) (H.map (Rat.castHom K)) = 0 := by
    rw [hH, ← Finset.prod_erase_mul _ _ (Finset.mem_erase.2 ⟨ne, hj⟩), ← mul_assoc, Polynomial.map_mul, map_mul, kill j, mul_zero]
  have single : ∑ j ∈ Finset.range n, (-1) ^ j * LinearMap.trace K _ (u j * (F j ^ (r + M) * aeval (F j) (H.map (Rat.castHom K)))) =
      (-1) ^ i * LinearMap.trace K _ (u i * F i ^ r) := by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.2 lt) fun j hj ne => by rw [zero j hj ne, mul_zero, mul_zero, map_zero, mul_zero],
      pow_add, mul_assoc, one, mul_one]
  have expand (j) : (-1) ^ j * LinearMap.trace K _ (u j * (F j ^ (r + M) * aeval (F j) (H.map (Rat.castHom K)))) =
      ∑ m ∈ Finset.range (H.natDegree + 1), (H.coeff m : K) * ((-1) ^ j * LinearMap.trace K _ (u j * F j ^ (r + M + m))) := by
    rw [aeval_eq_sum_range' (Nat.lt_succ_of_le natDegree_map_le), Finset.mul_sum, Finset.mul_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_smul_comm, mul_smul_comm, map_smul, ← pow_add, coeff_map, smul_eq_mul, mul_left_comm]
    rfl
  rw [Finset.sum_congr rfl fun j _ => expand j, Finset.sum_comm,
    Finset.sum_congr rfl fun m _ => by rw [← Finset.mul_sum, sums (r + M + m) (by omega)]] at single
  push_cast
  rw [single, ← mul_assoc, ← mul_pow, neg_mul_neg, mul_one, one_pow, one_mul]

theorem separate : ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) (d : ℕ) b P, Etale.IsWeilSystem d f b P →
  ∀ (u : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ), Module.End ℚ_[ℓ] (Cohomology f ℓ i)) v g (N : ℕ → ℚ), Etale.HasGoodReduction d f v → IsFrobenius v g →
    (∀ (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : 𝓞 k) ∉ v.asIdeal → ∀ᶠ r in atTop,
      ∑ i ∈ Finset.range (2 * d + 1), (-1) ^ i * LinearMap.trace ℚ_[ℓ] _ (u ℓ i * galois f ℓ i g⁻¹ ^ r) = N r) →
    ∀ i r : ℕ, ∃ t : ℚ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : 𝓞 k) ∉ v.asIdeal → LinearMap.trace ℚ_[ℓ] _ (u ℓ i * galois f ℓ i g⁻¹ ^ r) = t := by
  intro k _ Y f d b P weil u v g N good ⟨𝔓, max, lies, frob⟩ formula i r
  have kill (ℓ : ℕ) [Fact ℓ.Prime] (away : (ℓ : 𝓞 k) ∉ v.asIdeal) (j : ℕ) :
      aeval (galois f ℓ j g⁻¹) (((P j v).map (Int.castRingHom ℚ)).map (Rat.castHom ℚ_[ℓ])) = 0 := by
    obtain ⟨ρ, coh⟩ := weil.cohomology ℓ j
    exact Separate.aeval_galois coh g⁻¹ (((weil.independent ℓ j _ ρ coh).2.2 v good away 𝔓 max lies).2 g frob)
  by_cases lt : i < 2 * d + 1
  · have big : (1 : ℝ) < Ideal.absNorm v.asIdeal := by
      have zero : Ideal.absNorm v.asIdeal ≠ 0 := mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot
      have one : Ideal.absNorm v.asIdeal ≠ 1 := mt Ideal.absNorm_eq_one_iff.1 v.isPrime.ne_top
      exact_mod_cast (by omega : 1 < Ideal.absNorm v.asIdeal)
    have norm (j) (α : ℂ) (h : aeval α ((P j v).map (Int.castRingHom ℚ)) = 0) := weil.pure j v good α (Separate.mem_aroots (weil.monic j v good).1 h)
    have unit : IsCoprime ((P i v).map (Int.castRingHom ℚ)) X := by
      refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ ℂ _ _).2 fun α => or_iff_not_imp_left.2 fun h => ?_
      rw [aeval_X, ← norm_ne_zero_iff, norm i α (not_not.1 h)]
      exact (Real.rpow_pos_of_pos (one_pos.trans big) _).ne'
    have coprime (j) (ne : j ≠ i) : IsCoprime ((P i v).map (Int.castRingHom ℚ)) ((P j v).map (Int.castRingHom ℚ)) := by
      refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ ℂ _ _).2 fun α => or_iff_not_imp_left.2 fun h h' => ne ?_
      have := (Real.rpow_right_inj (one_pos.trans big) big.ne').1 ((norm j α h').symm.trans (norm i α (not_not.1 h)))
      exact_mod_cast (div_left_inj' two_ne_zero).1 this
    choose t ht using exists_value (fun j => (P j v).map (Int.castRingHom ℚ)) lt unit coprime N r
    have late (ℓ : ℕ) [Fact ℓ.Prime] (away : (ℓ : 𝓞 k) ∉ v.asIdeal) :
        ∀ᶠ M in atTop, LinearMap.trace ℚ_[ℓ] _ (u ℓ i * galois f ℓ i g⁻¹ ^ r) = t M :=
      (eventually_forall_ge_atTop.2 (formula ℓ away)).mono fun M hM => ht M ℚ_[ℓ] (Cohomology f ℓ) (u ℓ) (fun j => galois f ℓ j g⁻¹) (kill ℓ away) hM
    obtain ⟨p, prime, away₀⟩ := Etale.exists_away v
    have : Fact p.Prime := ⟨prime⟩
    obtain ⟨M₀, h₀⟩ := (late p away₀).exists
    refine ⟨t M₀, fun ℓ _ away => ?_⟩
    obtain ⟨M, h, h'⟩ := ((late p away₀).and (late ℓ away)).exists
    rw [h', Rat.cast_injective (h₀.symm.trans h)]
  · refine ⟨0, fun ℓ _ away => ?_⟩
    obtain ⟨monic, degree⟩ := weil.monic i v good
    have one := kill ℓ away i
    rw [monic.natDegree_eq_zero.1 (degree.trans (weil.above i (by omega))), Polynomial.map_one, Polynomial.map_one, map_one] at one
    rw [← mul_one (u ℓ i * _), one, mul_zero, map_zero, Rat.cast_zero]

end MainClauses.ArithmeticGeometry.Chow
