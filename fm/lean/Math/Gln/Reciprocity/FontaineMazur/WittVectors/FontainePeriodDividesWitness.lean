import Gln.Reciprocity.FontaineMazur.WittVectors.RepresentingPeriods

noncomputable section

open NumberField IsDedekindDomain FontaineMazurTheory.Local FontaineMazurTheory.Local.Periods

namespace FontaineMazurTheory.Witt

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] (e : Ω →+* PadicAlgCl ℓ) {k : ℕ}

local notation "ι" => PeriodRingTheory.ιb ℓ (PadicAlgClosureIntegers₄ ℓ) (PadicComplexCompletion ℓ)
local notation "♯" => PeriodRingTheory.sharp ℓ (PadicAlgClosureIntegers₄ ℓ) (PadicComplexCompletion ℓ)
local notation "⟦" s "⟧ₜ" => WittVector.teichmuller ℓ s

theorem teichmuller_mem_inside {R : Type} [CommRing R] {J : Ideal R} {a : R} (h : a ∈ J) : ⟦a⟧ₜ ∈ inside ℓ k J :=
  mem_inside.2 fun i _ => by cases i <;> simp [h]

theorem exists_teichmuller_pow_eq {R : Type} [CommRing R] (x : WittVector ℓ R) (k : ℕ) : ∃ q z, ⟦x.coeff 0⟧ₜ ^ (2 * k) = x * q + ℓ ^ k * z := by
  obtain ⟨y, hy⟩ : ∃ y, ⟦x.coeff 0⟧ₜ - x = WittVector.verschiebung y := ⟨_, WittVector.eq_iterate_verschiebung (n := 1) fun j hj => by
    rw [Nat.lt_one_iff.1 hj, ← WittVector.constantCoeff_apply, map_sub]; simp⟩
  have square : (⟦x.coeff 0⟧ₜ - x) ^ 2 = ℓ * WittVector.verschiebung (y * y) := by
    rw [hy, sq, ← WittVector.verschiebung_mul_frobenius, WittVector.frobenius_verschiebung, ← mul_assoc, ← nsmul_eq_mul', map_nsmul, nsmul_eq_mul]
  obtain ⟨q, hq⟩ := sub_dvd_pow_sub_pow ⟦x.coeff 0⟧ₜ (⟦x.coeff 0⟧ₜ - x) (2 * k)
  rw [sub_sub_cancel, pow_mul (_ - x), square, mul_pow] at hq
  exact ⟨q, _, eq_add_of_sub_eq hq⟩

theorem sub_one_pow_dvd {R : Type} [CommRing R] [IsDomain R] {ζ : R} {m : ℕ} (h : IsPrimitiveRoot ζ (ℓ ^ (m + 1))) : (ζ - 1) ^ ℓ ^ m ∣ ℓ := by
  rw [← Polynomial.eval_one_cyclotomic_prime_pow (R := R) (p := ℓ) m, Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots h, Polynomial.eval_prod]
  refine dvd_trans ?_ (Finset.prod_dvd_prod_of_dvd (fun _ => ζ - 1) _ fun μ mem => ?_)
  · rw [Finset.prod_const, h.card_primitiveRoots, Nat.totient_prime_pow_succ hℓ.out]
    exact pow_dvd_pow _ (Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt hℓ.out.one_lt))
  obtain ⟨i, -, rfl⟩ := h.eq_pow_of_pow_eq_one (isPrimitiveRoot_of_mem_primitiveRoots mem).pow_eq_one
  simpa using dvd_sub_comm.1 (sub_one_dvd_pow_sub_one ζ i)

omit [IsGalois ℚ Ω] in
theorem exists_lifts_root {ε : PreTilt (PadicAlgClosureIntegers₄ ℓ) ℓ} (h : IsPrimitiveRoot (♯ ε) ℓ) (k j : ℕ) :
    ∃ ζ : 𝓞 Ω, IsPrimitiveRoot ζ (ℓ ^ (k - 1 + j + 1)) ∧ Lifts k (⟦ringOfIntegersToZbar e ζ⟧ₜ ^ ℓ ^ (j + 1) - 1) (ι (⟦ε⟧ₜ ^ ℓ - 1)) := by
  have prim : IsPrimitiveRoot (♯ (PeriodRingTheory.rt (k - 1 + j) ε)) (ℓ ^ (k - 1 + j + 1)) := IsPrimitiveRoot.iff_orderOf.2 <| orderOf_eq_prime_pow
    (by rw [PeriodRingTheory.sharp_tiltRoot_pow]; exact h.ne_one hℓ.out.one_lt) (by rw [pow_succ, pow_mul, PeriodRingTheory.sharp_tiltRoot_pow, h.pow_eq_one])
  let f : 𝓞 Ω →+* PadicComplexCompletion ℓ := (algebraMap (PadicAlgClosureIntegers₄ ℓ) _).comp (ringOfIntegersToZbar e)
  have inj : Function.Injective f := (PeriodRingTheory.toC ℤ_[ℓ] ℚ_[ℓ]).injective.comp (e.injective.comp RingOfIntegers.coe_injective)
  obtain ⟨ζ, eq⟩ : ∃ ζ, f ζ = ♯ (PeriodRingTheory.rt (k - 1 + j) ε) := by
    obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω (ℓ ^ (k - 1 + j + 1))
    obtain ⟨i, -, eq⟩ := (hω.toInteger_isPrimitiveRoot.map_of_injective inj).eq_pow_of_pow_eq_one prim.pow_eq_one
    exact ⟨_, (map_pow ..).trans eq⟩
  refine ⟨ζ, .of_map_of_injective (eq ▸ prim) inj, ⟦ε⟧ₜ ^ ℓ - 1, by simp, ?_⟩
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (PreTilt.coeff 0 (PeriodRingTheory.rt (k - 1 + j) ε))
  have near := PeriodRingTheory.norm_sharp_sub (C := PadicComplexCompletion ℓ) hr
  rw [← eq, RingHom.comp_apply, ← map_sub, ← map_natCast (algebraMap (PadicAlgClosureIntegers₄ ℓ) (PadicComplexCompletion ℓ))] at near
  simp only [map_sub, map_one, map_pow, WittVector.map_teichmuller]
  have dvd : (ℓ : PadicAlgClosureIntegers₄ ℓ) ∣ ringOfIntegersToZbar e ζ - r := PeriodRingTheory.algClosureIntegers_dvd (O := ℤ_[ℓ]) (K := ℚ_[ℓ]) (x := ringOfIntegersToZbar e ζ - r) (y := ℓ) near
  rw [Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 dvd), hr, ← PeriodRingTheory.coeff_tiltRoot (k - 1), ← PeriodRingTheory.tiltRoot_add_pow₂ (k - 1) j, map_pow, map_pow,
    pow_succ, pow_mul]

omit [IsGalois ℚ Ω] in
theorem exists_witness : ∃ n : ℕ, ∀ k a b : ℕ, 2 * k + 1 ≤ ℓ ^ b → ∃ (s : 𝓞 Ω) (ω q : WittVector ℓ (PadicAlgClosureIntegers₄ ℓ)), s ^ ℓ ^ (k - 1 + a) = ℓ ∧
    ω - ℓ ^ (n + 2 * (a + b + 1)) ∈ inside ℓ k (openBall ℓ) ∧ q ∈ inside ℓ k (openBall ℓ) ∧
      ∀ T, Represents k T (twoPiI ℓ) → q * T ≡ ⟦ringOfIntegersToZbar e s⟧ₜ * (⟦ringOfIntegersToZbar e s⟧ₜ * ω) [SMOD half ℓ k] := by
  obtain ⟨ε, y, n, prim, small, eq⟩ := exists_twoPiI_mul_eq (ℓ := ℓ)
  refine ⟨n, fun k a b hb => ?_⟩
  obtain ⟨Y, inY, hY⟩ := exists_lifts_of_isSmall k small
  obtain ⟨ζ, hζ, lifts⟩ := exists_lifts_root e prim k (a + b)
  obtain ⟨s, hs⟩ : ∃ s : 𝓞 Ω, s ^ ℓ ^ (k - 1 + a) = ℓ := (IsAlgClosed.exists_pow_nat_eq (ℓ : Ω) (NeZero.pos (ℓ ^ (k - 1 + a)))).elim fun s hs =>
    ⟨⟨s, IsIntegral.of_pow (NeZero.pos (ℓ ^ (k - 1 + a))) (by rw [hs]; exact (ℓ : 𝓞 Ω).2)⟩, RingOfIntegers.ext hs⟩
  obtain ⟨π, hπ⟩ : (ringOfIntegersToZbar e ζ - 1) ^ (2 * k) ∣ ringOfIntegersToZbar e s := by
    have := map_dvd (ringOfIntegersToZbar e) ((pow_dvd_pow _ (show 2 * k * ℓ ^ (k - 1 + a) ≤ _ by
      rw [← add_assoc, pow_add _ _ b, mul_comm]; exact Nat.mul_le_mul_left _ (by omega))).trans (sub_one_pow_dvd hζ))
    rw [← hs, pow_mul, dvd_iff_norm_le] at this
    exact dvd_iff_norm_le.2 (le_of_pow_le_pow_left₀ (NeZero.ne (ℓ ^ (k - 1 + a))) (norm_nonneg _) (by simpa using this))
  obtain ⟨q, z, hq⟩ := exists_teichmuller_pow_eq (⟦ringOfIntegersToZbar e ζ⟧ₜ - 1) k
  rw [← WittVector.constantCoeff_apply, map_sub, map_one, WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero] at hq
  set ω := ∑ i ∈ .range (ℓ ^ (a + b + 1)), ⟦ringOfIntegersToZbar e ζ⟧ₜ ^ i with hω
  refine ⟨s, ℓ ^ n * ω ^ 2, (q * ⟦π⟧ₜ) ^ 2 * Y, hs, ?_, Ideal.mul_mem_left _ _ inY, fun T ⟨_, T', hT, near⟩ => ?_⟩
  · have : CharP (PadicAlgClosureIntegers₄ ℓ ⧸ openBall ℓ) ℓ := (CharP.charP_iff_prime_eq_zero hℓ.out).2 (Ideal.Quotient.eq_zero_iff_mem.2 ell_mem_openBall)
    have one : Ideal.Quotient.mk (openBall ℓ) (ringOfIntegersToZbar e ζ) = 1 := sub_eq_zero.1 <| eq_zero_of_pow_eq_zero (n := ℓ ^ (k - 1 + (a + b) + 1)) <| by
      rw [sub_pow_char_pow, ← map_pow, ← map_pow, hζ.pow_eq_one]; simp
    rw [inside, Ideal.mem_comap]
    refine Ideal.mem_of_dvd _ (dvd_of_eq ?_) (zero_mem _)
    simp [hω, WittVector.map_teichmuller, one]
    ring
  have product := ((hT.mul hY).unique (by rw [eq, sq]; exact (lifts_pow n).mul (lifts.mul lifts))).mono one_le_half
  have power := (add_pow_mul_modEq (k := k) ((⟦ringOfIntegersToZbar e ζ⟧ₜ - 1) * q) z).mono one_le_half
  rw [← geom_sum_mul, ← hω] at product
  rw [hπ, map_mul, map_pow, hq]
  simp only [SModEq.idealQuotientMk, map_mul, map_pow] at near product power ⊢
  rw [near, power, mul_assoc, mul_comm _ (Ideal.Quotient.mk _ T'), product]
  ring

end FontaineMazurTheory.Witt
