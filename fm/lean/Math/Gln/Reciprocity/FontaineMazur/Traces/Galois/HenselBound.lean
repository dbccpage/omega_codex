import Gln.ForMathlib.NumberField.Discriminant.Bounds

noncomputable section

open NumberField IsDedekindDomain

namespace FontaineMazurTheory.Traces.Galois

variable {F : Type} [Field F] [NumberField F] [IsGalois ℚ F] (w : HeightOneSpectrum (𝓞 F))

omit [IsGalois ℚ F] in
theorem card_inertia_mem {m : ℕ} {y : 𝓞 F} (hy : y ∉ w.asIdeal)
    (h : ∀ z, ∑ σ : Gal(F/ℚ), σ • (y * z) ∈ w.asIdeal ^ m) :
    (Nat.card (w.asIdeal.inertia Gal(F/ℚ)) : 𝓞 F) ∈ w.asIdeal ^ m := by
  classical
  set P := w.asIdeal ^ m
  set I := w.asIdeal.inertia Gal(F/ℚ)
  let Good (t : Gal(F/ℚ) → 𝓞 F) : Prop := ∀ z, ∑ σ, t σ * σ • (y * z) ∈ P
  let A : Submonoid (Gal(F/ℚ) → 𝓞 F) :=
    { carrier := {s | ∀ t, Good t → Good (s * t)}
      mul_mem' := fun ha hb t ht => mul_assoc _ _ t ▸ ha _ (hb t ht)
      one_mem' := fun t ht => (one_mul t).symm ▸ ht }
  have linear (x a : 𝓞 F) : (fun σ : Gal(F/ℚ) => σ • x - a) ∈ A := fun t ht z => by
    convert P.sub_mem (ht (x * z)) (P.mul_mem_left a (ht z)) using 1
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, smul_mul', Pi.mul_apply]
    exact Finset.sum_congr rfl fun σ _ => by ring
  choose! x hx using fun σ (hσ : σ ∉ I) => (not_forall.1 hσ : ∃ x : 𝓞 F, σ • x - x ∉ w.asIdeal)
  let t : Gal(F/ℚ) → 𝓞 F := ∏ τ with τ ∉ I, fun σ => σ • x τ - τ • x τ
  have : Finite (𝓞 F ⧸ P) := P.finiteQuotientOfFreeOfNeBot (pow_ne_zero _ w.ne_bot)
  obtain ⟨M, hM⟩ := Nat.exists_eq_add_one.2 (Nat.card_pos (α := (𝓞 F ⧸ P)ˣ))
  have sum := (A.pow_mem (A.prod_mem fun _ _ => linear _ _ : t ∈ A) (M + 1)) 1
    (by simpa [Good] using h) (y ^ M)
  have term (σ : Gal(F/ℚ)) : Ideal.Quotient.mk P ((t ^ (M + 1) * 1) σ * σ • (y * y ^ M)) =
      if σ ∈ I then 1 else 0 := by
    rw [mul_one, ← pow_succ', smul_pow', Pi.pow_apply, ← mul_pow, map_pow]
    split_ifs with hσ
    · have prime : t σ * σ • y ∉ w.asIdeal := by
        refine w.isPrime.mul_notMem ?_ fun mem => hy (by simpa using w.asIdeal.sub_mem mem (hσ y))
        simp only [t, Finset.prod_apply, Ideal.IsPrime.prod_mem_iff]
        rintro ⟨τ, hτ, mem⟩
        exact hx τ (by simpa using hτ) (by simpa using w.asIdeal.sub_mem (hσ (x τ)) mem)
      obtain ⟨u, hu⟩ : IsUnit (Ideal.Quotient.mk P (t σ * σ • y)) :=
        Ideal.Quotient.isUnit_mk_pow_of_notMem _ prime
      rw [← hu, ← hM, ← Units.val_pow_eq_pow_val, pow_card_eq_one', Units.val_one]
    · have : t σ = 0 := by
        simp only [t, Finset.prod_apply]
        exact Finset.prod_eq_zero (i := σ) (by simpa) (sub_self _)
      simp [this]
  rw [← Ideal.Quotient.eq_zero_iff_mem] at sum ⊢
  rw [map_sum, Finset.sum_congr rfl fun σ _ => term σ] at sum
  simpa [Fintype.card_subtype] using sum

theorem differentExponent_lt : (w.differentExponent ℚ : ℤ) <
    w.ord ((w.residueChar * Nat.card (w.asIdeal.inertia Gal(F/ℚ)) : ℕ) : F) := by
  set e := Nat.card (w.asIdeal.inertia Gal(F/ℚ))
  set n := w.residueChar * e
  have ne : (n : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.2 (mul_ne_zero w.residueChar_prime.ne_zero Nat.card_pos.ne')
  have finite : FiniteMultiplicity w.asIdeal (.span {(n : 𝓞 F)}) :=
    .of_prime_left w.prime (by simpa using ne)
  rw [← map_natCast (algebraMap (𝓞 F) F), w.ord_algebraMap_eq_multiplicity ne, Nat.cast_lt, ← not_le,
    w.le_differentExponent_iff, ← differentIdeal_int_eq]
  intro dvd
  obtain ⟨Q, eq, hQ⟩ := finite.exists_eq_pow_mul_and_not_dvd
  obtain ⟨y, mem, hy⟩ := SetLike.not_le_iff_exists.1 (mt Ideal.dvd_iff_le.2 hQ)
  have map : (Ideal.span {(n : ℤ)}).map (algebraMap ℤ (𝓞 F)) = .span {(n : 𝓞 F)} := by
    simp [Ideal.map_span]
  refine finite.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _) ?_
  rw [Ideal.dvd_span_singleton, pow_succ']
  conv_rhs => rw [Nat.cast_mul]
  refine Ideal.mul_mem_mul (w.natCast_mem_iff.2 dvd_rfl) (card_inertia_mem w hy fun z => ?_)
  have trace : Algebra.intTrace ℤ (𝓞 F) (y * z) ∈ Ideal.span {(n : ℤ)} := by_contra fun h =>
    not_dvd_differentIdeal_of_intTrace_not_mem ℤ _ Q (map.trans eq).symm _ (Q.mul_mem_right z mem) h dvd
  convert Ideal.le_of_dvd (pow_multiplicity_dvd w.asIdeal _)
    (map ▸ Ideal.mem_map_of_mem (algebraMap ℤ (𝓞 F)) trace) using 1
  apply RingOfIntegers.coe_injective
  rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply ℤ ℚ F,
    Algebra.algebraMap_intTrace (L := F), trace_eq_sum_automorphisms, map_sum]
  rfl

theorem card_inertia : Nat.card (w.asIdeal.inertia Gal(F/ℚ)) = w.asIdeal.ramificationIdx ℤ := by
  rw [Ideal.card_inertia_eq_ramificationIdxIn (w.asIdeal.under ℤ),
    Ideal.ramificationIdxIn_eq_ramificationIdx _ w.asIdeal Gal(F/ℚ)]

theorem logRootDiscr_le_log {n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0) (unramified : IsUnramifiedOutside F n)
    (wild : ∀ (w : HeightOneSpectrum (𝓞 F)) (k : ℕ),
      w.residueChar ^ k ∣ Nat.card (w.asIdeal.inertia Gal(F/ℚ)) → w.residueChar ^ k ∣ m) :
    logRootDiscr F ≤ Real.log (n * m : ℕ) := by
  rw [logRootDiscr_eq_primeAverage, ← primeAverage_ord_natCast (K := F)]
  refine primeAverage_mono fun w => ?_
  have hp := w.residueChar_prime
  suffices (w.differentExponent ℚ : ℤ) ≤ w.ord ((n * m : ℕ) : F) by exact_mod_cast this
  by_cases dvd : w.residueChar ∣ n
  · refine (differentExponent_lt w).le.trans ?_
    rw [w.ord_natCast, w.ord_natCast, Nat.factorization_mul hn hm,
      Nat.factorization_mul hp.ne_zero Nat.card_pos.ne', Finsupp.add_apply, Finsupp.add_apply,
      hp.factorization_self]
    have h₁ := (hp.dvd_iff_one_le_factorization hn).1 dvd
    have h₂ := (hp.pow_dvd_iff_le_factorization hm).1 (wild w _ (Nat.ordProj_dvd _ _))
    exact mul_le_mul_of_nonneg_left (by omega) (by positivity)
  · rw [w.differentExponent_eq_zero_iff.2 (w.ramificationIdx_ringOfIntegers_rat.trans
      (isUnramifiedOutside_iff.1 unramified w dvd)), w.ord_natCast, Nat.cast_zero]
    positivity

end FontaineMazurTheory.Traces.Galois
