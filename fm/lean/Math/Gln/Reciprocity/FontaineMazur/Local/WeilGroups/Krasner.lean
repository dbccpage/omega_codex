import Gln.Reciprocity.FontaineMazur.Local.WeilGroups.Separable

open NumberField Polynomial IsDedekindDomain
open scoped IntermediateField

namespace FontaineMazurTheory.Local.Groups

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {q : ℕ}

theorem exists_dvd_or_dvd (𝔓 : Ideal (𝓞 Ω)) [𝔓.IsMaximal] (a : 𝓞 Ω) {c : 𝓞 Ω} (ne : c ≠ 0) :
    ∃ d ∉ 𝔓, c ∣ a * d ∨ a ∣ c * d := by
  obtain ⟨F, _, _, _, t, ht⟩ : ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : Algebra F Ω) (t : F),
      algebraMap F Ω t = a / c := by
    have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ) (a / c : Ω))
    exact ⟨ℚ⟮(a / c : Ω)⟯, _, .of_module_finite ℚ _, inferInstance, IntermediateField.AdjoinSimple.gen _ _, rfl⟩
  obtain ⟨n, d, h⟩ := HeightOneSpectrum.exists_primeCompl_mul_eq_or_mul_eq ⟨𝔓.under (𝓞 F), inferInstance,
    Ring.ne_bot_of_isMaximal_of_not_isField inferInstance (RingOfIntegers.not_isField F)⟩ t
  have key {x y : 𝓞 F} (e : t * algebraMap _ _ x = algebraMap _ _ y) : a * algebraMap _ _ x = c * algebraMap _ _ y := by
    have := congrArg (algebraMap F Ω) e
    rw [map_mul, ht, div_mul_eq_mul_div, div_eq_iff (by simpa)] at this
    exact RingOfIntegers.ext (this.trans (mul_comm ..))
  exact ⟨algebraMap (𝓞 F) _ d, d.2, h.imp (fun e => ⟨_, key e⟩) fun e => ⟨_, (key e).symm⟩⟩

theorem exists_dvd_of_dvd_prod (𝔓 : Ideal (𝓞 Ω)) [max : 𝔓.IsMaximal] {c : 𝓞 Ω} (ne : c ≠ 0) (mem : c ∈ 𝔓)
    (s : Multiset (𝓞 Ω)) (dvd : c ^ (s.card + 1) ∣ s.prod) : ∃ a ∈ s, ∃ d ∉ 𝔓, c ∣ a * d := by
  by_contra! none
  obtain ⟨d, unit, h⟩ : ∃ d ∉ 𝔓, s.prod ∣ c ^ s.card * d := by
    clear dvd
    induction s using Multiset.induction with
    | empty => exact ⟨1, 𝔓.one_notMem, by simp⟩
    | cons a s ih =>
      obtain ⟨d, hd, h⟩ := ih fun b hb => none b (Multiset.mem_cons_of_mem hb)
      obtain ⟨e, he, k⟩ := exists_dvd_or_dvd 𝔓 a ne
      refine ⟨e * d, max.isPrime.mul_notMem he hd, ?_⟩
      rw [Multiset.prod_cons, Multiset.card_cons, pow_succ', mul_mul_mul_comm]
      exact mul_dvd_mul (k.resolve_left (none a (by simp) e he)) h
  exact unit (𝔓.mem_of_dvd ((mul_dvd_mul_iff_left (pow_ne_zero s.card ne)).1 (pow_succ c _ ▸ dvd.trans h)) mem)

theorem exists_separable_near (hq : q.Prime) {c : ℕ} (coprime : c.Coprime q) {P₀ : ℤ[X]} (monic : P₀.Monic) :
    ∃ P A B : ℤ[X], P.Monic ∧ (P.map (Int.castRingHom (ZMod q))).Separable ∧ P = P₀ * A + c ^ (P.natDegree + 1) * B := by
  have := Fact.mk hq
  have hR := (monic.mul monic_X).pow q
  have deg : ((P₀ * X) ^ q).natDegree = q * (P₀.natDegree + 1) := by simp [monic.natDegree_mul monic_X]
  obtain ⟨A, hA⟩ : P₀ ∣ (P₀ * X) ^ q := (dvd_mul_right ..).pow hq.ne_zero
  generalize (P₀ * X) ^ q = R at *
  obtain ⟨u, v, bezout⟩ := (Nat.isCoprime_iff_coprime.2 coprime).pow_left (m := R.natDegree + 1)
  have two : 1 < R.natDegree := by nlinarith [hq.two_le]
  have low : (C (u * c ^ (R.natDegree + 1)) * (X ^ R.natDegree - R - X)).degree < R.degree := by
    rw [← smul_eq_C_mul]
    refine (degree_smul_le ..).trans_lt ((degree_sub_le ..).trans_lt (max_lt ?_ (degree_lt_degree (by simpa))))
    rw [← degree_neg, neg_sub]
    exact degree_sub_lt (by simp [degree_eq_natDegree hR.ne_zero]) hR.ne_zero (by simp [hR])
  refine ⟨_, A, C u * (X ^ R.natDegree - R - X), hR.add_of_left low, ?_, ?_⟩
  · have one : Int.castRingHom (ZMod q) (u * c ^ (R.natDegree + 1)) = 1 := by
      simpa using congrArg (Int.castRingHom (ZMod q)) bezout
    convert galois_poly_separable (K := ZMod q) q R.natDegree ⟨_, deg⟩ using 1
    rw [Polynomial.map_add, Polynomial.map_mul, map_C, one]
    simp
    ring
  · rw [natDegree_add_eq_left_of_degree_lt low, ← hA, C_mul, C_pow, C_eq_natCast]
    ring

variable [IsAlgClosed Ω]

theorem exists_level_absorbing (hq : q.Prime) (N : Level Ω) : ∃ M : Level Ω,
    (∀ 𝔔 : Ideal (𝓞 Ω), 𝔔.IsMaximal → (q : 𝓞 Ω) ∈ 𝔔 → 𝔔.inertia Gal(Ω/ℚ) ≤ M.toSubgroup) ∧
    ∀ p : ℕ, p.Prime → p ≠ q → ∀ 𝔓 : Ideal (𝓞 Ω), 𝔓.IsMaximal → (p : 𝓞 Ω) ∈ 𝔓 →
      ∀ σ ∈ 𝔓.inertia Gal(Ω/ℚ), σ ∈ M → σ ∈ N := by
  classical
  have moved (g : Gal(N.Fixed/ℚ)) : ∃ (x : 𝓞 N.Fixed) (n : ℕ), n ≠ 0 ∧ (g ≠ 1 → g • x - x ∣ n) := by
    by_cases! h : ∀ x : 𝓞 N.Fixed, g • x = x
    · have := IsGaloisGroup.faithful (G := Gal(N.Fixed/ℚ)) ℤ (B := 𝓞 N.Fixed)
      exact ⟨0, 1, one_ne_zero, absurd (eq_of_smul_eq_smul (α := 𝓞 N.Fixed) (by simpa))⟩
    · obtain ⟨x, ne⟩ := h
      exact ⟨x, _, by simpa [sub_eq_zero] using ne, fun _ => Ideal.mem_span_singleton.1 (Ideal.absNorm_mem _)⟩
  choose x n ne dvd using moved
  obtain ⟨a, b, hb, eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := ∏ g, n g) (Finset.prod_ne_zero_iff.2 fun g _ => ne g) q hq.ne_one
  let m := ∏ p ∈ (Primes.ramified N.Fixed).erase q, p
  have coprime : (b * m).Coprime q := .mul_left (hq.coprime_iff_not_dvd.2 hb).symm <| .prod_left fun p hp =>
    (Nat.coprime_primes (Primes.mem_ramified.1 (Finset.mem_of_mem_erase hp)).1 hq).2 (Finset.ne_of_mem_erase hp)
  have pos : b * m ≠ 0 := fun e => hq.ne_one (by simpa [e] using coprime)
  obtain ⟨P, A, B, monic, separable, near⟩ := exists_separable_near hq coprime
    (monic_prod_of_monic .univ (fun g => minpoly ℤ (x g)) fun g _ => minpoly.monic (x g).isIntegral)
  obtain ⟨M, roots, unramified⟩ := exists_level_roots Ω hq monic separable
  refine ⟨M, unramified, fun p hp other 𝔓 max mem σ inert hσ => by_contra fun out => ?_⟩
  have hm : (m : 𝓞 Ω) ∈ 𝔓 := 𝔓.mem_of_dvd (Nat.cast_dvd_cast (Finset.dvd_prod_of_mem _ (Finset.mem_erase.2
    ⟨other, by_contra fun good => out ((notMem_ramified_iff hp N).1 good 𝔓 max mem inert)⟩))) mem
  let y := algebraMap _ (𝓞 Ω) (x (N.res σ))
  have splits := splits_of_monic (monic.map (algebraMap ℤ (𝓞 Ω)))
  obtain ⟨_, root, d, unit, k, hk⟩ := exists_dvd_of_dvd_prod 𝔓 (c := (b * m : ℕ)) (Nat.cast_ne_zero.2 pos)
    (by simpa using 𝔓.mul_mem_left b hm) ((P.aroots (𝓞 Ω)).map (y - ·)) (by
      have zero : aeval y (∏ g, minpoly ℤ (x g)) = 0 := by
        rw [map_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ (N.res σ)) (by rw [aeval_algebraMap_apply, minpoly.aeval, map_zero])
      rw [← splits.eval_eq_prod_roots_of_monic (monic.map _), Multiset.card_map, ← splits.natDegree_eq_card_roots,
        monic.natDegree_map, eval_map_algebraMap, congrArg (aeval y) near, map_add, map_mul, zero]
      simp)
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 root
  have hk' := congrArg (MulSemiringAction.toRingHom _ (𝓞 Ω) σ) hk
  simp only [map_mul, map_sub, map_natCast] at hk'
  simp only [MulSemiringAction.toRingHom_apply, (roots σ).1 hσ r (mem_aroots.1 hr).2] at hk'
  obtain ⟨z, hz⟩ := map_dvd (algebraMap _ (𝓞 Ω)) ((dvd (N.res σ) (by simpa)).trans
    (Nat.cast_dvd_cast (Finset.dvd_prod_of_mem n (Finset.mem_univ _))))
  rw [eq, map_natCast, map_sub, Traces.Galois.algebraMap_restrict_smul] at hz
  have key : (q : 𝓞 Ω) ^ a * (d * σ • d) = m * (z * (σ • k * d - k * σ • d)) := by
    refine mul_left_cancel₀ (Nat.cast_ne_zero.2 (left_ne_zero_of_mul pos)) ?_
    push_cast at hz hk hk'
    linear_combination d * σ • d * hz + z * d * hk' - z * σ • d * hk
  have hq' : (q : 𝓞 Ω) ∉ 𝔓 := Ideal.IsPrime.notMem_of_isCoprime_of_mem ((Nat.coprime_primes hp hq).2 other).cast mem
  exact max.isPrime.mul_notMem (mt (max.isPrime.mem_of_pow_mem a) hq')
    (max.isPrime.mul_notMem unit fun h => unit ((𝔓.sub_mem_iff_right h).1 (inert d))) (key ▸ 𝔓.mul_mem_right _ hm)

end FontaineMazurTheory.Local.Groups
