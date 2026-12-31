import Gln.Results.Clauses.IntegralRepresentations.IntermediateStatements

set_option autoImplicit false

noncomputable section
namespace MainClauses.IntegralRep
open NumberField IsDedekindDomain Filter

namespace BCyc

theorem eq_of_sub_mem {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {n : ℕ} (hn : (n : R) ∉ I) {a b : R}
    (ha : a ^ n = 1) (hb : b ^ n = 1) (h : a - b ∈ I) : a = b := by
  by_contra hne
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have h1 := geom_sum₂_mul a b n
  rw [ha, hb, sub_self] at h1
  have h2 := congrArg (Ideal.Quotient.mk I) ((mul_eq_zero.1 h1).resolve_right (sub_ne_zero.2 hne))
  simp only [map_sum, map_mul, map_pow, Ideal.Quotient.eq.2 h, geom_sum₂_self, map_zero] at h2
  refine hn (Ideal.Quotient.eq_zero_iff_mem.1 ?_)
  rw [map_natCast]
  exact (((IsUnit.of_pow_eq_one hb hn0).map (Ideal.Quotient.mk I)).pow _).mul_left_eq_zero.1 h2

theorem apply_root {F L : Type} [Field F] [Field L] [Algebra F L] {𝔓 : Ideal (𝓞 L)} {σ : L ≃ₐ[F] L} {q n : ℕ}
    (hσ : ∀ x, σ • x - x ^ q ∈ 𝔓) (hn : (n : 𝓞 L) ∉ 𝔓) {ζ : L} (hζ : ζ ^ n = 1) : σ ζ = ζ ^ q := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  obtain ⟨z, rfl⟩ : ∃ z : 𝓞 L, (z : L) = ζ := ⟨⟨ζ, IsIntegral.of_pow (Nat.pos_of_ne_zero hn0) (hζ ▸ isIntegral_one)⟩, rfl⟩
  have hz : z ^ n = 1 := RingOfIntegers.ext hζ
  have h : σ • z = z ^ q :=
    eq_of_sub_mem hn (by rw [← smul_pow', hz, smul_one]) (by rw [pow_right_comm, hz, one_pow]) (hσ z)
  exact congrArg (fun x : 𝓞 L => (x : L)) h

section
variable {K : Type} [Field K] [NumberField K] {ℓ : ℕ} [Fact ℓ.Prime]

theorem cyclotomic_eq {v : Place K} {𝔓 : Ideal (𝓞 (AlgebraicClosure K))} {σ : Gal K} {q : ℕ} (hv : ¬ LiesOver v ℓ)
    (h𝔓 : IsPrimeOver 𝔓 v) (hσ : ∀ x, σ • x - x ^ q ∈ 𝔓) : cyclotomic ℓ σ = q := by
  obtain ⟨hprime, hover⟩ := h𝔓
  have hℓ : (ℓ : 𝓞 (AlgebraicClosure K)) ∉ 𝔓 := fun h => hv ((Ideal.mem_of_liesOver 𝔓 v.asIdeal _).2 (by rwa [map_natCast]))
  have h : (cyclotomicCharacter (AlgebraicClosure K) ℓ σ.toRingEquiv).1 = q := by
    refine PadicInt.ext_of_toZModPow.1 fun n => ?_
    rw [cyclotomicCharacter.toZModPow, map_natCast]
    refine (modularCyclotomicCharacter.unique _ _ _ fun t ht => ?_).symm
    rw [mem_rootsOfUnity'] at ht
    rw [ZMod.val_natCast, ← pow_eq_pow_mod _ ht]
    exact apply_root hσ (fun h => hℓ (hprime.mem_of_pow_mem n (by rwa [Nat.cast_pow] at h))) ht
  rw [cyclotomic, h, PadicInt.coe_natCast, map_natCast]

omit [NumberField K] in
variable (K ℓ) in
theorem exists_hom (k : ℕ) : ∃ r : Gal K →ₜ* GL (Fin 1) (PadicAlgCl ℓ), ∀ σ, (r σ).1 = cyclotomic ℓ σ ^ k • 1 := by
  let c := (cyclotomicCharacter (AlgebraicClosure K) ℓ).comp (MulSemiringAction.toRingAut (Gal K) (AlgebraicClosure K))
  let χ : Gal K →* PadicAlgCl ℓ :=
    ((algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).comp PadicInt.Coe.ringHom).toMonoidHom.comp ((Units.coeHom _).comp c)
  have hχ : Continuous χ := (continuous_algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).comp
    (continuous_subtype_val.comp ((Units.continuous_val (M := ℤ_[ℓ])).comp (cyclotomicCharacter.continuous ℓ K (AlgebraicClosure K))))
  let f : Gal K →* Mat 1 (PadicAlgCl ℓ) :=
    { toFun σ := χ σ ^ k • 1
      map_one' := by rw [map_one, one_pow, one_smul]
      map_mul' σ τ := by rw [map_mul, mul_pow, smul_mul_smul_comm, mul_one] }
  have hf : Continuous f := (hχ.pow k).smul continuous_const
  exact ⟨⟨f.toHomUnits, Continuous.of_coeHom_comp hf⟩, fun σ => rfl⟩

theorem norm_eq (v : Place K) {c : ℕ} {ζ : 𝓞 K} (hζ : IsPrimitiveRoot ζ c) (hc : (c : 𝓞 K) ∉ v.asIdeal)
    (h : ∀ x, x - x ^ (c + 1) ∈ v.asIdeal) : norm v = c + 1 := by
  classical
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  let _ := Ideal.Quotient.field v.asIdeal
  have : Finite (𝓞 K ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot
  let _ := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
  have hN : norm v = Fintype.card (𝓞 K ⧸ v.asIdeal) := Nat.card_eq_fintype_card (α := 𝓞 K ⧸ v.asIdeal)
  have h1 : Fintype.card (𝓞 K ⧸ v.asIdeal) - 1 ∣ c := by
    refine (FiniteField.forall_pow_eq_one_iff _ c).1 fun u => ?_
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective u.1
    have hu := Ideal.Quotient.eq.2 (h x)
    rw [map_pow, hx, pow_succ] at hu
    exact Units.ext ((mul_eq_right₀ u.ne_zero).1 hu.symm)
  have h2 : c ∣ Fintype.card (𝓞 K ⧸ v.asIdeal) - 1 := by
    refine hζ.dvd_of_pow_eq_one _ (eq_of_sub_mem hc (by rw [pow_right_comm, hζ.1, one_pow]) (one_pow _) (Ideal.Quotient.eq.1 ?_))
    rw [map_pow, map_one]
    exact FiniteField.pow_card_sub_one_eq_one _ ((hζ.isUnit hc0).map _).ne_zero
  have := Nat.dvd_antisymm h1 h2
  omega

end

theorem pow_smul_sub_mem {G R : Type} [Monoid G] [CommRing R] [MulAction G R] {I : Ideal R} {σ : G} {q : ℕ}
    (h : ∀ x, σ • x - x ^ q ∈ I) (j : ℕ) (x : R) : σ ^ j • x - x ^ q ^ j ∈ I := by
  simp only [← Ideal.Quotient.eq, map_pow] at h ⊢
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ' σ, mul_smul, h, ih, ← pow_mul, ← pow_succ]

theorem exists_adjoin {L : Type} [Field L] [Algebra ℚ L] (k : IntermediateField ℚ L) [NumberField k] {ζ : L} (hζ : IsIntegral ℚ ζ) :
    ∃ k' : IntermediateField ℚ L, NumberField k' ∧ k ≤ k' ∧ ζ ∈ k' ∧ ∀ τ ∈ k.fixingSubgroup, τ ζ = ζ → τ ∈ k'.fixingSubgroup := by
  have : CharZero L := algebraRat.charZero L
  obtain rfl : ‹Algebra ℚ L› = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  have := IntermediateField.adjoin.finiteDimensional hζ
  refine ⟨k ⊔ IntermediateField.adjoin ℚ {ζ}, NumberField.of_module_finite ℚ _, le_sup_left,
    le_sup_right (a := k) (IntermediateField.mem_adjoin_simple_self ℚ ζ), fun τ hτ h => ?_⟩
  rw [IntermediateField.fixingSubgroup_sup]
  have hfix : ζ ∈ IntermediateField.fixedField (MulAction.stabilizer (L ≃ₐ[ℚ] L) ζ) := fun g => g.2
  exact ⟨hτ, (IntermediateField.le_iff_le _ _).1 (IntermediateField.adjoin_simple_le_iff.2 hfix) h⟩

theorem exists_place (k : IntermediateField ℚ Qbar) [NumberField k] {𝔓 : Ideal (𝓞 Qbar)} [𝔓.IsPrime] {p c : ℕ} {ζ : Qbar} {τ : AbsoluteGaloisRat}
    (hp : p ≠ 0) (hp𝔓 : (p : 𝓞 Qbar) ∈ 𝔓) (hc : (c : 𝓞 Qbar) ∉ 𝔓) (hζ : IsPrimitiveRoot ζ c) (hζk : ζ ∈ k) (hτk : τ ∈ k.fixingSubgroup)
    (hτ : ∀ x, τ • x - x ^ (c + 1) ∈ 𝔓) : ∃ v : Place k, LiesOver v p ∧ 𝔓.LiesOver v.asIdeal ∧ norm v = c + 1 := by
  have : NeZero c := ⟨by rintro rfl; simp at hc⟩
  have hmem (n : ℕ) : (n : 𝓞 k) ∈ 𝔓.under (𝓞 k) ↔ (n : 𝓞 Qbar) ∈ 𝔓 := by rw [Ideal.under_def, Ideal.mem_comap, map_natCast]
  have hne : 𝔓.under (𝓞 k) ≠ ⊥ := (Submodule.ne_bot_iff _).2 ⟨p, (hmem p).2 hp𝔓, Nat.cast_ne_zero.2 hp⟩
  have hz : IsPrimitiveRoot (⟨ζ, hζk⟩ : k) c := IsPrimitiveRoot.coe_submonoidClass_iff.1 hζ
  refine ⟨⟨𝔓.under (𝓞 k), inferInstance, hne⟩, (hmem p).2 hp𝔓, ⟨rfl⟩,
    norm_eq _ hz.toInteger_isPrimitiveRoot (mt (hmem c).1 hc) fun x => ?_⟩
  have hx : τ • algebraMap (𝓞 k) (𝓞 Qbar) x = algebraMap (𝓞 k) (𝓞 Qbar) x := RingOfIntegers.ext (hτk (x : k))
  have h := hτ (algebraMap (𝓞 k) (𝓞 Qbar) x)
  rwa [hx, ← map_pow, ← map_sub] at h

end BCyc

theorem cyclotomic_facts (h₁ : St_places) : St_cyclotomic := by
  intro K _ _ ℓ _
  have hfrob (v : Place K) (σ) (hv : ¬ LiesOver v ℓ) : IsFrobenius v σ → cyclotomic ℓ σ = norm v :=
    fun ⟨_, h𝔓, hσ⟩ => BCyc.cyclotomic_eq hv h𝔓 hσ
  have hfin : ∀ᶠ v : Place K in cofinite, ¬ LiesOver v ℓ := ((h₁ K).finite_over ℓ Fact.out).1.eventually_cofinite_notMem
  refine ⟨hfrob, fun k => ?_⟩
  obtain ⟨r, hr⟩ := BCyc.exists_hom K ℓ k
  have hun : ∀ᶠ v in cofinite, IsUnramifiedAt r v := hfin.mono fun v hv 𝔓 h𝔓 σ hσ => Units.ext <| by
    rw [hr, BCyc.cyclotomic_eq (q := 1) hv h𝔓 fun x => by rw [pow_one]; exact hσ x]
    simp
  refine ⟨⟨r, hun⟩, hr, 1, (h₁ K).mono (fun v hv σ hσ => ⟨norm v ^ k, ?_, by simp⟩) ((h₁ K).cofinite hfin)⟩
  simp [Rep.mat, hr, hfrob v σ hv hσ]

theorem cyclotomic_place (h₁ : St_places) : St_cyclotomic_place := by
  rintro k _ v σ p j hp hvp hun ⟨𝔓, hprime, hover, hσ⟩ hj
  obtain ⟨f, hf, hN⟩ := (h₁ k).pow v p hp hvp
  have hlt : 1 < norm v ^ j := Nat.one_lt_pow hj.ne' ((h₁ k).two_le v)
  obtain ⟨c, hc⟩ : ∃ c, norm v ^ j = c + 1 := ⟨norm v ^ j - 1, by omega⟩
  have : NeZero c := ⟨by omega⟩
  have hdvd : p ∣ c + 1 := by rw [← hc, hN]; exact dvd_pow (dvd_pow_self p hf.ne') hj.ne'
  have hnot (Q : Ideal (𝓞 Qbar)) (hQ : Q.IsPrime) (h : (p : 𝓞 Qbar) ∈ Q) : (c : 𝓞 Qbar) ∉ Q := fun h' =>
    hQ.one_notMem (by simpa using Q.sub_mem (Q.mem_of_dvd (Nat.cast_dvd_cast hdvd) h) h')
  have hp𝔓 : (p : 𝓞 Qbar) ∈ 𝔓 := by simpa only [map_natCast] using (Ideal.mem_of_liesOver 𝔓 v.asIdeal p).1 hvp
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qbar c
  obtain ⟨k', hk', hle, hζk, hfix⟩ := BCyc.exists_adjoin k (ζ := ζ) (hζ.isIntegral (NeZero.pos c)).tower_top
  have hτ : ∀ x, σ.1 ^ j • x - x ^ (c + 1) ∈ 𝔓 := hc ▸ BCyc.pow_smul_sub_mem hσ j
  have hτk : σ.1 ^ j ∈ k'.fixingSubgroup :=
    hfix _ (pow_mem σ.2 j) (by rw [BCyc.apply_root hτ (hnot 𝔓 hprime hp𝔓) hζ.1, pow_succ, hζ.1, one_mul])
  obtain ⟨v', hv'p, hover', hN'⟩ := BCyc.exists_place k' hp.ne_zero hp𝔓 (hnot 𝔓 hprime hp𝔓) hζ hζk hτk hτ
  refine ⟨k', hk', hle, v', ⟨_, hτk⟩, fun τ h => hfix τ (hun τ h) ?_, hv'p, ⟨𝔓, hprime, hover', by rw [hN']; exact hτ⟩, rfl⟩
  obtain ⟨Q, hQ, hpQ, h⟩ := h
  rw [BCyc.apply_root (q := 1) (fun x => by rw [pow_one]; exact h x) (hnot Q hQ hpQ) hζ.1, pow_one]

end MainClauses.IntegralRep
