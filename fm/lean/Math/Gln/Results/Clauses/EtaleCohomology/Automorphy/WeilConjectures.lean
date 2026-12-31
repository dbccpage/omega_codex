import Gln.Results.Clauses.EtaleCohomology.Automorphy.Statement
import Gln.Reciprocity.AllWeights.EtaleCohomology.DelignePurity.Main
import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.FinitenessContinuity
import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.BrauerNesbitt

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain AlgebraicGeometry CategoryTheory Limits Polynomial Matrix Filter ReciprocityAllWeights.EtaleCohomologyOfVarieties UnitarySimilitudeShimura

namespace MainClauses.ArithmeticGeometry.Etale

section

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
theorem not_both (v : HeightOneSpectrum (𝓞 F)) {p q : ℕ} (h : p.Coprime q) (hp : (p : 𝓞 F) ∈ v.asIdeal) (hq : (q : 𝓞 F) ∈ v.asIdeal) : False := by
  obtain ⟨a, b, e⟩ := (Nat.isCoprime_iff_coprime.2 h).map (Int.castRingHom (𝓞 F))
  refine v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
  rw [← e, map_natCast, map_natCast]
  exact v.asIdeal.add_mem (v.asIdeal.mul_mem_left _ hp) (v.asIdeal.mul_mem_left _ hq)

omit [NumberField F] in
theorem exists_away (v : HeightOneSpectrum (𝓞 F)) : ∃ ℓ : ℕ, ℓ.Prime ∧ (ℓ : 𝓞 F) ∉ v.asIdeal := by
  by_cases h : ((2 : ℕ) : 𝓞 F) ∈ v.asIdeal
  · exact ⟨3, Nat.prime_three, not_both v (by norm_num) h⟩
  · exact ⟨2, Nat.prime_two, h⟩

variable (F) in
theorem infinite_places : Infinite (HeightOneSpectrum (𝓞 F)) := by
  have (p : Nat.Primes) : ∃ v : HeightOneSpectrum (𝓞 F), ((p : ℕ) : 𝓞 F) ∈ v.asIdeal := by
    have : Fact (p : ℕ).Prime := ⟨p.2⟩
    obtain ⟨Q, max, lies⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 F) (Ideal.span {((p : ℕ) : ℤ)})
    have mem : ((p : ℕ) : 𝓞 F) ∈ Q := by
      have : ((p : ℕ) : ℤ) ∈ Q.under ℤ := lies.over ▸ Ideal.mem_span_singleton_self _
      simpa [Ideal.mem_comap] using this
    refine ⟨⟨Q, max.isPrime, fun bot => ?_⟩, mem⟩
    rw [bot, Ideal.mem_bot, Nat.cast_eq_zero] at mem
    exact p.2.ne_zero mem
  choose v hv using this
  refine Infinite.of_injective v fun p q e => Subtype.ext ?_
  by_contra ne
  exact not_both (v p) ((Nat.coprime_primes p.2 q.2).2 ne) (hv p) (e ▸ hv q)

variable {Ω Ω' : Type} [Field Ω] [Algebra F Ω] [Field Ω'] [Algebra F Ω'] {ℓ r : ℕ} [Fact ℓ.Prime]
  {ρ : Gal(Ω/F) →* GL (Fin r) (PadicAlgCl ℓ)} {v : HeightOneSpectrum (𝓞 F)} {P P' : ℤ[X]}

variable (Ω v) in
theorem exists_frobenius [IsGalois F Ω] : ∃ (𝔓 : Ideal (𝓞 Ω)) (σ : Gal(Ω/F)), 𝔓.IsMaximal ∧ 𝔓.LiesOver v.asIdeal ∧
    ∀ x : 𝓞 Ω, σ • x - x ^ Ideal.absNorm v.asIdeal ∈ 𝔓 := by
  have := v.isMaximal
  obtain ⟨𝔓, max, lies⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 Ω) v.asIdeal
  obtain ⟨σ, hσ⟩ := SecondPrimeFrobenius.frobenius (K := F) 𝔓
  refine ⟨𝔓, σ, max, lies, ?_⟩
  rwa [← lies.over, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply] at hσ

theorem HasPolynomial.unique [IsGalois F Ω] (h : HasPolynomial ρ v P) (h' : HasPolynomial ρ v P') : P = P' := by
  obtain ⟨𝔓, σ, max, lies, frob⟩ := exists_frobenius Ω v
  exact Polynomial.map_injective _ (RingHom.injective_int _) (((h 𝔓 max lies).2 σ frob).symm.trans ((h' 𝔓 max lies).2 σ frob))

theorem HasPolynomial.natDegree [IsGalois F Ω] (h : HasPolynomial ρ v P) (monic : P.Monic) : P.natDegree = r := by
  obtain ⟨𝔓, σ, max, lies, frob⟩ := exists_frobenius Ω v
  rw [← monic.natDegree_map (Int.castRingHom (PadicAlgCl ℓ)), ← (h 𝔓 max lies).2 σ frob, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

theorem HasPolynomial.autCongr (h : HasPolynomial ρ v P) (c : Ω ≃ₐ[F] Ω') : HasPolynomial (ρ.comp c.autCongr.symm.toMonoidHom) v P := by
  intro 𝔓 max lies
  let f : 𝓞 Ω ≃ₐ[𝓞 F] 𝓞 Ω' := RingOfIntegers.mapAlgEquiv c
  have smul (g : Gal(Ω'/F)) (x : 𝓞 Ω) : f (c.autCongr.symm g • x) = g • f x := RingOfIntegers.ext (c.apply_symm_apply (g (c x)))
  obtain ⟨unr, frob⟩ := h (𝔓.comap f) inferInstance inferInstance
  refine ⟨fun σ hσ => unr (c.autCongr.symm σ) fun x => Ideal.mem_comap.2 ?_, fun σ hσ => ?_⟩
  · rw [map_sub, smul]
    exact hσ (f x)
  · have := frob (c.autCongr.symm σ) fun x => Ideal.mem_comap.2 (by rw [map_sub, map_pow, smul]; exact hσ (f x))
    rw [← map_inv] at this
    exact this

variable (ℓ) in
theorem nonempty_embedding : Nonempty (PadicAlgCl ℓ →+* ℂ) := by
  obtain ⟨ι, -⟩ := IntegerCoefficientPolynomial.exists_extension (ℓ := ℓ) (F := ℚ) (by simp) (algebraMap ℚ ℂ)
  let _ := ι.toAlgebra
  exact ⟨(IsAlgClosed.lift (R := ℚ_[ℓ]) (S := PadicAlgCl ℓ) (M := ℂ)).toRingHom⟩

theorem roots_map (ι : PadicAlgCl ℓ →+* ℂ) (P : ℤ[X]) : ((P.map (Int.castRingHom (PadicAlgCl ℓ))).map ι).roots = P.aroots ℂ := by
  rw [Polynomial.map_map, RingHom.ext_int (ι.comp _) (algebraMap ℤ ℂ)]

theorem map_trace_pow (ι : PadicAlgCl ℓ →+* ℂ) {M : Matrix (Fin r) (Fin r) (PadicAlgCl ℓ)} (h : M.charpoly = P.map (Int.castRingHom _)) (m : ℕ) :
    ι (M ^ m).trace = ((P.aroots ℂ).map (· ^ m)).sum := by
  have pow : (M ^ m).map ι = M.map ι ^ m := map_pow ι.mapMatrix M m
  rw [AddMonoidHom.map_trace, pow, Matrix.trace_eq_sum_roots_charpoly, ComplexEigenvalues.roots_pow, Matrix.charpoly_map, h, roots_map]

end

variable {k : CharactersWithLocalConditions.Fld} [NumberField k] {X Y : Scheme.{0}} {d : ℕ} {f : X ⟶ Spec (.of k)} {v : HeightOneSpectrum (𝓞 k)}
  {f₀ : Y ⟶ Spec (.of (Localization.AtPrime v.asIdeal))} {A : ℕ → Multiset ℂ}

variable (k) in
omit [NumberField k] in
theorem isAlgClosure : IsAlgClosure k CharactersWithLocalConditions.Qb := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) k⟩

variable (k) in
theorem isGalois : IsGalois k CharactersWithLocalConditions.Qb := by
  have := isAlgClosure k
  exact {}

theorem hasTheory (ℓ : ℕ) [Fact ℓ.Prime] : GoodReductionPurity.HasTheory ℓ := fun ι => ⟨etaleTheory ι, fun _ _ _ _ => rfl⟩

variable (v) in
theorem card_residue : Nat.card (IsLocalRing.ResidueField (Localization.AtPrime v.asIdeal)) = Ideal.absNorm v.asIdeal := by
  have := isGalois k
  obtain ⟨ℓ, -, away⟩ := exists_away v
  obtain ⟨𝔓, σ, max, lies, frob⟩ := exists_frobenius CharactersWithLocalConditions.Qb v
  exact (GoodReductionPurity.datum away max lies frob).2

theorem IsModelAt.exists_weilNumbers (h : IsModelAt d f v f₀) : ∃ A, AreWeilNumbers d f₀ (IsLocalRing.residue _) A := by
  have : Finite (IsLocalRing.ResidueField (Localization.AtPrime v.asIdeal)) :=
    Nat.finite_of_card_ne_zero (by rw [card_residue]; exact mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot)
  exact zetaRiemann.exists_weilNumbers h.1 _

theorem IsModelAt.hasPolynomial (h : IsModelAt d f v f₀) (weil : AreWeilNumbers d f₀ (IsLocalRing.residue _) A) {ℓ i r : ℕ} [Fact ℓ.Prime]
    {ρ : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin r) (PadicAlgCl ℓ)} (coh : IsCohomology f i ρ) (away : (ℓ : 𝓞 k) ∉ v.asIdeal) {P : ℤ[X]} (monic : P.Monic)
    (roots : P.aroots ℂ = A i) : HasPolynomial ρ v P := by
  obtain ⟨h₀, p, square⟩ := h
  refine fun 𝔓 max lies => ⟨fun σ => GoodReductionPurity.unramified (EtaleCohomologyTheory.weilCoh ℓ) h₀ square away coh max lies, fun σ frob => ?_⟩
  obtain ⟨P', monic', roots', eq⟩ :=
    GoodReductionPurity.exists_charpoly zetaRiemann (hasTheory ℓ) h₀ square coh (GoodReductionPurity.datum away max lies frob).1 weil
  rw [eq, eq_of_aroots_eq monic' monic (roots'.trans roots.symm)]

theorem IsModelAt.exists_polynomial (hf : IsVariety d f) (h : IsModelAt d f v f₀) (weil : AreWeilNumbers d f₀ (IsLocalRing.residue _) A) (i : ℕ) :
    ∃ P : ℤ[X], P.Monic ∧ P.aroots ℂ = A i := by
  have := isGalois k
  obtain ⟨h₀, p, square⟩ := h
  obtain ⟨ℓ, prime, away⟩ := exists_away v
  have : Fact ℓ.Prime := ⟨prime⟩
  obtain ⟨𝔓, σ, max, lies, frob⟩ := exists_frobenius CharactersWithLocalConditions.Qb v
  obtain ⟨r, ρ, coh⟩ := exists_isCohomology ℓ CharactersWithLocalConditions.Qb hf.sp i
  obtain ⟨P, monic, roots, -⟩ :=
    GoodReductionPurity.exists_charpoly zetaRiemann (hasTheory ℓ) h₀ square coh (GoodReductionPurity.datum away max lies frob).1 weil
  exact ⟨P, monic, roots⟩

theorem IsModelAt.dual (h : IsModelAt d f v f₀) (weil : AreWeilNumbers d f₀ (IsLocalRing.residue _) A) {i j : ℕ} (sum : i + j = 2 * d) :
    A j = (A i).map ((Ideal.absNorm v.asIdeal : ℂ) ^ d / ·) := by
  have := isGalois k
  obtain ⟨ℓ, prime, away⟩ := exists_away v
  have : Fact ℓ.Prime := ⟨prime⟩
  obtain ⟨𝔓, σ, max, lies, frob⟩ := exists_frobenius CharactersWithLocalConditions.Qb v
  obtain ⟨δ, card⟩ := GoodReductionPurity.datum away max lies frob
  obtain ⟨ι, -⟩ := IntegerCoefficientPolynomial.exists_extension (ℓ := ℓ) (F := ℚ) (by simp) (algebraMap ℚ ℂ)
  rw [← (etaleTheory ι).eq_weilNumbers zetaRiemann h.1 δ weil i, ← (etaleTheory ι).eq_weilNumbers zetaRiemann h.1 δ weil j, ← card]
  exact (etaleTheory ι).dual h.1 δ i j sum

variable (v) in
theorem exists_polynomials (hf : IsVariety d f) : ∃ P : ℕ → ℤ[X], (∀ i, (P i).Monic) ∧
    ∀ (Y : Scheme.{0}) (f₀ : Y ⟶ Spec (.of (Localization.AtPrime v.asIdeal))), IsModelAt d f v f₀ →
      AreWeilNumbers d f₀ (IsLocalRing.residue _) fun i => (P i).aroots ℂ := by
  by_cases good : HasGoodReduction d f v
  · have := isGalois k
    obtain ⟨Y₁, f₁, h₁⟩ := good
    obtain ⟨A₁, weil₁⟩ := h₁.exists_weilNumbers
    choose P monic roots using h₁.exists_polynomial hf weil₁
    refine ⟨P, monic, fun Y f₀ h => ?_⟩
    obtain ⟨A, weil⟩ := h.exists_weilNumbers
    obtain ⟨ℓ, prime, away⟩ := exists_away v
    have : Fact ℓ.Prime := ⟨prime⟩
    have same : (fun i => (P i).aroots ℂ) = A := funext fun i => by
      obtain ⟨r, ρ, coh⟩ := exists_isCohomology ℓ CharactersWithLocalConditions.Qb hf.sp i
      obtain ⟨P', monic', roots'⟩ := h.exists_polynomial hf weil i
      rw [(h₁.hasPolynomial weil₁ coh away (monic i) (roots i)).unique (h.hasPolynomial weil coh away monic' roots'), roots']
    rwa [same]
  · exact ⟨fun _ => 1, fun _ => monic_one, fun Y f₀ h => absurd ⟨Y, f₀, h⟩ good⟩

theorem exists_integralModel (hf : IsVariety d f) : ∃ (Y : Scheme.{0}) (n : ℕ) (e : Y ⟶ Space (𝓞 k) n), IsIntegralModel f e := by
  obtain ⟨hs, n, e, he, hf⟩ := hf
  obtain ⟨m, sq, -⟩ := Space.exists_isPullback (algebraMap (𝓞 k) k) n
  have pre := IsPreimmersion.of_isLocalization (nonZeroDivisors (𝓞 k)) (S := k)
  have flat : Flat (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 k) k))) :=
    Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat k (nonZeroDivisors (𝓞 k))))
  have : IsPreimmersion m := MorphismProperty.of_isPullback (P := @IsPreimmersion) sq.flip pre
  have : Flat m := MorphismProperty.of_isPullback (P := @Flat) sq.flip flat
  have : QuasiCompact m := MorphismProperty.of_isPullback (P := @QuasiCompact) sq.flip inferInstance
  have square := (GoodModelAlmostAllPrimes.isPullback_toImage e m).paste_vert sq
  rw [show e ≫ Space.π k n = f from hf] at square
  exact ⟨_, n, _, inferInstance, _, square⟩

theorem injective_toK : Function.Injective (LocalizedIntegers.toK v) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective v.asIdeal.primeCompl x
  have zero := congrArg (LocalizedIntegers.toK v) (IsLocalization.mk'_spec (Localization.AtPrime v.asIdeal) a b)
  rw [map_mul, hx, zero_mul, GoodReductionPurity.localRingToField_algebraMap] at zero
  obtain rfl : a = 0 := IsFractionRing.injective (𝓞 k) k (zero.symm.trans (map_zero _).symm)
  exact IsLocalization.mk'_zero b

theorem IsIntegralModel.eventually (hf : IsVariety d f) {n : ℕ} {e : Y ⟶ Space (𝓞 k) n} (h : IsIntegralModel f e) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 k) in cofinite, ∃ (Z : Scheme.{0}) (f₀ : Z ⟶ Spec (.of (Localization.AtPrime v.asIdeal))) (q : Z ⟶ Y),
      IsModelAt d f v f₀ ∧ IsPullback q f₀ (e ≫ Space.π (𝓞 k) n) (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 k) _))) := by
  obtain ⟨he, p₀, square⟩ := h
  have := hf.1
  have := Space.isProper (𝓞 k) n
  have : Smooth f := SmoothOfRelativeDimension.smooth d f
  obtain ⟨s, ne, smooth⟩ := exists_smooth_away (IsFractionRing.injective (𝓞 k) k) square
  have fin := Ideal.finite_factors (I := Ideal.span {s}) (by simpa using ne)
  filter_upwards [fin.compl_mem_cofinite] with w hw
  have notMem : s ∈ w.asIdeal.primeCompl := fun mem => hw (Ideal.dvd_span_singleton.mpr mem)
  obtain ⟨m', sq', -⟩ := Space.exists_isPullback (algebraMap (𝓞 k) (Localization.AtPrime w.asIdeal)) n
  have square' := (IsPullback.of_hasPullback e m').paste_vert sq'
  obtain ⟨p, hp⟩ := GoodModelAlmostAllPrimes.exists_factor (φ := LocalizedIntegers.toK w) (RingHom.ext (GoodReductionPurity.localRingToField_algebraMap w)) square' square
  obtain ⟨r, hr⟩ := GoodModelAlmostAllPrimes.exists_factor
    (IsLocalization.Away.lift_comp (S := Localization.Away s) s
      (IsLocalization.map_units (Localization.AtPrime w.asIdeal) (⟨s, notMem⟩ : w.asIdeal.primeCompl)))
    (IsPullback.of_hasPullback _ _) square'
  have := MorphismProperty.of_isPullback (P := @Smooth) hr smooth
  exact ⟨_, _, _, ⟨⟨smoothOfRelativeDimension_of_generic injective_toK hp, n, _, inferInstance, rfl⟩, p, hp⟩, square'⟩

theorem exists_residue {K : Type} [Field K] {φ : 𝓞 k →+* K} (ker : RingHom.ker φ = v.asIdeal) :
    ∃ e : IsLocalRing.ResidueField (Localization.AtPrime v.asIdeal) →+* K,
      (e.comp (IsLocalRing.residue _)).comp (algebraMap (𝓞 k) _) = φ := by
  have := v.isMaximal
  let e : 𝓞 k ⧸ v.asIdeal ≃+* IsLocalRing.ResidueField (Localization.AtPrime v.asIdeal) :=
    IsLocalization.AtPrime.equivQuotMaximalIdeal v.asIdeal (Localization.AtPrime v.asIdeal)
  refine ⟨(Ideal.Quotient.lift v.asIdeal φ fun a ha => ker.ge ha).comp e.symm.toRingHom, RingHom.ext fun a => ?_⟩
  have h1 : e.symm (IsLocalRing.residue _ (algebraMap (𝓞 k) (Localization.AtPrime v.asIdeal) a)) = Ideal.Quotient.mk _ a :=
    e.symm_apply_eq.2 rfl
  exact congrArg (Ideal.Quotient.lift v.asIdeal φ fun a ha => ker.ge ha) h1

theorem weilConjectures : WeilConjectures := by
  intro k _ X f d hf
  have := isGalois k
  have := infinite_places k
  choose P monic weil using fun v : HeightOneSpectrum (𝓞 k) => exists_polynomials v hf
  choose b H hH using exists_isCohomology 2 CharactersWithLocalConditions.Qb hf.sp
  obtain ⟨Y₀, n₀, e₀, h₀⟩ := exists_integralModel hf
  have good : ∀ᶠ v in cofinite, HasGoodReduction d f v := (h₀.eventually hf).mono fun v ⟨Z, f₀, _, h, _⟩ => ⟨Z, f₀, h⟩
  have has (ℓ : ℕ) [Fact ℓ.Prime] (i r : ℕ) (ρ : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin r) (PadicAlgCl ℓ)) (coh : IsCohomology f i ρ) (v)
      (hv : HasGoodReduction d f v) (away : (ℓ : 𝓞 k) ∉ v.asIdeal) : HasPolynomial ρ v (P v i) := by
    obtain ⟨Y, f₀, h⟩ := hv
    exact h.hasPolynomial (weil v Y f₀ h) coh away (monic v i) rfl
  have rank (ℓ : ℕ) [prime : Fact ℓ.Prime] (i r : ℕ) (ρ : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin r) (PadicAlgCl ℓ)) (coh : IsCohomology f i ρ) : r = b i := by
    obtain ⟨v, hv, away, away'⟩ :=
      (good.and ((GoodReductionPurity.eventually_away k prime.out.ne_zero).and (GoodReductionPurity.eventually_away k two_ne_zero))).exists
    exact ((has ℓ i r ρ coh v hv away).natDegree (monic v i)).symm.trans ((has 2 i _ _ (hH i) v hv away').natDegree (monic v i))
  have degree (i v) (hv : HasGoodReduction d f v) : (P v i).natDegree = b i := by
    obtain ⟨ℓ, prime, away⟩ := exists_away v
    have : Fact ℓ.Prime := ⟨prime⟩
    obtain ⟨r, ρ, coh⟩ := exists_isCohomology ℓ CharactersWithLocalConditions.Qb hf.sp i
    exact ((has ℓ i r ρ coh v hv away).natDegree (monic v i)).trans (rank ℓ i r ρ coh)
  refine ⟨b, fun i v => P v i, good, fun ℓ _ i => ?_, fun ℓ _ i r ρ coh => ⟨rank ℓ i r ρ coh, coh.continuous hf.sp, has ℓ i r ρ coh⟩,
    fun i lt => ?_, fun i v hv => ⟨monic v i, degree i v hv⟩, fun i v ⟨Y, f₀, h⟩ α mem => ?_, fun i j v ⟨Y, f₀, h⟩ sum => h.dual (weil v Y f₀ h) sum,
    fun v Y f₀ h => (weil v Y f₀ h).counts, ⟨Y₀, n₀, e₀, h₀⟩, fun Y n e h => ?_⟩
  · obtain ⟨r, ρ, coh⟩ := exists_isCohomology ℓ CharactersWithLocalConditions.Qb hf.sp i
    obtain rfl := rank ℓ i r ρ coh
    exact ⟨ρ, coh⟩
  · obtain ⟨v, Y, f₀, h⟩ := good.exists
    rw [← degree i v ⟨Y, f₀, h⟩, ← IsAlgClosed.card_aroots_eq_natDegree (B := ℂ), (weil v Y f₀ h).above i lt, Multiset.card_zero]
  · rw [(weil v Y f₀ h).norm i α mem, card_residue, GoodReductionPurity.sqrt_pow]
  · filter_upwards [h.eventually hf] with v ⟨Z, f₀, q, model, square⟩ K _ φ m ker card
    obtain ⟨e', rfl⟩ := exists_residue ker
    have count := (weil v Z f₀ model).counts m K e' (by rw [card, card_residue])
    rw [card_points_baseChange square] at count
    refine ⟨count, fun ℓ _ G away coh 𝔓 σ max lies frob => ?_⟩
    obtain ⟨ι⟩ := nonempty_embedding ℓ
    refine ι.injective ?_
    rw [map_natCast, count, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, map_neg, map_one, map_pow, Units.val_pow_eq_pow_val,
      map_trace_pow ι ((has ℓ i _ _ (coh i) v ⟨Z, f₀, model⟩ away 𝔓 max lies).2 σ frob)]

end MainClauses.ArithmeticGeometry.Etale
