import Gln.Reciprocity.FontaineMazur.Automorphy.EllipticTwists.Forms
import Gln.Reciprocity.FontaineMazur.Automorphy.EllipticTwists.FiniteField
import Gln.Reciprocity.FontaineMazur.EllipticCurves.Purity

noncomputable section

open NumberField Filter
open scoped ComplexConjugate

namespace FontaineMazurTheory.Automorphy.EllipticTwists

open Completion Completion.Descent Character Character.Euler

variable {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve (𝓞 F)} {v : Place F}

omit [NumberField F] in
theorem reduction_Δ_eq_zero : (reduction W v).Δ = 0 ↔ W.Δ ∈ v.asIdeal := by
  rw [reduction, WeierstrassCurve.map_Δ, Ideal.Quotient.eq_zero_iff_mem]

omit [NumberField F] in
theorem ne_zero_of_reduction (h : (reduction W v).Δ ≠ 0) : W.Δ ≠ 0 := fun zero => h (reduction_Δ_eq_zero.2 (zero ▸ zero_mem _))

theorem notMem_badPrimes (ne : W.Δ ≠ 0) {p : ℕ} : p ∉ badPrimes W ↔ ∀ v : Place F, v.residueChar = p → (reduction W v).Δ ≠ 0 := by
  have nonzero : Ideal.span {W.Δ} ≠ ⊥ := by simpa using ne
  simp only [badPrimes, Nat.mem_primeFactors_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 nonzero), Ne, reduction_Δ_eq_zero]
  refine ⟨fun no v eq mem => no (eq ▸ ⟨v.residueChar_prime, (natCast_mem_iff v _).1 ?_⟩), fun all ⟨hp, dvd⟩ => ?_⟩
  · exact (Ideal.span_singleton_le_iff_mem _).2 mem (Ideal.absNorm_mem _)
  obtain ⟨𝔭, max, under, dvd⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp _ dvd
  refine all ⟨𝔭, max.isPrime, ne_zero_of_dvd_ne_zero nonzero dvd⟩ ((IsDedekindDomain.HeightOneSpectrum.residueChar_eq_iff _ hp).2 ?_)
    (Ideal.dvd_span_singleton.1 dvd)
  simpa using under.ge (Ideal.mem_span_singleton_self _)

theorem eventually_reduction_Δ_ne_zero (ne : W.Δ ≠ 0) : ∀ᶠ v in cofinite, (reduction W v).Δ ≠ 0 :=
  (tendsto_residueChar.eventually (badPrimes W).eventually_cofinite_notMem).mono fun v good => (notMem_badPrimes ne).1 good v rfl

private theorem two_ne_zero_of_odd (odd : v.residueChar ≠ 2) : (2 : 𝓞 F ⧸ v.asIdeal) ≠ 0 := fun zero =>
  odd ((v.residueChar_eq_iff Nat.prime_two).2 (Ideal.Quotient.eq_zero_iff_mem.1 zero))

theorem exists_reduction_ne (v : Place F) (odd : v.residueChar ≠ 2) {n : ℕ} (hn : 0 < n) (c : ℂ) :
    ∃ V : WeierstrassCurve (𝓞 F ⧸ v.asIdeal), V.Δ ≠ 0 ∧ ((parameters V).map (· ^ n)).sum ≠ c :=
  exists_sum_pow_ne _ (two_ne_zero_of_odd odd) hn c

theorem exists_reduction_eq (T : Finset (Place F)) (V : ∀ v : Place F, WeierstrassCurve (𝓞 F ⧸ v.asIdeal)) :
    ∃ W : WeierstrassCurve (𝓞 F), W.Δ ≠ 0 ∧ ∀ v ∈ T, reduction W v = V v := by
  classical
  obtain ⟨u, out, odd⟩ := exists_place (T.eventually_cofinite_notMem.and (tendsto_residueChar.eventually (eventually_cofinite_ne 2)))
  obtain ⟨U, smooth, -⟩ := exists_reduction_ne u odd one_pos 0
  have lift (x : ∀ v : Place F, 𝓞 F ⧸ v.asIdeal) : ∃ a : 𝓞 F, ∀ v ∈ insert u T, Ideal.Quotient.mk _ a = x v :=
    (Ideal.pi_quotient_surjective (I := fun v : ↥(insert u T) => v.1.asIdeal)
      (fun v w ne => Ideal.isCoprime_of_isMaximal fun eq => ne (Subtype.ext (IsDedekindDomain.HeightOneSpectrum.ext eq))) fun v => x v).imp
      fun a h v mem => h ⟨v, mem⟩
  choose a ha using lift
  have curve (V : ∀ v : Place F, WeierstrassCurve (𝓞 F ⧸ v.asIdeal)) : ∃ W, ∀ v ∈ insert u T, reduction W v = V v :=
    ⟨⟨a fun v => (V v).a₁, a fun v => (V v).a₂, a fun v => (V v).a₃, a fun v => (V v).a₄, a fun v => (V v).a₆⟩,
      fun v mem => by ext <;> exact ha _ v mem⟩
  obtain ⟨W, eq⟩ := curve (Function.update V u U)
  exact ⟨W, ne_zero_of_reduction (v := u) (by rwa [eq u (Finset.mem_insert_self ..), Function.update_self]),
    fun v mem => by rw [eq v (Finset.mem_insert_of_mem mem), Function.update_of_ne (ne_of_mem_of_not_mem mem out)]⟩

theorem isElliptic_baseChange (ne : W.Δ ≠ 0) : (W.baseChange F).IsElliptic := ⟨by simpa [WeierstrassCurve.baseChange] using ne⟩

theorem isGood_of_reduction (h : (reduction W v).Δ ≠ 0) :
    Elliptic.IsGood (W.baseChange F) v ∧ Elliptic.traceAt (W.baseChange F) v = frobeniusTrace (reduction W v) := by
  refine (Elliptic.isGood_of_notMem (mt reduction_Δ_eq_zero.2 h)).imp_right fun eq => ?_
  have : (reduction W v).IsElliptic := ⟨let _ := Ideal.Quotient.field v.asIdeal; h.isUnit⟩
  have count := (Nat.card_congr (reduction W v).toAffine.pointEquiv).trans Finite.card_option
  rw [eq, ← reduction, count, Nat.cast_succ, add_sub_add_right_eq_sub]
  rfl

theorem curveTrace_eq_traceAt (h : (reduction W v).Δ ≠ 0) : curveTrace W v = Elliptic.traceAt (W.baseChange F) v / √(Ideal.absNorm v.asIdeal) := by
  rw [(isGood_of_reduction h).2]
  rfl

theorem abs_curveTrace_le (h : (reduction W v).Δ ≠ 0) : |curveTrace W v| ≤ 2 := by
  have := isElliptic_baseChange (ne_zero_of_reduction h)
  refine abs_le_of_sq_le_sq ?_ zero_le_two
  rw [curveTrace_eq_traceAt h, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact div_le_of_le_mul₀ (Nat.cast_nonneg _) (by norm_num) (mod_cast Elliptic.traceAt_sq_le (W.baseChange F) v)

theorem norm_curveSystem (h : (reduction W v).Δ ≠ 0) : ∀ z ∈ curveSystem W v, ‖z‖ = 1 := by
  intro z mem
  obtain ⟨low, high⟩ := abs_le.1 (abs_curveTrace_le h)
  have root : z ^ 2 - curveTrace W v * z + 1 = 0 := by simpa [curveTrace] using Polynomial.isRoot_of_mem_roots mem
  obtain ⟨θ, angle⟩ : ∃ θ, curveTrace W v = 2 * Real.cos θ :=
    ⟨Real.arccos (curveTrace W v / 2), by rw [Real.cos_arccos (by linarith) (by linarith)]; ring⟩
  have one : Complex.exp (θ * .I) * Complex.exp (-θ * .I) = 1 := by simp [← Complex.exp_add]
  have zero : (z - Complex.exp (θ * .I)) * (z - Complex.exp (-θ * .I)) = 0 := by
    rw [angle] at root
    push_cast at root
    linear_combination root + one + z * Complex.two_cos θ
  rcases mul_eq_zero.1 zero with eq | eq <;> simp [sub_eq_zero.1 eq, Complex.norm_exp]

theorem eventually_abs_curveTrace_le (ne : W.Δ ≠ 0) : ∀ᶠ v in cofinite, |curveTrace W v| ≤ 2 :=
  (eventually_reduction_Δ_ne_zero ne).mono fun _ => abs_curveTrace_le

omit [NumberField F] in
theorem traces_curveSystem (W : WeierstrassCurve (𝓞 F)) (v : Place F) : traces (curveSystem W) v = curveTrace W v := sum_parameters _

open Polynomial in
theorem good_of_isGood {W : WeierstrassCurve F} (h : Elliptic.IsGood W v) : TotallyRealModularity.Good W v ∧ TotallyRealModularity.a W v = Elliptic.traceAt W v := by
  have good : TotallyRealModularity.Good W v := by
    by_contra no
    have top := congrArg (coeff · 2) h.symm
    simp only [coeff_add, coeff_sub, coeff_C_mul] at top
    rw [Elliptic.factor, WeierstrassCurve.localPolynomial, if_neg (by exact no)] at top
    refine (NumberField.HeightOneSpectrum.one_lt_absNorm v).ne_bot ?_
    split_ifs at top <;> simpa [coeff_X] using top
  refine ⟨good, ?_⟩
  rw [Elliptic.traceAt, Elliptic.factor, WeierstrassCurve.localPolynomial, if_pos (by exact good), Elliptic.card_residueField_completion,
    coeff_add, coeff_sub, coeff_C_mul, coeff_C_mul]
  simp [coeff_one, TotallyRealModularity.a, TotallyRealModularity.q]

theorem isAutomorphic_curveSystem (modular : EllipticCurvesAreModular F) (ne : W.Δ ≠ 0) : IsAutomorphic (badPrimes W) (curveSystem W) := by
  have := isElliptic_baseChange ne
  obtain ⟨π, unitary, sat⟩ := modular (W.baseChange F)
  refine .isAutomorphic_of_isobaric unitary fun v out => ?_
  have h := (notMem_badPrimes ne).1 out v rfl
  obtain ⟨good, eq⟩ := good_of_isGood (isGood_of_reduction h).1
  refine ⟨?_, Multiset.card_pos.1 (two_pos.trans_eq (card_parameters _).symm), norm_curveSystem h⟩
  rw [curveSystem, parameters, ← curveTrace, curveTrace_eq_traceAt h, ← eq, Complex.ofReal_div]
  exact sat v good

end FontaineMazurTheory.Automorphy.EllipticTwists
