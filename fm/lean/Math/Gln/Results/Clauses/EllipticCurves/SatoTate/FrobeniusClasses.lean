import Gln.Results.Clauses.EllipticCurves.SatoTate.ArithmeticSteps
import Gln.Results.Clauses.EllipticCurves.ComplexMultiplication.DefinitionFieldSteps
import Gln.Results.Clauses.GaloisRepresentations.SatoTateLaw.Eigenvalues
import Gln.Results.Clauses.GaloisRepresentations.SatoTateLaw.UnitaryPart
import Gln.Results.Clauses.GaloisRepresentations.SatoTateLaw.PureRepresentations
import Gln.Reciprocity.FontaineMazur.EllipticCurves.Purity

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain MeasureTheory Filter Polynomial Matrix FontaineMazurTheory.SatoTate FontaineMazurTheory.Elliptic

namespace MainClauses.ArithmeticGeometry.Law

variable {K : Type} [Field K] [NumberField K] {W : WeierstrassCurve K} [W.IsElliptic] {ℓ : ℕ} [Fact ℓ.Prime]
  {ρ : Gal(AlgebraicClosure K/K) →* Matrix (Fin 2) (Fin 2) ℤ_[ℓ]} {v : HeightOneSpectrum (𝓞 K)}

theorem sqrt_pos (v : HeightOneSpectrum (𝓞 K)) : 0 < √(Ideal.absNorm v.asIdeal : ℝ) :=
  Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero fun e => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 e)))

theorem range_trace (v : HeightOneSpectrum (𝓞 K)) : normalisedTrace W v ∈ Set.Icc (-1 : ℝ) 1 := by
  have p := sqrt_pos v
  refine abs_le.1 ?_
  rw [normalisedTrace, abs_div, div_le_one (by positivity), ← sq_le_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have : ((traceAt W v : ℝ)) ^ 2 ≤ 4 * Ideal.absNorm v.asIdeal := by exact_mod_cast traceAt_sq_le W v
  linarith

omit [W.IsElliptic] in
theorem map_good {L : Type} [Field L] (j : ℚ →+* L) (good : IsGood W v) :
    (polynomial W v).map j = X ^ 2 - C (traceAt W v : L) * X + C (Ideal.absNorm v.asIdeal : L) := by
  rw [map_polynomial, good.reverse]
  simp

theorem frobenius (h : IsTateRep W ρ) (good : IsGood W v ∧ (ℓ : 𝓞 K) ∉ v.asIdeal) {φ} (fr : IsFrobenius v φ) :
    (cohomology ρ φ).val.charpoly = (polynomial W v).map (algebraMap ℚ _) ∧ (cohomology ρ φ).val.trace = traceAt W v ∧
      (cohomology ρ φ).val.det = Ideal.absNorm v.asIdeal := by
  obtain ⟨𝔓, max, lies, acts⟩ := fr
  have e := (h.polynomials (algebraMap ℚ _) good 𝔓 max lies).2 _ acts
  rw [inv_inv] at e
  refine ⟨e, ?_⟩
  rw [map_good _ good.1, charpoly_fin_two] at e
  have a := congrArg (coeff · 1) e
  have b := congrArg (coeff · 0) e
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_C, coeff_X_pow, coeff_X] at a b
  exact ⟨by simpa using a, by simpa using b⟩

theorem law (pure : FontaineMazurTheory.SatoTateForPureRepresentations) (h : IsTateRep W ρ) (ι : PadicAlgCl ℓ →+* ℂ) : Law ι (cohomology ρ) := by
  obtain ⟨S, hS⟩ := exists_bad ℓ W
  exact pure K ℚ ℓ (algebraMap ℚ _) ι 1 2 _ S (polynomial W) h.continuous_cohomology (fun v m => h.polynomials _ ((hS v).1 m))
    (fun v _ => isIntegral_polynomial W v) fun v m => ((hS v).1 m).1.pure

theorem classes (h : IsTateRep W ρ) {ι : PadicAlgCl ℓ →+* ℂ} {G : Subgroup (GL (Fin 2) ℂ)} {x : HeightOneSpectrum (𝓞 K) → G}
    (hx : AreFrobeniusClasses ι (cohomology ρ) x) (good : IsGood W v ∧ (ℓ : 𝓞 K) ∉ v.asIdeal) : (x v).val.val.trace / 2 = normalisedTrace W v ∧ (x v).val.val.det = 1 := by
  have := FontaineMazurTheory.DeRham.Kummer.isGalois_rat K (AlgebraicClosure K)
  have fr := isFrobenius_frob (AlgebraicClosure K) v
  obtain ⟨e, t, d⟩ := frobenius h good fr
  obtain ⟨g, -, part⟩ := (hx v good.2 (fun 𝔓 max lies => (h.polynomials (algebraMap ℚ _) good 𝔓 max lies).1) _ fr (x v)).2 (IsConj.refl _)
  have r := SatoTateMaximalCompact.Unitary.roots_part SatoTateMaximalCompact.st_part ((SatoTateMaximalCompact.isUnitaryPart_iff _ _).1 part)
  rw [SatoTateMaximalCompact.Unitary.charpoly_conj] at r
  replace t : ((cohomology ρ (frob _ v)).val.map ι).trace = traceAt W v := by rw [← AddMonoidHom.map_trace, t, map_intCast]
  replace d : ((cohomology ρ (frob _ v)).val.map ι).det = Ideal.absNorm v.asIdeal := by rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, d, map_natCast]
  have n : ∀ α ∈ ((cohomology ρ (frob _ v)).val.map ι).charpoly.roots, α / ‖α‖ = α * ((√(Ideal.absNorm v.asIdeal : ℝ))⁻¹ : ℝ) := fun α m => by
    rw [charpoly_map, e, Polynomial.map_map] at m
    rw [good.1.pure _ α m, Real.sqrt_eq_rpow, Nat.cast_one, div_eq_mul_inv, Complex.ofReal_inv]
  generalize (cohomology ρ (frob _ v)).val.map ι = M at r t d n
  rw [Multiset.map_congr rfl n] at r
  have p := (sqrt_pos v).ne'
  have card : M.charpoly.roots.card = 2 := by
    rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, charpoly_natDegree_eq_dim, Fintype.card_fin]
  constructor
  · rw [trace_eq_sum_roots_charpoly, r, Multiset.sum_map_mul_right, Multiset.map_id', ← trace_eq_sum_roots_charpoly, t, normalisedTrace]
    generalize √(Ideal.absNorm v.asIdeal : ℝ) = u
    push_cast
    ring
  · rw [det_eq_prod_roots_charpoly, r, Multiset.prod_map_mul, Multiset.map_id', ← det_eq_prod_roots_charpoly, d, Multiset.map_const', Multiset.prod_replicate, card,
      ← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← Complex.ofReal_natCast, ← Complex.ofReal_mul, mul_inv_cancel₀ fun z => p (by rw [z, Real.sqrt_zero]), Complex.ofReal_one]

theorem haar {G : Subgroup (GL (Fin 2) ℂ)} (c : IsCompact (G : Set (GL (Fin 2) ℂ))) {x : HeightOneSpectrum (𝓞 K) → G} (equi : IsEquidistributed x)
    {y : HeightOneSpectrum (𝓞 K) → ℝ} (hy : ∀ᶠ v in cofinite, (x v).val.val.trace.re / 2 = y v ∧ (x v).val.val.det = 1) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (mean : ∀ f : ℝ → ℂ, Continuous f → HasNaturalMean (fun v => f (y v)) (∫ t, f t ∂μ)) : (∀ k ∈ G, k.val.det = 1) ∧
      ∀ [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [ν.IsHaarMeasure] [IsProbabilityMeasure ν], ν.map (fun k => k.val.val.trace.re / 2) = μ := by
  have : CompactSpace G := isCompact_iff_compactSpace.1 c
  have cont : Continuous fun k : G => k.val.val := Units.continuous_val.comp continuous_subtype_val
  have tr : Continuous fun k : G => k.val.val.trace.re / 2 := (Complex.continuous_re.comp cont.matrix_trace).div_const _
  constructor
  · let _ := borel G
    have : BorelSpace G := ⟨rfl⟩
    obtain ⟨ν, _, _, m⟩ := equi
    have d : Continuous fun k : G => ‖k.val.val.det - 1‖ := (cont.matrix_det.sub continuous_const).norm
    have a := (m (fun k => (‖k.val.val.det - 1‖ : ℝ)) (Complex.continuous_ofReal.comp d) fun g k => by
      rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul, Units.val_mul, det_units_conj]).congr
      (b := fun _ => 0) (hy.mono fun v e => by simp [e.2])
    have z := tendsto_nhds_unique a (HasNaturalMean.const (F := K) 0)
    rw [integral_complex_ofReal, Complex.ofReal_eq_zero, integral_eq_zero_iff_of_nonneg (fun _ => norm_nonneg _) (d.integrable_of_hasCompactSupport (.of_compactSpace _)),
      d.ae_eq_iff_eq ν continuous_zero] at z
    exact fun k m => sub_eq_zero.1 (norm_eq_zero.1 (congrFun z ⟨k, m⟩))
  · intro M B ν _ _
    obtain rfl : M = borel G := B.measurable_eq
    let _ := borel G
    obtain ⟨ν', _, _, m⟩ := equi
    obtain rfl : ν = ν' := Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
    have a := (m (fun k => (f (k.val.val.trace.re / 2) : ℝ)) (Complex.continuous_ofReal.comp (f.continuous.comp tr)) fun g k => by
      rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul, Units.val_mul, trace_units_conj]).congr
      (b := fun v => (f (y v) : ℝ)) (hy.mono fun v e => by rw [e.1])
    have z := tendsto_nhds_unique a (mean (fun t => (f t : ℝ)) (Complex.continuous_ofReal.comp f.continuous))
    rw [integral_map tr.measurable.aemeasurable f.continuous.aestronglyMeasurable]
    rw [integral_complex_ofReal, integral_complex_ofReal] at z
    exact_mod_cast z

theorem commute_of {Z A B : Matrix (Fin 2) (Fin 2) ℂ} (t : Z.trace = 0) (d : Z.det ≠ 0) (a : A * Z = Z * A) (b : B * Z = Z * B) : A * B = B * A := by
  rw [trace_fin_two] at t
  rw [det_fin_two] at d
  have a0 := congrFun (congrFun a 0) 0
  have a1 := congrFun (congrFun a 0) 1
  have a2 := congrFun (congrFun a 1) 0
  have b0 := congrFun (congrFun b 0) 0
  have b1 := congrFun (congrFun b 0) 1
  have b2 := congrFun (congrFun b 1) 0
  simp only [mul_apply, Fin.sum_univ_two] at a0 a1 a2 b0 b1 b2
  ext i j
  apply mul_left_cancel₀ d
  fin_cases i <;> fin_cases j <;> simp only [mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one] <;> grind

omit [NumberField K] in
theorem commutative {Y : Matrix (Fin 2) (Fin 2) ℤ_[ℓ]} (t : Y.trace = 0) (d : Y.det ≠ 0) (h : ∀ g, ρ g * Y = Y * ρ g) (ι : PadicAlgCl ℓ →+* ℂ) :
    ∀ a ∈ algebraicGroup ι (cohomology ρ), ∀ b ∈ algebraicGroup ι (cohomology ρ), a * b = b * a := by
  let j := ι.comp (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ))
  have c : ∀ a ∈ algebraicGroup ι (cohomology ρ), a.val * (j.mapMatrix Y)ᵀ = (j.mapMatrix Y)ᵀ * a.val := fun a m => by
    ext i k
    have ev (M : Matrix (Fin 2) (Fin 2) ℂ) (u : ℂ) : MvPolynomial.eval (coordinates M u) (∑ l, MvPolynomial.X (some (i, l)) * MvPolynomial.C ((j.mapMatrix Y)ᵀ l k) -
        ∑ l, MvPolynomial.C ((j.mapMatrix Y)ᵀ i l) * MvPolynomial.X (some (l, k))) = (M * (j.mapMatrix Y)ᵀ) i k - ((j.mapMatrix Y)ᵀ * M) i k := by
      simp only [map_sub, map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, coordinates, mul_apply]
    refine sub_eq_zero.1 ((ev _ 1).symm.trans (m _ fun σ => (ev _ _).trans ?_))
    have : (cohomology ρ σ).val.map ι = (j.mapMatrix (ρ σ⁻¹))ᵀ := rfl
    rw [this, ← transpose_mul, ← transpose_mul, ← map_mul, ← map_mul, h, sub_self]
  refine fun a ha b hb => Units.ext (commute_of ?_ ?_ (c a ha) (c b hb))
  · rw [trace_transpose, RingHom.mapMatrix_apply, ← AddMonoidHom.map_trace, t, map_zero]
  · rw [det_transpose, ← RingHom.map_det]
    exact fun e => d (FaithfulSMul.algebraMap_injective ℤ_[ℓ] (PadicAlgCl ℓ) (ι.injective (e.trans (map_zero j).symm)))

theorem not_commutative : ∃ a ∈ NormaliserU1, ∃ b ∈ NormaliserU1, a * b ≠ b * a := by
  refine ⟨.mkOfDetNeZero !![Complex.I, 0; 0, -Complex.I] (by simp), ⟨?_, .inl ?_⟩, .mkOfDetNeZero !![0, -1; 1, 0] (by simp), ⟨?_, .inr ?_⟩, fun e => ?_⟩
  · refine mem_specialUnitaryGroup_iff.2 ⟨mem_unitaryGroup_iff.2 ?_, by simp⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply]
  · intro i j ne
    fin_cases i <;> fin_cases j <;> simp at ne ⊢
  · refine mem_specialUnitaryGroup_iff.2 ⟨mem_unitaryGroup_iff.2 ?_, by simp⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply]
  · ext i
    fin_cases i <;> simp
  · have := congrArg (fun g : GL (Fin 2) ℂ => (g.val 0 1).im) e
    simp at this
    norm_num at this

theorem supersingular (h : IsTateRep W ρ) (good : IsGood W v ∧ (ℓ : 𝓞 K) ∉ v.asIdeal) {φ} (fr : IsFrobenius v φ) {Y : Matrix (Fin 2) (Fin 2) ℤ_[ℓ]} (d : Y.det ≠ 0)
    (anti : ρ φ⁻¹ * Y = -(Y * ρ φ⁻¹)) : normalisedTrace W v = 0 := by
  have a := congrArg (fun M => (M * Y.adjugate).trace) anti
  simp only [neg_mul, trace_neg] at a
  rw [trace_mul_cycle Y, mul_assoc, mul_adjugate, adjugate_mul] at a
  simp only [mul_smul_comm, smul_mul_assoc, mul_one, one_mul, trace_smul, smul_eq_mul] at a
  have z : (ρ φ⁻¹).trace = 0 := mul_left_cancel₀ (mul_ne_zero two_ne_zero d) (by linear_combination a)
  have t := (frobenius h good fr).2.1
  rw [cohomology_apply, trace_transpose, ← AddMonoidHom.map_trace, z, map_zero, eq_comm, Int.cast_eq_zero] at t
  simp [normalisedTrace, t]

end MainClauses.ArithmeticGeometry.Law
