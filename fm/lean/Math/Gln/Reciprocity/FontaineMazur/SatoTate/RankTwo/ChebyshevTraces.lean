import Gln.Reciprocity.FontaineMazur.SatoTate.RankTwo.Intervals
import Gln.Reciprocity.FontaineMazur.SatoTate.RankTwo.SymmetricPowers
import Gln.Reciprocity.FontaineMazur.SatoTate.Arithmetic

noncomputable section

open NumberField IsDedekindDomain Polynomial Filter
open FontaineMazurTheory.Character (IsTrace IsSummand eigenvalues eigenvalues_eq isTrace_monoidHom)

namespace FontaineMazurTheory.SatoTate.RankTwo

section Group

variable {k G : Type} [Field k] [CharZero k] [Group G] (μ : G →* Matrix (Fin 2) (Fin 2) k)

theorem eigenvalues_hom (χ : G →* k) (g : G) : eigenvalues χ g = {χ g} := eigenvalues_eq (by simp)

theorem eigenvalues_matrix [IsAlgClosed k] (g : G) : eigenvalues (fun g => (μ g).trace) g = (μ g).charpoly.roots :=
  eigenvalues_eq fun i => by rw [map_pow, Character.Linear.trace_pow]

structure IsRecurrent (s : ℕ → G → k) : Prop where
  isTrace : ∀ n, IsTrace ⊤ (s n)
  one : s 1 = fun g => (μ g).trace
  add_two : ∀ n g, s (n + 2) g = (μ g).trace * s (n + 1) g - (μ g).det * s n g

theorem isRecurrent_symmetric : IsRecurrent μ fun n g => (symmetric n (μ g)).trace :=
  ⟨fun n => isTrace_matrix ((symmetricHom n).comp μ), by simp, fun _ _ => trace_symmetric_add_two ..⟩

theorem isTrace_det : IsTrace ⊤ fun g => (μ g).det := isTrace_monoidHom (Matrix.detMonoidHom.comp μ)

end Group

variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [CharZero Ω] [Algebra F Ω] {ℓ w n : ℕ} [Fact ℓ.Prime]
  {ι : PadicAlgCl ℓ →+* ℂ} {μ μ' : Gal(Ω/F) →* Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)} {t : HeightOneSpectrum (𝓞 F) → ℝ}
  {τ : Gal(Ω/F) → PadicAlgCl ℓ} {s : ℕ → Gal(Ω/F) → PadicAlgCl ℓ}

def scale (w : ℕ) (𝔭 : HeightOneSpectrum (𝓞 F)) : ℂ := (√(Ideal.absNorm 𝔭.asIdeal) : ℝ) ^ w

theorem one_lt_sqrt (𝔭 : HeightOneSpectrum (𝓞 F)) : 1 < √(Ideal.absNorm 𝔭.asIdeal) :=
  Real.lt_sqrt_of_sq_lt (mod_cast Nat.one_lt_iff_ne_zero_and_ne_one.2
    ⟨mt Ideal.absNorm_eq_zero_iff.1 𝔭.ne_bot, mt Ideal.absNorm_eq_one_iff.1 𝔭.isPrime.ne_top⟩)

@[simp] theorem scale_ne_zero (w : ℕ) (𝔭 : HeightOneSpectrum (𝓞 F)) : scale w 𝔭 ≠ 0 :=
  pow_ne_zero _ (Complex.ofReal_ne_zero.2 (one_pos.trans (one_lt_sqrt 𝔭)).ne')

theorem scale_mul (n w : ℕ) (𝔭 : HeightOneSpectrum (𝓞 F)) : scale (n * w) 𝔭 = scale w 𝔭 ^ n := pow_mul' ..

theorem norm_scale (w : ℕ) (𝔭 : HeightOneSpectrum (𝓞 F)) : ‖scale w 𝔭‖ = √(Ideal.absNorm 𝔭.asIdeal) ^ w := by
  rw [scale, norm_pow, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]

theorem frobeniusTrace_eq_iff {𝔭 : HeightOneSpectrum (𝓞 F)} {z : ℂ} :
    frobeniusTrace ι w τ 𝔭 = z ↔ ι (τ (frob Ω 𝔭)) = z * scale w 𝔭 := div_eq_iff (scale_ne_zero w 𝔭)

variable (w ι μ t) in
structure HasTraces : Prop where
  arithmetic : IsArithmeticTrace w fun g => (μ g).trace
  eq : ∀ᶠ 𝔭 in cofinite, ι (μ (frob Ω 𝔭)).trace = t 𝔭 * scale w 𝔭 ∧ ι (μ (frob Ω 𝔭)).det = scale w 𝔭 ^ 2
  rational : ∃ E : IntermediateField ℚ ℂ, FiniteDimensional ℚ E ∧ ∀ᶠ 𝔭 in cofinite, t 𝔭 * scale w 𝔭 ∈ E

theorem HasTraces.congr (h : HasTraces w ι μ t) (trace : ∀ g, (μ' g).trace = (μ g).trace) (det : ∀ g, (μ' g).det = (μ g).det) :
    HasTraces w ι μ' t :=
  ⟨by simpa only [trace] using h.arithmetic, by simpa only [trace, det] using h.eq, h.rational⟩

theorem _root_.FontaineMazurTheory.SatoTate.HasNormalisedTraces.exists_hasTraces {ρ : Gal(AlgebraicClosure F/F) →* GL (Fin 2) (PadicAlgCl ℓ)}
    (h : HasNormalisedTraces w ρ t) : ∃ ι, HasTraces w ι ((Units.coeHom _).comp ρ) t := by
  obtain ⟨E, _, _, j, e, S, P, hρ, polynomials, integral, pure, eq⟩ := h
  obtain ⟨ι, comp⟩ := Character.exists_complexEmbedding j e
  have coeff {𝔭} (good : 𝔭 ∉ S) : e (-(P 𝔭).coeff 1) = t 𝔭 * scale w 𝔭 ∧ e ((P 𝔭).coeff 0) = scale w 𝔭 ^ 2 := by
    rw [map_neg, ← coeff_map, ← coeff_map, eq 𝔭 good, ← scale_mul]
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_C, scale, Character.sqrt_pow_two_mul]
    simp
  refine ⟨ι, isArithmeticTrace_of_polynomials hρ polynomials integral pure, S.eventually_cofinite_notMem.mono fun 𝔭 good => ?_,
    e.toRatAlgHom.fieldRange, (AlgEquiv.ofInjectiveField e.toRatAlgHom).toLinearEquiv.finiteDimensional,
    S.eventually_cofinite_notMem.mono fun 𝔭 good => ⟨_, (coeff good).1⟩⟩
  obtain ⟨𝔓, max, lies, acts⟩ := isFrobenius_frob (AlgebraicClosure F) 𝔭
  have char := (polynomials 𝔭 good 𝔓 max lies).2 _ acts
  rw [inv_inv] at char
  simpa [Matrix.trace_eq_neg_charpoly_coeff, Matrix.det_eq_sign_charpoly_coeff, char, ← comp] using coeff good

theorem IsRecurrent.eventually_eq (hs : IsRecurrent μ s) (h : HasTraces w ι μ t) : ∀ᶠ 𝔭 in cofinite, ∀ u : ℕ → ℝ,
    ι (s 0 (frob Ω 𝔭)) = u 0 → u 1 = t 𝔭 → (∀ n, u (n + 2) = t 𝔭 * u (n + 1) - u n) →
      ∀ n, frobeniusTrace ι (n * w) (s n) 𝔭 = u n := by
  filter_upwards [h.eq] with 𝔭 ⟨trace, det⟩ u zero one step n
  rw [frobeniusTrace_eq_iff, scale_mul]
  induction n using Nat.twoStepInduction with
  | zero => simpa using zero
  | one => simpa [hs.one, one] using trace
  | more n first second =>
    rw [hs.add_two, map_sub, map_mul, map_mul, first, second, trace, det, step]
    push_cast
    ring

variable [IsGalois ℚ Ω] [IsAlgClosed Ω]

variable (F Ω ι) in
theorem eventually_tate (k : ℕ) : ∀ᶠ 𝔭 in cofinite, ι ((tate F Ω ℓ ^ k) (frob Ω 𝔭)) = scale (2 * k) 𝔭 :=
  (eventually_natCast_notMem F ℓ).mono fun 𝔭 good => by
    simp [(isFrobenius_frob Ω 𝔭).tate_eq good, scale, Character.sqrt_pow_two_mul]

variable (ι) in
theorem exists_mean (h : IsArithmeticTrace w τ) : ∃ m : ℕ, HasNaturalMean (frobeniusTrace ι w τ) m ∧
    (m ≠ 0 → ∃ k, w = 2 * k ∧ IsSummand ⊤ ⇑(tate F Ω ℓ ^ k) τ) := by
  have := infinite_primes F
  obtain ⟨n, χ, hχ, eq⟩ := h.isTrace.exists_eq_sum
  have each (i) : ∃ m : ℕ, HasNaturalMean (frobeniusTrace ι w (χ i)) m ∧
      (m ≠ 0 → ∃ k, w = 2 * k ∧ IsSummand ⊤ ⇑(tate F Ω ℓ ^ k) τ) := by
    obtain ⟨irr, sum⟩ := hχ i
    by_cases! same : ∀ k : ℕ, χ i ≠ ⇑(tate F Ω ℓ ^ k)
    · exact ⟨0, by simpa using (h.of_isSummand sum).hasNaturalMean_zero irr same ι⟩
    obtain ⟨k, hk⟩ := same
    rw [hk] at sum ⊢
    obtain ⟨𝔭, pure, value⟩ := (((h.of_isSummand sum).pure ι).and (eventually_tate F Ω ι k)).exists
    have norm := pure _ (isFrobenius_frob Ω 𝔭) _ (eigenvalues_hom (tate F Ω ℓ ^ k) _ ▸ Multiset.mem_singleton_self _)
    rw [value, norm_scale] at norm
    obtain rfl : 2 * k = w := (pow_right_strictMono₀ (one_lt_sqrt 𝔭)).injective norm
    exact ⟨1, (HasNaturalMean.const _).congr ((eventually_tate F Ω ι k).mono fun 𝔭 eq =>
      (frobeniusTrace_eq_iff.2 (by rw [eq]; simp)).symm), fun _ => ⟨k, rfl, sum⟩⟩
  choose m mean occurs using each
  refine ⟨∑ i, m i, ?_, fun ne => let ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne; occurs i hi⟩
  rw [Nat.cast_sum]
  exact (HasNaturalMean.sum _ fun i _ => mean i).congr (by simp [frobeniusTrace, eq, Finset.sum_div])

theorem IsRecurrent.isArithmetic (hs : IsRecurrent μ s) (h : HasTraces w ι μ t) (ne : n ≠ 0) : IsArithmeticTrace (n * w) (s n) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero ne
  induction n with
  | zero => simpa [hs.one] using h.arithmetic
  | succ n ih =>
    rw [add_one_mul]
    refine ((ih n.succ_ne_zero).mul h.arithmetic).of_isSummand ⟨hs.isTrace _, ?_⟩
    convert (isTrace_det μ).mul (hs.isTrace n) using 1
    ext g
    simp [hs.add_two, mul_comm]

theorem IsRecurrent.isArithmetic_zero (hs : IsRecurrent μ s) (h : HasTraces w ι μ t) :
    IsArithmeticTrace (2 * w) fun g => (μ g).det * s 0 g := by
  rw [two_mul]
  refine (h.arithmetic.mul h.arithmetic).of_isSummand ⟨(isTrace_det μ).mul (hs.isTrace 0), ?_⟩
  convert hs.isTrace 2 using 1
  ext g
  simp [hs.add_two, hs.one]

namespace HasTraces

theorem abs_le (h : HasTraces w ι μ t) : ∀ᶠ 𝔭 in cofinite, |t 𝔭| ≤ 2 := by
  filter_upwards [h.eq, h.arithmetic.pure ι] with 𝔭 ⟨trace, _⟩ pure
  obtain ⟨α, β, roots⟩ := Multiset.card_eq_two.1 (show (μ (frob Ω 𝔭)).charpoly.roots.card = 2 by
    simp [IsAlgClosed.card_roots_eq_natDegree])
  replace pure := pure _ (isFrobenius_frob Ω 𝔭)
  rw [eigenvalues_matrix, roots, ← norm_scale] at pure
  replace trace : ι α + ι β = t 𝔭 * scale w 𝔭 := by simpa [Matrix.trace_eq_sum_roots_charpoly, roots] using trace
  simpa [trace, pure α, pure β, ← two_mul] using norm_add_le (ι α) (ι β)

theorem exists_mean (h : HasTraces w ι μ t) (ne : n ≠ 0) : ∃ m : ℕ, HasRealMean (fun 𝔭 => (Chebyshev.U ℝ n).eval (t 𝔭 / 2)) m ∧
    (m ≠ 0 → ∃ χ : Gal(Ω/F) →* PadicAlgCl ℓ, IsSummand ⊤ ⇑χ fun g => (symmetric n (μ g)).trace) := by
  obtain ⟨m, mean, occurs⟩ := RankTwo.exists_mean ι ((isRecurrent_symmetric μ).isArithmetic h ne)
  refine ⟨m, mean.congr (((isRecurrent_symmetric μ).eventually_eq h).mono fun 𝔭 eq => ?_), fun ne =>
    let ⟨_, _, sum⟩ := occurs ne; ⟨_, sum⟩⟩
  exact eq (fun n => (Chebyshev.U ℝ n).eval (t 𝔭 / 2)) (by simp) (by simp [mul_div_cancel₀]) (by simp [mul_div_cancel₀]) n

end HasTraces

end FontaineMazurTheory.SatoTate.RankTwo
