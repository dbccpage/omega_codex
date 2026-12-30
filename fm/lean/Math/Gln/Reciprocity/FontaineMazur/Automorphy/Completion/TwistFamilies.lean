import Gln.Reciprocity.FontaineMazur.Automorphy.Galois.Rational

open NumberField MeasureTheory Filter Topology
open scoped ComplexConjugate

namespace FontaineMazurTheory.Automorphy.Completion

open Character Character.Euler Traces.Galois

variable {F : Type} [Field F] [NumberField F] {Z Z' Y Y' : System F}

noncomputable def pairSums (Z Z' : System F) : ℕ → ℕ → ℂ := fieldSums (product Z (conjugate Z'))

namespace Model

variable {K : Type} [Group K] [SheetGroup K] {law : Cover.FrobeniusLaw K} {M : Model F law} {g g' : Fin M.d → K → ℂ}

theorem shows_pair (h : M.Has g Z) (h' : M.Has g' Z') : Shows law (fun k => ∑ i, g i k * conj (g' i k)) (pairSums Z Z') :=
  M.shows (M.mul h (M.conjugate h'))

theorem ae_eq_of_pairs (h : M.Has g Z) (h' : M.Has g' Z') (μ : Measure K) [IsFiniteMeasure μ]
    (le : ((∫ k, ∑ i, g i k * conj (g i k) ∂μ) - (∫ k, ∑ i, g i k * conj (g' i k) ∂μ) -
      ((∫ k, ∑ i, g' i k * conj (g i k) ∂μ) - ∫ k, ∑ i, g' i k * conj (g' i k) ∂μ)).re ≤ 0) (i) : g i =ᵐ[μ] g' i := by
  have c := M.continuous h; have c' := M.continuous h'
  rw [integral_finsetSum, integral_finsetSum, integral_finsetSum, integral_finsetSum] at le
  · simp only [← Finset.sum_sub_distrib, ← integral_norm_sq (c _) μ (c' _), Complex.re_sum, Complex.ofReal_re] at le
    exact ae_eq_of_integral_norm_sq (c i) (c' i) (((Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ i)).trans le).antisymm (by positivity))
  all_goals exact fun _ _ => integrable_of_sheet (by fun_prop) μ

theorem terms_mul_eq {χ a} (hχ : Shows law χ a) (X : ExplicitFormula law) (h : M.Has g Z) (h' : M.Has g' Z') (k : M.Has g Y) (k' : M.Has g' Y') :
    ∀ᵐ u ∂placeMeasure, terms (pairSums Y Y) u = terms (pairSums Y Y') u → terms (pairSums Y' Y) u = terms (pairSums Y' Y') u →
      terms (a * fieldSums Z) u = terms (a * fieldSums Z') u := by
  filter_upwards [(shows_pair k k).terms_eq X, (shows_pair k k').terms_eq X, (shows_pair k' k).terms_eq X, (shows_pair k' k').terms_eq X,
    (hχ.mul (M.shows h)).terms_eq X, (hχ.mul (M.shows h')).terms_eq X] with u e₁ e₂ e₃ e₄ e₅ e₆
  rw [e₁, e₂, e₃, e₄, e₅, e₆]
  exact fun e e' => integral_congr_ae ((ae_all_iff.2 (ae_eq_of_pairs h h' (X.σ u) (by simp [e, e']))).mono fun x eq => by simp [eq])

end Model

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] [Algebra F Ω] {ℓ : ℕ} [Fact ℓ.Prime]
  {σ : PadicAlgCl ℓ →+* ℂ} {w n N M p : ℕ} {τ : Gal(Ω/ℚ) → PadicAlgCl ℓ} {α : ℕ → Multiset ℂ}

theorem IsGaloisSystem.hasCompletion (h : IsGaloisSystem Ω σ Z) : HasCompletion (fieldSums Z) := by
  obtain ⟨K, _, _, law, M, χ, a, g, g', curve, -, -, hg, -⟩ := exists_model (isRational_one Ω σ) h h
  exact (M.shows hg).hasCompletion (nonempty_explicitFormula curve).some

theorem IsRational.isCompletion_mul (h : IsRational σ w τ α) (irr : IsIrreducibleTrace (inclusion Ω F).range (res (inclusion Ω F).range τ))
    (card : ∀ p, (α p).card = n) (hZ : IsGaloisSystem Ω σ Z) (bounded : IsBounded N Z) (rank : ∀ᶠ v in cofinite, (Z v).card ≠ n)
    (order : HasOrder (product Z (conjugate Z)) 1) : HasCompletion (sums α * fieldSums Z) ∧
      IsCompletion (terms (sums α * fieldSums Z)) (conductor (sums α * fieldSums Z)) 0 ∧ conductor (sums α * fieldSums Z) ≤
        2 * n * conductor (fieldSums Z) + Module.finrank ℚ F * N * |2 * conductor (sums α) - 3 * n * conductor 1| := by
  obtain ⟨K, _, _, law, M, χ, a, g, _, curve, hχ, ha, hg, -, norm⟩ := exists_model h hZ hZ
  obtain ⟨X⟩ := nonempty_explicitFormula curve
  have shows := M.shows (M.mul ha hg)
  rw [fieldSums_product_baseChange] at shows
  refine ⟨shows.hasCompletion X, shows.isCompletion X ?_, (hχ.conductor_mul_le (M.shows hg) X).trans ?_⟩
  · obtain ⟨m, hm, -⟩ := X.completion shows.1
    obtain ⟨m', h₁, mean⟩ := (M.shows_pair hg hg).exists_mean curve
    obtain rfl : m' = 1 := mod_cast mean.unique order
    have cont := M.continuous ha
    have h₂ : ∫ k, ∑ i, a i k * conj (a i k) = 1 := by
      rw [← Complex.ofReal_one, ← norm irr, integral_finsetSum _ fun i _ => integrable_of_sheet (by fun_prop) _]
      simp [← integral_complex_ofReal, Complex.mul_conj']
    have h₃ := congrArg conj hm
    rw [← hm, Nat.cast_eq_zero]
    by_contra pole
    obtain ⟨v, ne, e, e'⟩ := (rank.and ((M.one ha).and (M.one hg))).exists
    have same := M.ae_eq_of_pairs ha (M.conjugate hg) volume (by
      simp only [← integral_conj, map_sum, Pi.mul_apply, map_mul, map_natCast] at hm h₃
      simp only [Pi.star_apply, Complex.star_def, Complex.conj_conj, mul_comm (conj (g _ _)), h₂, ← h₁, ← hm, ← h₃]
      have : (1 : ℝ) ≤ m := mod_cast Nat.pos_of_ne_zero pole
      simp; linarith) ⟨0, M.pos⟩
    have := congrFun (((cont _).ae_eq_iff_eq volume (M.continuous (M.conjugate hg) _)).1 same) 1
    simp [e, e', baseChange, card, ne.symm] at this
  obtain ⟨p, -, e⟩ := hχ.exists_apply_one
  obtain ⟨q, hq, e'⟩ := (M.shows hg).exists_apply_one
  rw [show ‖χ 1‖ = n by simp [e, sums, card], e']
  grw [← norm_fieldSums_le bounded.1 bounded.2 hq 0, ← le_abs_self]

theorem IsRational.excess_mul_eq (h : IsRational σ w τ α) (regular : ∀ q, q.Prime → ¬q ∣ M → IsRegular (sums α) q) (hp : ¬p ∣ M) (p0 : p ≠ 0)
    (hZ : IsGaloisSystem Ω σ Z) (hZ' : IsGaloisSystem Ω σ Z') (zero : ∀ v, v.residueChar ∣ M → Z v = 0 ∧ Z' v = 0)
    (standard : excess (fieldSums Z) =ᵐ[placeMeasure] excess (fieldSums Z')) {θ : ℝ → ℝ}
    (pairs : ∀ Y, Y = Z ∨ Y = Z' → ∀ Y', Y' = Z ∨ Y' = Z' → ∃ θ', θ' - θ ∈ periodic {p} ∧ EulerPhase (pairSums (away p Y) (away p Y')) θ') :
    excess (sums α * fieldSums Z) =ᵐ[placeMeasure] excess (sums α * fieldSums Z') := by
  obtain ⟨K, _, _, law, D, χ, _, g, g', curve, hχ, -, hg, hg', -⟩ := exists_model h hZ hZ'
  obtain ⟨X⟩ := nonempty_explicitFormula curve
  have k := D.congr hg (away_eventuallyEq p0 Z).symm
  have k' := D.congr hg' (away_eventuallyEq p0 Z').symm
  have key := D.terms_mul_eq hχ X hg hg' k k'
  have row {Y f} (mem : Y = Z ∨ Y = Z') (hf : D.Has f (away p Y)) :
      terms (pairSums (away p Y) (away p Z)) =ᵐ[archMeasure] terms (pairSums (away p Y) (away p Z')) ∧ ∀ q, q.Prime → q ∣ M → ∀ j,
        terms (pairSums (away p Y) (away p Z)) (point q j) = terms (pairSums (away p Y) (away p Z')) (point q j) := by
    obtain ⟨θ₁, m₁, e₁⟩ := pairs Y mem Z (.inl rfl)
    obtain ⟨θ₂, m₂, e₂⟩ := pairs Y mem Z' (.inr rfl)
    obtain ⟨arch, prime⟩ := ((D.shows_pair hf k).hasCompletion X).excess_eq_off (S := {p}) ((D.shows_pair hf k').hasCompletion X) e₁ e₂
      (by simpa using sub_mem m₂ m₁)
    refine ⟨(excess_arch _).symm.trans (arch.trans (excess_arch _)), fun q hq dvd j => ?_⟩
    have same : pairSums (away p Y) (away p Z) q = pairSums (away p Y) (away p Z') q :=
      fieldSums_congr fun v e => by simp only [product, conjugate, away, zero v (e ▸ dvd)]
    simpa [excess_point hq, same] using prime q (by rintro rfl; exact hp dvd) hq j
  have r := row (.inl rfl) k; have r' := row (.inr rfl) k'
  refine ae_of_points (fun q hq j => ?_)
    ((excess_arch _).trans (.trans (r'.1.mp (r.1.mp (ae_add_measure_iff.1 key).2)) (excess_arch _).symm))
  simp only [excess_point hq, Pi.mul_apply]
  by_cases dvd : q ∣ M
  · rw [point_of_ae key hq j (r.2 q hq dvd j) (r'.2 q hq dvd j), fieldSums_congr (Z := Z) (Z' := Z') fun v e => by simp only [zero v (e ▸ dvd)]]
  · rw [hχ.terms_mul (D.shows hg) X hq (regular q hq dvd), hχ.terms_mul (D.shows hg') X hq (regular q hq dvd), ← mul_sub, ← mul_sub,
      ← excess_point hq, ← excess_point hq, point_of_ae standard hq]

end FontaineMazurTheory.Automorphy.Completion
