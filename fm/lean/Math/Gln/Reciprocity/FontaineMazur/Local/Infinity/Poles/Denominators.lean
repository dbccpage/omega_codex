import Gln.Reciprocity.FontaineMazur.Traces.Growth.PowerSums

noncomputable section

open Real NumberField Polynomial Finset FontaineMazurTheory.Traces

namespace FontaineMazurTheory.Local.Infinity.Poles

variable {n : Type} [Fintype n]

theorem exists_norm_pow_le {K : Type} [NormedField K] [CharZero K] (α : n → K) (i₀ : n) :
    ∃ (r : ℕ) (C : ℝ), ∀ (j : ℕ) (B : ℝ), (∀ k ≤ r, ‖∑ i, α i ^ (j + k)‖ ≤ B) → ‖α i₀‖ ^ j ≤ C * B := by
  classical
  have key (t : Finset K) (B : ℝ) (j : ℕ) (h : ∀ k ≤ #t, ‖∑ i, α i ^ (j + k)‖ ≤ B) :
      ‖∑ i, α i ^ j * ∏ β ∈ t, (α i - β)‖ ≤ (∏ β ∈ t, (1 + ‖β‖)) * B := by
    induction t using Finset.cons_induction generalizing j with
    | empty => simpa using h
    | cons β t _ ih =>
      rw [card_cons] at h
      have a := ih j fun k le => h k (by omega)
      have b := ih (j + 1) fun k le => by rw [add_assoc]; exact h _ (by omega)
      calc _ = ‖∑ i, α i ^ (j + 1) * ∏ β ∈ t, (α i - β) - β * ∑ i, α i ^ j * ∏ β ∈ t, (α i - β)‖ := by
            simp only [prod_cons, mul_sum, ← sum_sub_distrib]
            exact congrArg _ (sum_congr rfl fun _ _ => by ring)
        _ ≤ _ := by grw [norm_sub_le, norm_mul, a, b, prod_cons]; linarith
  let t := (univ.image α).erase (α i₀)
  let c : K := #{i | α i = α i₀} * ∏ β ∈ t, (α i₀ - β)
  have eq (j : ℕ) : ∑ i, α i ^ j * ∏ β ∈ t, (α i - β) = c * α i₀ ^ j := by
    rw [mul_assoc, ← nsmul_eq_mul, ← sum_const, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    split_ifs with same
    · rw [same, mul_comm]
    · rw [prod_eq_zero (i := α i) (by simp [t, same]) (sub_self _), mul_zero]
  have ne : c ≠ 0 := mul_ne_zero (by simp) (prod_ne_zero_iff.2 fun β mem => sub_ne_zero.2 (ne_of_mem_erase mem).symm)
  refine ⟨#t, ‖c‖⁻¹ * ∏ β ∈ t, (1 + ‖β‖), fun j B h => ?_⟩
  rw [mul_assoc, le_inv_mul_iff₀ (norm_pos_iff.2 ne), ← norm_pow, ← norm_mul, ← eq]
  exact key t B j h

variable {F : Type} [Field F] [NumberField F]

theorem norm_le_of_isIntegral_mul (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) {d : ℕ} (pos : 0 < d) {x : F}
    (h : IsIntegral ℤ (d * x)) : ‖FinitePlace.embedding v x‖ ≤ (d : ℝ) ^ Module.finrank ℚ F := by
  have ne : (d : 𝓞 F) ≠ 0 := mod_cast pos.ne'
  have norm : Ideal.absNorm (v.maxPowDividing (.span {(d : 𝓞 F)})) ≤ d ^ Module.finrank ℚ F := by
    refine Nat.le_of_dvd (by positivity) ((Ideal.absNorm_dvd_absNorm_of_le
      ((Ideal.iInf_maxPowDividing_eq (by simpa using ne)).ge.trans (iInf_le _ v))).trans ?_)
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank]
  have one := HeightOneSpectrum.embedding_mul_absNorm F v ne
  have small : ‖FinitePlace.embedding v (d * x)‖ ≤ 1 := FinitePlace.norm_le_one F v (⟨_, h⟩ : 𝓞 F)
  simp only [map_mul, norm_mul, map_natCast] at one small
  replace small := mul_le_mul small ((Nat.cast_le (α := ℝ)).2 norm) (by positivity) zero_le_one
  rwa [mul_right_comm, one, one_mul, one_mul, Nat.cast_pow] at small

theorem exists_denominator_sum {α : n → F} {i₀ : n} (h : ¬IsIntegral ℤ (α i₀)) : ∃ (r : ℕ) (c L : ℝ), 0 < c ∧
    ∀ j : ℕ, ∃ k ≤ r, ∀ d : ℕ, 0 < d → IsIntegral ℤ (d * ∑ i, α i ^ (j + k)) → exp (c * j - L) ≤ d := by
  obtain ⟨v, big⟩ : ∃ v : IsDedekindDomain.HeightOneSpectrum (𝓞 F), 1 < ‖FinitePlace.embedding v (α i₀)‖ := by
    contrapose! h
    obtain ⟨x, hx⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 F) F
      (α i₀) fun v => (WithZeroMulInt.toNNReal_le_one_iff (HeightOneSpectrum.one_lt_absNorm_nnreal v)).1
        (by simpa [FinitePlace.norm_embedding'] using h v)
    exact hx ▸ x.2
  have := (FinitePlace.embedding (K := F) v).charZero_iff (RingHom.injective _) |>.1 inferInstance
  obtain ⟨r, C, bound⟩ := exists_norm_pow_le (fun i => FinitePlace.embedding v (α i)) i₀
  generalize ‖FinitePlace.embedding v (α i₀)‖ = a at big bound
  have D : (0 : ℝ) < Module.finrank ℚ F := mod_cast Module.finrank_pos
  refine ⟨r, log a / Module.finrank ℚ F, C / Module.finrank ℚ F, div_pos (log_pos big) D, fun j => ?_⟩
  by_contra! all
  have := bound j (exp (j * log a - C)) fun k le => by
    obtain ⟨d, pos, int, lt⟩ := all k le
    simp only [← map_pow, ← map_sum]
    grw [norm_le_of_isIntegral_mul v pos int, lt.le, ← exp_nat_mul]
    exact (congrArg exp (by field_simp)).le
  rw [exp_sub, exp_nat_mul, exp_log (by linarith), ← mul_div_assoc, le_div_iff₀ (exp_pos _)] at this
  nlinarith [add_one_le_exp C, pow_pos (one_pos.trans big) j]

theorem exists_denominator_trace [DecidableEq n] {R : Type} [CommRing R] [IsDomain R] [CharZero R] {M : Matrix n n R}
    (h : ¬IsIntegral ℤ M) (algebraic : ∀ j : ℕ, ∃ d : ℕ, 0 < d ∧ IsIntegral ℤ ((M ^ j).trace * d)) : ∃ (r : ℕ) (c L : ℝ), 0 < c ∧
    ∀ j : ℕ, ∃ k ≤ r, ∀ d : ℕ, 0 < d → IsIntegral ℤ ((M ^ (j + k)).trace * d) → exp (c * j - L) ≤ d := by
  obtain ⟨K, _, _, f, inj⟩ : ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (f : R →+* K), Function.Injective f :=
    ⟨AlgebraicClosure (FractionRing R), inferInstance, inferInstance, (algebraMap (FractionRing R) _).comp (algebraMap R _),
      (algebraMap (FractionRing R) _).injective.comp (IsFractionRing.injective R _)⟩
  have : CharZero K := (f.charZero_iff inj).1 ‹_›
  obtain ⟨α, hα⟩ := Eigenvalues.exists_charpoly_eq_prod (M.map f)
  have sums {j d : ℕ} (h : IsIntegral ℤ ((M ^ j).trace * d)) : IsIntegral ℤ (d * ∑ i, α i ^ j) := by
    rw [← Eigenvalues.trace_pow hα, Growth.trace_map_pow, mul_comm]
    simpa using h.map f.toIntAlgHom
  have coeff := Growth.coeff_mem_of_powerSums (S := (algebraicClosure ℚ K).toSubfield) (α := α) fun j => by
    obtain ⟨d, pos, int⟩ := algebraic j
    rw [← inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 pos.ne') (∑ i, α i ^ j)]
    exact mul_mem (inv_mem (natCast_mem ..)) (mem_algebraicClosure_iff'.2 (sums int).tower_top)
  obtain ⟨P, hP, -, monic⟩ := lifts_and_degree_eq_and_monic
    ((lifts_iff_coeff_lifts (f := algebraMap (algebraicClosure ℚ K) K) (∏ i, (X - C (α i)))).2 fun k => ⟨⟨_, coeff k⟩, rfl⟩) (monic_prod_X_sub_C α univ)
  let F := IntermediateField.adjoin ℚ (Set.range α)
  have : FiniteDimensional ℚ F := IntermediateField.finiteDimensional_adjoin <| Set.forall_mem_range.2 fun i =>
    have : Algebra.IsIntegral ℚ (algebraicClosure ℚ K) := (algebraicClosure.isAlgebraic ℚ K).isIntegral
    isIntegral_trans (A := algebraicClosure ℚ K) _ ⟨P, monic, by rw [← eval_map, hP, eval_prod]; exact prod_eq_zero (mem_univ i) (by simp)⟩
  have : NumberField F := ⟨⟩
  obtain ⟨i₀, bad⟩ : ∃ i, ¬IsIntegral ℤ (α i) := by
    contrapose! h
    refine (isIntegral_algHom_iff f.toIntAlgHom.mapMatrix (Matrix.map_injective inj)).1
      ⟨∏ i, minpoly ℤ (α i), monic_prod_of_monic _ _ fun i _ => minpoly.monic (h i), ?_⟩
    change aeval (M.map f) (∏ i, minpoly ℤ (α i)) = 0
    rw [← aeval_map_algebraMap K]
    refine aeval_eq_zero_of_dvd_aeval_eq_zero ?_ (M.map f).aeval_self_charpoly
    rw [hα, Polynomial.map_prod]
    exact prod_dvd_prod_of_dvd _ _ fun i _ => dvd_iff_isRoot.2 ((eval_map_algebraMap ..).trans (minpoly.aeval ..))
  have iff {x : F} := isIntegral_algHom_iff (algebraMap F K).toIntAlgHom (algebraMap F K).injective (x := x)
  obtain ⟨r, c, L, pos, all⟩ := exists_denominator_sum (F := F) (α := fun i => ⟨α i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩)
    (i₀ := i₀) fun h => bad (iff.2 h)
  exact ⟨r, c, L, pos, fun j => (all j).imp fun k ⟨le, h⟩ => ⟨le, fun d pos int => h d pos (iff.1 (by simpa using sums int))⟩⟩

end FontaineMazurTheory.Local.Infinity.Poles
