import Gln.GaussianModel.Foundations.Ideles.FiniteCompletions
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RingTheory.DedekindDomain.Different

noncomputable section

namespace SteinbergRankThree.Places

open NumberField IsDedekindDomain GaussianFoundations.Ideles Filter Topology

variable {K : Type} [Field K] [NumberField K] {v : Place K}

instance nontriviallyNormedField : NontriviallyNormedField (v.adicCompletion K) where
  non_trivial := ⟨(algebraMap K _ (uniformiser v))⁻¹, by rw [norm_inv, norm_uniformiser, inv_inv]; exact one_lt_pnorm' v⟩

instance properSpace : ProperSpace (v.adicCompletion K) :=
  have c : CompactSpace (v.adicCompletionIntegers K) := inferInstance
  have k : IsCompact (v.adicCompletionIntegers K : Set (v.adicCompletion K)) := isCompact_iff_compactSpace.2 c
  have := k.locallyCompactSpace_of_mem_nhds_of_addGroup
    (mem_of_superset (Metric.closedBall_mem_nhds 0 one_pos) fun _ m => mem_integers.2 (mem_closedBall_zero_iff.1 m))
  .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace _

variable (K) in
theorem eventually_unramified : ∀ᶠ v : Place K in cofinite, (pnorm v).Prime → ‖(pnorm v : v.adicCompletion K)‖ = (pnorm v : ℝ)⁻¹ := by
  filter_upwards [(Ideal.finite_factors (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 K))).compl_mem_cofinite] with v d p
  have := Fact.mk p
  have k := norm_le_pow_iff v (pnorm v)
  obtain ⟨n, e⟩ := exists_norm_eq_zpow (Nat.cast_ne_zero (R := v.adicCompletion K).2 p.ne_zero)
  simp only [map_natCast, e, ← zpow_natCast, inv_zpow', zpow_le_zpow_iff_right₀ (one_lt_pnorm' v)] at k
  have a := (k 1).2 (by simpa using Ideal.absNorm_mem _)
  have b := mt (k 2).1 fun m => d <| by
    simpa using pow_sub_one_dvd_differentIdeal ℤ (p := .span {(pnorm v : ℤ)}) v.asIdeal 2 (by simpa using p.ne_zero) (by simpa [Ideal.map_span])
  rw [e, show n = -1 by omega, zpow_neg_one]

theorem exists_int_near_of_prime (p : (pnorm v).Prime) {y : v.adicCompletion K} (h : ‖y‖ ≤ 1) : ∃ m : ℤ, ‖y - m‖ < 1 := by
  have := Fact.mk p
  obtain ⟨a, l⟩ := exists_int_near v h one_pos
  obtain ⟨m, e⟩ := mem_zmultiples_of_prime_card (p := pnorm v) (G := 𝓞 K ⧸ v.asIdeal) rfl one_ne_zero (g' := a)
  exact ⟨m, norm_sub_lt l (by simpa using (norm_int_lt_iff v (m - a)).2 (Ideal.Quotient.eq.1 (by simpa using e)))⟩

theorem exists_padicEquiv {p : ℕ} [P : Fact p.Prime] (e : pnorm v = p) (n : ‖(p : v.adicCompletion K)‖ = (p : ℝ)⁻¹) :
    ∃ φ : ℚ_[p] ≃+* v.adicCompletion K, ∀ x, ‖φ x‖ = ‖x‖ := by
  have l : ‖(p : v.adicCompletion K)‖ < 1 := norm_lt_one_iff.2 (by rw [n, e])
  have z : (p : v.adicCompletion K) ≠ 0 := Nat.cast_ne_zero.2 P.1.ne_zero
  have nat (m : ℕ) : ‖(m : v.adicCompletion K)‖ = ‖(m : ℚ_[p])‖ := by
    obtain rfl | z := eq_or_ne m 0
    · simp
    obtain ⟨k, m, d, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd z p P.1.ne_one
    have c := P.1.coprime_iff_not_dvd.2 d
    have : ‖(m : v.adicCompletion K)‖ = 1 := (norm_nat_le v m).eq_of_not_lt fun g => by
      obtain ⟨a, b, c⟩ := c.cast (R := 𝓞 K)
      exact v.asIdeal.one_notMem (c ▸ add_mem (Ideal.mul_mem_left _ _ ((norm_int_lt_iff v _).1 (by simpa only [map_natCast])))
        (Ideal.mul_mem_left _ _ ((norm_int_lt_iff v _).1 (by simpa only [map_natCast]))))
    simp [this, n, Padic.norm_natCast_eq_one_iff.2 c]
  have rat (q : ℚ) : ‖(q : v.adicCompletion K)‖ = ‖(q : ℚ_[p])‖ := by
    obtain ⟨m, k | k⟩ := q.num.eq_nat_or_neg <;> simp [Rat.cast_def, k, nat]
  let _ : UniformSpace ℚ := .comap (Rat.castHom ℚ_[p]) inferInstance
  have i : IsUniformInducing (Rat.castHom ℚ_[p]) := ⟨rfl⟩
  have d := Padic.denseRange_ratCast p
  have u : UniformContinuous (Rat.castHom (v.adicCompletion K)) :=
    ((i.basis_uniformity Metric.uniformity_basis_dist).uniformContinuous_iff Metric.uniformity_basis_dist).2 fun ε e =>
      ⟨ε, e, by simp [dist_eq_norm, ← Rat.cast_sub, rat]⟩
  obtain ⟨φ, k⟩ : ∃ φ : ℚ_[p] →+* v.adicCompletion K, ∀ x, ‖φ x‖ = ‖x‖ :=
    ⟨IsDenseInducing.extendRingHom i d u, fun x => d.induction_on x (isClosed_eq (uniformContinuous_uniformly_extend i d u).continuous.norm (by fun_prop))
      fun c => (congrArg norm (uniformly_extend_of_ind i d u c)).trans (rat c)⟩
  refine ⟨.ofBijective φ ⟨φ.injective, fun y => ?_⟩, k⟩
  obtain ⟨_, ⟨x, rfl⟩, near⟩ := (AddMonoidHomClass.isometry_of_norm φ k).isClosedEmbedding.isClosed_range.exists_infDist_eq_dist (Set.range_nonempty _) y
  refine ⟨x, not_not.1 fun ne => ?_⟩
  obtain ⟨j, a⟩ := exists_norm_eq_zpow (sub_ne_zero.2 (Ne.symm ne))
  have b : ‖(p : v.adicCompletion K) ^ (-j)‖ = ‖y - φ x‖ := by rw [a, e, norm_zpow, n, inv_zpow', neg_neg]
  obtain ⟨m, c⟩ := exists_int_near_of_prime (v := v) (e ▸ P.1) (y := (y - φ x) / (p : v.adicCompletion K) ^ (-j)) (by rw [norm_div, b]; exact div_self_le_one _)
  refine (near ▸ Metric.infDist_le_dist_of_mem (Set.mem_range_self (x + (p : ℚ_[p]) ^ (-j) * m)) : dist y (φ x) ≤ dist y (φ _)).not_gt ?_
  rw [div_sub' (zpow_ne_zero _ z), norm_div, div_lt_one (norm_pos_iff.2 (zpow_ne_zero _ z)), b] at c
  simpa [dist_eq_norm, sub_sub] using c

end SteinbergRankThree.Places
