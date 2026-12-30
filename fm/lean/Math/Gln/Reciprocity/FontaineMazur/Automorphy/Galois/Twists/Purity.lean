import Gln.Reciprocity.FontaineMazur.Automorphy.Completion.Systems
import Gln.Reciprocity.FontaineMazur.Traces.Purity.Main
import Gln.Reciprocity.FontaineMazur.Character.Constituents
import Gln.Reciprocity.FontaineMazur.WeightZeroFiniteImage

noncomputable section

open NumberField IsDedekindDomain Filter Polynomial

namespace FontaineMazurTheory.Automorphy.Completion.Definite

open Character Character.Euler Traces.Galois Traces.Purity

variable {Ω F M : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] [Field F] [NumberField F] [Algebra F Ω] [Field M] [NumberField M]
  {ℓ n : ℕ} [hℓ : Fact ℓ.Prime] {σ : PadicAlgCl ℓ →+* ℂ} {Z : System F} {j : M →+* PadicAlgCl ℓ} {ρ : Gal(Ω/F) →* GL (Fin n) (PadicAlgCl ℓ)}

theorem eventually_ncard_higher_degree_places_le : ∀ᶠ X : ℝ in atTop,
    ({v : HeightOneSpectrum (𝓞 F) | residueDegree v ≠ 1 ∧ (v.asIdeal.absNorm : ℝ) ≤ X}.ncard : ℝ) ≤ X ^ (1 / 2 + 1 / 4 : ℝ) := by
  classical
  filter_upwards [eventually_gt_atTop 0, (tendsto_rpow_atTop (y := 1 / 4) (by norm_num)).eventually_ge_atTop (Module.finrank ℚ F : ℝ)] with X pos big
  have le : {v : HeightOneSpectrum (𝓞 F) | residueDegree v ≠ 1 ∧ (v.asIdeal.absNorm : ℝ) ≤ X}.ncard ≤ ⌊√X⌋₊ * Module.finrank ℚ F := by
    refine (Set.ncard_le_ncard (fun v hv => ?_) (((Finset.Icc 1 ⌊√X⌋₊).filter Nat.Prime).biUnion fun p => primesAbove F {p}).finite_toSet).trans ?_
    · have hp := v.residueChar_prime
      refine Finset.mem_biUnion.2 ⟨_, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hp.pos, Nat.le_floor (Real.le_sqrt_of_sq_le (le_trans ?_ hv.2))⟩, hp⟩,
        mem_primesAbove_singleton.2 rfl⟩
      rw [← pow_residueDegree, ← Nat.cast_pow, Nat.cast_le]
      exact Nat.pow_le_pow_right hp.pos (by have := hv.1; have := residueDegree_pos v; omega)
    rw [Set.ncard_coe_finset]
    refine (Finset.card_biUnion_le_card_mul _ _ _ fun p hp => ?_).trans (Nat.mul_le_mul_right _ ((Finset.card_filter_le ..).trans (by simp)))
    rw [Finset.card_eq_sum_ones]
    exact (Finset.sum_le_sum fun v _ => residueDegree_pos v).trans (sum_residueDegree_le F (Finset.mem_filter.1 hp).2)
  grw [le, Nat.cast_mul, big, Nat.floor_le X.sqrt_nonneg, Real.rpow_add pos, Real.sqrt_eq_rpow]

theorem tendsto_absNorm : Tendsto (fun v : HeightOneSpectrum (𝓞 F) => (v.asIdeal.absNorm : ℝ)) cofinite atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun v => (Nat.le_self_pow (residueDegree_pos v).ne' _).trans_eq (pow_residueDegree v))
    (Nat.cofinite_eq_atTop ▸ tendsto_residueChar))

theorem matches_of_smallTraces {exceptions} {w : ℕ} (h : HasSmallTraces ρ j exceptions) (hn : 0 < n)
    (eq : ∀ᶠ v in cofinite, ∀ ψ, IsFrobeniusOver v ψ → ∀ i : ℕ,
      σ (extendedTrace ρ (ψ ^ i)) / (√v.residueChar : ℝ) ^ (i * w) = powerSum (residueDegree v) (Z v) i)
    (near : ∀ᶠ v in cofinite, ∀ z ∈ Z v, ‖z‖ ^ 2 < v.asIdeal.absNorm ∧ ‖z⁻¹‖ ^ 2 < v.asIdeal.absNorm) : Matches σ w (extendedTrace ρ) Z := by
  refine ⟨?_, eq⟩
  obtain ⟨m, χ, hχ, sum⟩ := (isTrace_extendedTrace ρ).exists_eq_sum
  have ne : (Finset.univ : Finset (Fin m)).Nonempty := Finset.nonempty_of_sum_ne_zero (f := χ) fun e => by
    simpa [extendedTrace_one, hn.ne'] using congrFun (sum.trans e) 1
  rw [sum]
  refine Finset.sum_induction_nonempty χ (fun τ => ∃ bad, IsArithmetic bad (inclusion Ω F).range w τ)
    (fun _ _ ⟨_, a⟩ ⟨_, b⟩ => ⟨_, (a.mono Finset.subset_union_left).add (b.mono Finset.subset_union_right)⟩) ne fun i _ => ?_
  obtain ⟨bad, w', T, ar, summand⟩ := h.exists_isSummand uPlus (hχ i).1 (hχ i).2
  replace ar := ar.of_isSummand summand
  suffices w' = w from ⟨bad, this ▸ ar⟩
  obtain ⟨p, hp, all, good, disc⟩ := (Nat.infinite_setOf_prime.frequently_cofinite.and_eventually ((eventually_above (eq.and near)).and
    (bad.eventually_cofinite_notMem.and (badPrimes (F := F) ℓ ∅).eventually_cofinite_notMem))).exists
  obtain ⟨ψ, hψ⟩ := Primes.exists_isFrobenius Ω hp
  obtain ⟨v, rfl, above⟩ := exists_prime_below (F := F) hp hψ
  have mem := (above.pow_mem_iff (not_dvd_discr disc) _).2 dvd_rfl
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero (s := eigenvalues (χ i) (ψ ^ residueDegree v)) fun e =>
    (hχ i).1.one_ne_zero (by simpa [e] using ar.isTrace.apply_pow mem 0)
  have same : (eigenvalues (extendedTrace ρ) (ψ ^ residueDegree v)).map (σ · / (√v.residueChar : ℝ) ^ (residueDegree v * w)) = Z v :=
    Linear.eq_of_powerSums fun k => by
      rw [← powerSum_mul (residueDegree_pos v) (Z v), ← (all v rfl).1 ψ above, pow_mul ψ, (isTrace_extendedTrace ρ).apply_pow mem]
      simp [map_multiset_sum, div_pow, Multiset.sum_map_div, ← pow_mul, mul_right_comm]
  have bound := (all v rfl).2 _ (same ▸ Multiset.mem_map_of_mem _ (Multiset.mem_of_le ((hχ i).2.eigenvalues_le mem) hx))
  have q : (1 : ℝ) < v.asIdeal.absNorm := Nat.one_lt_cast.2 (pow_residueDegree v ▸ Nat.one_lt_pow (residueDegree_pos v).ne' hp.one_lt)
  rw [norm_inv, inv_pow, norm_div, div_pow, (ar.pure ⟨hp, good, hψ⟩ _ mem x hx).2 σ, norm_pow, Complex.norm_of_nonneg (by positivity),
    pow_right_comm, Real.sq_sqrt (by positivity), ← Nat.cast_pow, pow_mul, pow_mul, pow_residueDegree, Nat.cast_pow, Nat.cast_pow, inv_div,
    div_lt_iff₀ (by positivity), div_lt_iff₀ (by positivity), ← pow_succ', ← pow_succ', pow_lt_pow_iff_right₀ q, pow_lt_pow_iff_right₀ q] at bound
  omega

theorem isGaloisSystem_of_integral {S Q} {m k : ℕ} (hn : 0 < n) (cont : Continuous ρ) (poly : HasPolynomials S ρ Q)
    (roots : ∀ v, (Q v).roots.map σ = (Z v).map ((v.asIdeal.absNorm : ℂ) ^ m * ·))
    (near : ∀ᶠ v in cofinite, ∀ z ∈ Z v, ‖z‖ ^ 2 < v.asIdeal.absNorm ∧ ‖z⁻¹‖ ^ 2 < v.asIdeal.absNorm)
    (small : ∀ᶠ v in cofinite, residueDegree v = 1 → ∃ a, σ (j a) = (Z v).sum ∧ IsIntegral ℤ (v.asIdeal.absNorm ^ k * a) ∧ ∀ e : M →+* ℂ, ‖e a‖ ≤ n * v.asIdeal.absNorm) :
    IsGaloisSystem Ω σ Z := by
  have tate := isTate_inverseCyclotomic Ω ℓ
  obtain ⟨π, hπ⟩ : ∃ π : Gal(Ω/F) →* GL (Fin n) (PadicAlgCl ℓ), ∀ g, (π g).val = inverseCyclotomic Ω ℓ (inclusion Ω F g) ^ k • (ρ g).val :=
    ⟨MonoidHom.toHomUnits ⟨⟨fun g => inverseCyclotomic Ω ℓ (inclusion Ω F g) ^ k • (ρ g).val,
      by simp only [map_one, one_pow, one_smul, Units.val_one]⟩, fun g h => by
      simp only [map_mul, mul_pow, Units.val_mul, smul_mul_smul_comm]⟩, fun _ => rfl⟩
  have trace (g) : extendedTrace π g = inverseCyclotomic Ω ℓ g ^ k * extendedTrace ρ g := by
    by_cases h : g ∈ (inclusion Ω F).range
    · obtain ⟨g, rfl⟩ := h
      rw [extendedTrace_inclusion, extendedTrace_inclusion, hπ, Matrix.trace_smul, smul_eq_mul]
    · simp [extendedTrace_of_notMem _ g h]
  have good := DeRham.Purity.eventually_residueChar_notMem (K := F) (badPrimes ℓ S)
  have ell {p} (h : p ∉ badPrimes ℓ S) : p ∉ ({ℓ} : Finset ℕ) := fun e => h (Finset.mem_insert.2 (.inl (Finset.mem_singleton.1 e)))
  have value {v : HeightOneSpectrum (𝓞 F)} (good : v.residueChar ∉ badPrimes ℓ S) {ψ} (hψ : IsFrobeniusOver v ψ) (i : ℕ) :
      σ (extendedTrace π (ψ ^ i)) = v.residueChar ^ (i * (m + k)) * powerSum (residueDegree v) (Z v) i := by
    rw [trace, map_pow, tate.apply ⟨v.residueChar_prime, ell good, hψ.imp fun _ h => ⟨h.1, residueChar_mem h.2.1, h.2.2⟩⟩,
      poly.extendedTrace_pow good hψ]
    by_cases dvd : residueDegree v ∣ i
    · obtain ⟨i, rfl⟩ := dvd
      have := congrArg (fun Y => (Y.map (· ^ i)).sum) (roots v)
      simp only [Multiset.map_map, Function.comp_apply, mul_pow, Multiset.sum_map_mul_left, ← pow_residueDegree, Nat.cast_pow] at this
      simp only [powerSum_mul (residueDegree_pos v), map_mul, map_pow, map_natCast, map_multiset_sum, Multiset.map_map, Function.comp_apply, this]
      ring
    · simp [powerSum, dvd]
  refine ⟨2 * (m + k), _, matches_of_smallTraces (ρ := π) (j := j) (exceptions := {v | residueDegree v ≠ 1})
    ⟨?_, ?_, ⟨_, by norm_num, eventually_ncard_higher_degree_places_le⟩, fun ε hε => ?_⟩ hn (good.mono fun v good ψ hψ i => ?_) near⟩
  · have c : Continuous fun g => (π g).val := by
      simp only [hπ]
      exact ((tate.1.continuous.comp (isOpenEmbedding_inclusion Ω F).continuous).pow k).smul (Units.continuous_val.comp cont)
    exact Units.continuous_iff.2 ⟨c, (c.comp continuous_inv).congr fun g => congrArg Units.val (map_inv π g)⟩
  · refine (((eventually_cofinite.1 good).image HeightOneSpectrum.asIdeal).insert ⊥).subset ?_
    rintro I ⟨𝔓, max, lies, g, inertia, ne⟩
    refine or_iff_not_imp_left.2 fun bot => ?_
    let v : HeightOneSpectrum (𝓞 F) := ⟨I, lies.over ▸ Ideal.IsPrime.under _ 𝔓, bot⟩
    refine ⟨v, fun good => ne (Units.ext ?_), rfl⟩
    have := tate.1.unramified _ (DeRham.Purity.inclusion_mem_inertiaOutside (𝔭 := v) (ell good) max lies inertia) 1
    rw [one_mul] at this
    rw [hπ, this, (poly v (notMem_of_good good) 𝔓 max lies).1 g inertia, map_one, one_pow, one_smul]
  · have growth : ∀ᶠ q : ℝ in atTop, q ^ (m + k) * (n * q) ≤ Real.exp (q ^ ε) := by
      filter_upwards [eventually_ge_atTop 0, (tendsto_rpow_atTop hε).eventually
        ((isLittleO_rpow_exp_atTop ((m + k + 1 : ℕ) / ε)).const_mul_left n).eventuallyLE] with q pos h
      rw [← Real.rpow_mul pos, mul_div_cancel₀ _ hε.ne', Real.rpow_natCast, Real.norm_of_nonneg (Real.exp_nonneg _), pow_succ] at h
      linarith [le_of_abs_le h]
    filter_upwards [good, small, tendsto_absNorm.eventually growth] with v good small growth one g hg
    replace one : residueDegree v = 1 := not_not.1 one
    obtain ⟨a, ha, int, le⟩ := small one
    have q : v.asIdeal.absNorm = v.residueChar := by rw [← pow_residueDegree, one, pow_one]
    refine ⟨⟨v.asIdeal.absNorm ^ m * (v.asIdeal.absNorm ^ k * a), ((isIntegral_natCast _).pow m).mul int⟩, σ.injective ?_, ?_⟩
    · have := value good (ψ := inclusion Ω F g) (hg.imp fun _ h => ⟨h.1, h.2.1, q ▸ h.2.2⟩) 1
      rw [pow_one, extendedTrace_inclusion] at this
      change σ (j (_ * _)) = _
      simp [this, ha, powerSum, one, q, pow_add, mul_assoc]
    · refine (pi_norm_le_iff_of_nonneg (Real.exp_nonneg _)).2 fun e => le_trans ?_ growth
      change ‖e (_ * _)‖ ≤ _
      grw [← le e]
      simp [pow_add, mul_assoc]
  · rw [value good hψ, mul_left_comm i, pow_mul _ 2, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_natCast,
      mul_div_cancel_left₀ _ (pow_ne_zero _ (mod_cast v.residueChar_prime.ne_zero))]

end FontaineMazurTheory.Automorphy.Completion.Definite
