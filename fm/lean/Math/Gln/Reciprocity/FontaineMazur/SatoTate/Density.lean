import Gln.Reciprocity.FontaineMazur.SatoTate.Mean
import Gln.Reciprocity.FontaineMazur.Character.Means.Primes
import Gln.Reciprocity.FontaineMazur.Character.Reduction.Frobenius
import Gln.ForMathlib.NumberTheory.PrimeNumberTheorem.Theorems

open NumberField IsDedekindDomain Filter Topology Finset Real Module MeasureTheory
open FontaineMazurTheory.Character FontaineMazurTheory.Character.Euler

namespace FontaineMazurTheory.SatoTate

variable {F : Type} [Field F] [NumberField F] {a : HeightOneSpectrum (𝓞 F) → ℂ} {b : ℕ → ℂ} {C : ℝ} {p X : ℕ}

namespace Density

theorem exists_window {ε : ℝ} (pos : 0 < ε) : ∃ D : ℝ → ℝ, Continuous D ∧ HasCompactSupport D ∧
    (∀ u ≤ 0, D u = 0) ∧ (∀ u, D u ≤ exp (-u)) ∧ 1 - ε < ∫ u, D u := by
  obtain ⟨R, le, small⟩ :=
    ((eventually_ge_atTop (ε / 2)).and (tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const (half_pos pos))).exists
  obtain ⟨g, one, zero, compact, mem⟩ := exists_continuous_one_zero_of_isCompact (s := Set.Icc (ε / 2) R) (t := Set.Iic 0)
    isCompact_Icc isClosed_Iic (Set.disjoint_left.2 fun u h h' => by linarith [h.1, Set.mem_Iic.1 h'])
  have cont : Continuous fun u => exp (-u) * g u := by fun_prop
  refine ⟨_, cont, compact.mul_left, fun u hu => by simp [zero hu],
    fun u => mul_le_of_le_one_right (exp_pos _).le (mem u).2, ?_⟩
  refine lt_of_lt_of_le ?_ (setIntegral_le_integral (s := Set.Ioc (ε / 2) R)
    (cont.integrable_of_hasCompactSupport compact.mul_left) (.of_forall fun u => mul_nonneg (exp_pos _).le (mem u).1))
  rw [setIntegral_congr_fun measurableSet_Ioc (g := fun u => exp (-u)) fun u hu => by simp [one (Set.Ioc_subset_Icc_self hu)],
    ← intervalIntegral.integral_of_le le, intervalIntegral.integral_comp_neg, integral_exp]
  linarith [add_one_le_exp (-(ε / 2))]

theorem tendsto_window {m : ℂ} {D : ℝ → ℝ} (h : HasMean b m) (cont : Continuous D) (compact : HasCompactSupport D)
    (zero : ∀ u ≤ 0, D u = 0) :
    Tendsto (fun X : ℕ => ∑ p ∈ X.primesLE, (log p / p * D (log X - log p)) • b p) atTop (𝓝 ((∫ u, D u) • m)) := by
  refine ((h D cont compact).comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with X pos
  simp only [Function.comp_apply]
  refine (tsum_eq_sum fun p out => ite_eq_right_iff.2 fun hp => ?_).trans
    (sum_congr rfl fun p mem => if_pos (Nat.mem_primesLE.1 mem).2)
  have le : X ≤ p := le_of_not_ge fun le => out (Nat.mem_primesLE.2 ⟨le, hp⟩)
  rw [zero _ (sub_nonpos.2 (by gcongr)), mul_zero, zero_smul]

theorem tendsto_sum_primesLE (le : ∀ p, p.Prime → ‖b p‖ ≤ C) (h : HasMean b 0) :
    Tendsto (fun X : ℕ => (log X / X) • ∑ p ∈ X.primesLE, b p) atTop (𝓝 0) := by
  refine NormedAddGroup.tendsto_nhds_zero.2 fun ε pos => ?_
  have nonneg : 0 ≤ C := (norm_nonneg _).trans (le 2 Nat.prime_two)
  obtain ⟨δ, hδ, small⟩ := exists_pos_mul_lt pos C
  obtain ⟨D, cont, compact, zero, below, large⟩ := exists_window hδ
  have mass := tendsto_window (.const 1) cont compact zero
  simp only [Complex.real_smul, mul_one, ← Complex.ofReal_sum, tendsto_ofReal_iff] at mass
  have count := Science.PrimeNumberTheorem.primeCounting_mul_log_div_tendsto_one.comp tendsto_natCast_atTop_atTop
  have lim := (tendsto_window h cont compact zero).norm.add ((count.sub mass).mul_const C)
  rw [smul_zero, norm_zero] at lim
  filter_upwards [lim.eventually_lt_const (u := ε) (by nlinarith), eventually_gt_atTop 0] with X hX X0
  refine lt_of_le_of_lt ((norm_le_norm_add_norm_sub' _ _).trans (add_le_add le_rfl ?_)) hX
  rw [smul_sum, ← sum_sub_distrib]
  refine (norm_sum_le_of_le _ (n := fun p : ℕ => (log X / X - log p / p * D (log X - log p)) * C) fun p mem => ?_).trans_eq ?_
  · obtain ⟨pX, hp⟩ := Nat.mem_primesLE.1 mem
    have p0 := hp.pos
    have weight : 0 ≤ log X / X - log p / p * D (log X - log p) := by
      grw [sub_nonneg, below, neg_sub, exp_sub, exp_log (by positivity), exp_log (by positivity),
        div_mul_div_cancel₀ (by positivity)]
      gcongr
    rw [← sub_smul, norm_smul, norm_of_nonneg weight]
    exact mul_le_mul_of_nonneg_left (le p hp) weight
  · rw [← sum_mul, sum_sub_distrib]
    simp [mul_div_assoc]

theorem card_le_of_residueChar_mem {s : Finset (HeightOneSpectrum (𝓞 F))} {t : Finset ℕ}
    (h : ∀ 𝔭 ∈ s, 𝔭.residueChar ∈ t) : #s ≤ finrank ℚ F * #t := by
  refine card_le_mul_card_image_of_maps_to h _ fun p _ => ?_
  rcases eq_empty_or_nonempty {𝔭 ∈ s | 𝔭.residueChar = p} with empty | ⟨𝔭, mem⟩
  · simp [empty]
  obtain ⟨-, rfl⟩ := mem_filter.1 mem
  refine (card_le_card fun 𝔮 h => mem_primesAbove_singleton.2 (mem_filter.1 h).2).trans ?_
  rw [card_eq_sum_ones]
  exact (sum_le_sum fun 𝔮 _ => residueDegree_pos 𝔮).trans (sum_residueDegree_le F 𝔭.residueChar_prime)

theorem norm_sum_le_of_residueChar_mem (le : ∀ 𝔭, ‖a 𝔭‖ ≤ C) {s : Finset (HeightOneSpectrum (𝓞 F))} (t : Finset ℕ)
    (h : ∀ 𝔭 ∈ s, 𝔭.residueChar ∈ t) {x : ℝ} (card : #t ≤ x) : ‖∑ 𝔭 ∈ s, a 𝔭‖ ≤ finrank ℚ F * C * x := by
  have nonneg : 0 ≤ C := (norm_nonneg _).trans (le (infinite_primes F).nonempty.some)
  grw [norm_sum_le_of_le s fun 𝔭 _ => le 𝔭, sum_const, nsmul_eq_mul, card_le_of_residueChar_mem h, Nat.cast_mul, card,
    mul_right_comm]

theorem sumOfNorm_eq (le : p ≤ X) : sumOfNorm a p = ∑ 𝔭 ∈ smallPrimes F X with Ideal.absNorm 𝔭.asIdeal = p, a 𝔭 := by
  rw [sumOfNorm, ← finsum_mem_coe_finset]
  exact finsum_mem_congr (Set.ext fun 𝔭 => by simp +contextual [le]) fun _ _ => rfl

theorem norm_sumOfNorm_le (le : ∀ 𝔭, ‖a 𝔭‖ ≤ C) (hp : p.Prime) : ‖sumOfNorm a p‖ ≤ finrank ℚ F * C := by
  rw [sumOfNorm_eq le_rfl, ← mul_one (_ * C)]
  exact norm_sum_le_of_residueChar_mem le {p}
    (fun 𝔭 mem => mem_singleton.2 (hp.pow_eq_iff.1 ((pow_residueDegree 𝔭).trans (mem_filter.1 mem).2)).1) (by simp)

theorem norm_sum_sub_sum_le (le : ∀ 𝔭, ‖a 𝔭‖ ≤ C) (X : ℕ) :
    ‖∑ 𝔭 ∈ smallPrimes F X, a 𝔭 - ∑ p ∈ X.primesLE, sumOfNorm a p‖ ≤ finrank ℚ F * C * √X := by
  rw [sum_congr (f := sumOfNorm a) rfl fun p mem => sumOfNorm_eq (Nat.mem_primesLE.1 mem).1, sum_fiberwise_eq_sum_filter,
    ← sum_filter_add_sum_filter_not (smallPrimes F X) fun 𝔭 => Ideal.absNorm 𝔭.asIdeal ∈ X.primesLE, add_sub_cancel_left]
  refine norm_sum_le_of_residueChar_mem le (Ioc 0 X.sqrt) (fun 𝔭 mem => ?_) (by simpa using nat_sqrt_le_real_sqrt)
  rw [mem_filter, mem_smallPrimes, Nat.mem_primesLE, ← pow_residueDegree] at mem
  have prime := 𝔭.residueChar_prime
  have two : 1 < residueDegree 𝔭 := Nat.lt_of_le_of_ne (residueDegree_pos 𝔭) fun eq => mem.2 ⟨mem.1, by rwa [← eq, pow_one]⟩
  exact mem_Ioc.2 ⟨prime.pos, Nat.le_sqrt'.2 ((Nat.pow_le_pow_right prime.pos two).trans mem.1)⟩

theorem exists_absNorm_eq {L : Type} [Field L] [NumberField L] (i : F →+* L) (h : 0 < Primes.law L p 1) :
    ∃ 𝔭 : HeightOneSpectrum (𝓞 F), Ideal.absNorm 𝔭.asIdeal = p := by
  obtain ⟨𝔓, rfl, acts⟩ := Primes.law_pos_iff.1 h
  obtain ⟨𝔭, comap, char⟩ := exists_eq_comap 𝔓.residueChar_prime (residueChar_mem (𝔓 := 𝔓.asIdeal) ⟨rfl⟩)
    (RingOfIntegers.mapRingHom i)
  let := Ideal.Quotient.field 𝔭.asIdeal
  have := Fact.mk 𝔭.residueChar_prime
  have := charP_quotient 𝔭.residueChar_prime (residueChar_mem (𝔓 := 𝔭.asIdeal) ⟨rfl⟩)
  have dvd := (forall_pow_eq_self_iff (card_residueField 𝔭) 1).1 <| Ideal.Quotient.mk_surjective.forall.2 fun x => by
    rw [← map_pow, eq_comm, Ideal.Quotient.eq, comap, char]
    simpa using acts (RingOfIntegers.mapRingHom i x)
  exact ⟨𝔭, by rw [← pow_residueDegree, Nat.dvd_one.1 dvd, pow_one, char]⟩

variable (F) in
theorem exists_galois : ∃ (L : Type) (_ : Field L) (_ : NumberField L), IsGalois ℚ L ∧ Nonempty (F →+* L) := by
  have key (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] :
      ∃ (L : Type) (_ : Field L) (_ : NumberField L), IsGalois ℚ L ∧ Nonempty (F →+* L) :=
    have : IsAlgClosure ℚ Ω := ⟨‹_›, .trans ℚ F Ω⟩
    ⟨IntermediateField.normalClosure ℚ F Ω, inferInstance, .of_module_finite ℚ _, IsGalois.normalClosure ℚ F Ω, ⟨algebraMap _ _⟩⟩
  exact key (AlgebraicClosure F)

variable (F) in
theorem exists_le_card : ∃ c > 0, ∀ᶠ X : ℕ in atTop, c ≤ log X / X * #(smallPrimes F X) := by
  obtain ⟨L, _, _, _, ⟨i⟩⟩ := exists_galois F
  have density := Primes.hasDensity_law L 1
  obtain ⟨c, pos, lt⟩ := exists_between density.density_pos
  have lim := (density.tendsto_sum_log_between_div le_rfl zero_le_one).comp tendsto_natCast_atTop_atTop
  refine ⟨c, pos, (lim.eventually_const_le (u := c) (by simpa using lt)).mono fun X hX => hX.trans ?_⟩
  rw [Function.comp_apply, zero_mul, one_mul, div_mul_eq_mul_div, ← nsmul_eq_mul']
  gcongr
  rw [← sum_filter_of_ne (p := fun p => 0 < Primes.law L p 1) fun p _ ne =>
    (Primes.law_nonneg L p 1).lt_of_ne' (right_ne_zero_of_mul ne)]
  refine (sum_le_card_nsmul _ _ (log X) fun p mem => ?_).trans (nsmul_le_nsmul_left (log_natCast_nonneg X)
    (card_le_card_of_surjOn (fun 𝔭 => Ideal.absNorm 𝔭.asIdeal) fun p mem => ?_)) <;>
    obtain ⟨hp, -, le⟩ := Primes.mem_between.1 (mem_filter.1 mem).1
  · exact (mul_le_of_le_one_right (log_natCast_nonneg p) (density.le_one p)).trans (log_le_log (mod_cast hp.pos) le)
  · obtain ⟨𝔭, rfl⟩ := exists_absNorm_eq i (mem_filter.1 mem).2
    exact ⟨𝔭, mem_smallPrimes.2 (mod_cast le), rfl⟩

end Density

open Density in
theorem hasNaturalMean_of_hasMean (bounded : ∃ C, ∀ 𝔭, ‖a 𝔭‖ ≤ C) (h : Character.HasMean (sumOfNorm a) 0) :
    HasNaturalMean a 0 := by
  obtain ⟨C, le⟩ := bounded
  obtain ⟨c, pos, many⟩ := exists_le_card F
  have few : Tendsto (fun X : ℕ => finrank ℚ F * C * (log X / √X)) atTop (𝓝 0) := by
    simpa [sqrt_eq_rpow] using ((isLittleO_log_rpow_atTop one_half_pos).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop).const_mul (finrank ℚ F * C)
  have lim : Tendsto (fun X : ℕ => (log X / X) • ∑ 𝔭 ∈ smallPrimes F X, a 𝔭) atTop (𝓝 0) :=
    (tendsto_sum_primesLE (fun _ => norm_sumOfNorm_le le) h).congr_dist <| squeeze_zero (fun _ => dist_nonneg) (fun X => by
      grw [dist_eq_norm', ← smul_sub, norm_smul, norm_sum_sub_sum_le le, norm_of_nonneg (Primes.weight_nonneg X),
        div_eq_mul_inv _ √_, ← sqrt_div_self]
      exact le_of_eq (by ring)) few
  refine hasNaturalMean_iff_smallPrimes.2 (squeeze_zero_norm' (many.mono fun X hX => ?_)
    (by simpa only [norm_zero, zero_div] using lim.norm.div_const c))
  rw [norm_div, Complex.norm_natCast, norm_smul, norm_of_nonneg (Primes.weight_nonneg X),
    ← mul_div_mul_left _ _ (left_ne_zero_of_mul (pos.trans_le hX).ne')]
  gcongr

end FontaineMazurTheory.SatoTate
