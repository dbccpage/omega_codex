import Gln.Reciprocity.FontaineMazur.SatoTate.Statement

noncomputable section

open NumberField IsDedekindDomain Filter Topology Finset

namespace FontaineMazurTheory.SatoTate

variable {F : Type} [Field F] [NumberField F] {a b : HeightOneSpectrum (𝓞 F) → ℂ} {m m' : ℂ}

variable (F) in
theorem finite_primesUpTo (X : ℕ) : (primesUpTo F X).Finite :=
  (Ideal.finite_setOfPred_absNorm_le X).preimage (f := HeightOneSpectrum.asIdeal) fun _ _ _ _ => HeightOneSpectrum.ext

variable (F) in
theorem infinite_primes : Infinite (HeightOneSpectrum (𝓞 F)) := by
  refine .of_not_fintype fun _ => ?_
  obtain ⟨N, pos, dvd⟩ : ∃ N ≠ 0, ∀ 𝔭 : HeightOneSpectrum (𝓞 F), Ideal.absNorm 𝔭.asIdeal ∣ N :=
    ⟨∏ 𝔭 : HeightOneSpectrum (𝓞 F), Ideal.absNorm 𝔭.asIdeal,
      prod_ne_zero_iff.2 fun 𝔭 _ => mt Ideal.absNorm_eq_zero_iff.1 𝔭.ne_bot, fun 𝔭 => dvd_prod_of_mem _ (mem_univ 𝔭)⟩
  have nonunit : algebraMap ℤ (𝓞 F) (N + 1) ∈ nonunits _ := by
    rw [mem_nonunits_iff, isUnit_map_iff, Int.isUnit_iff]
    omega
  obtain ⟨I, max, mem⟩ := exists_max_ideal_of_mem_nonunits nonunit
  have ne : I ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField max (RingOfIntegers.not_isField F)
  have mem' : (N : 𝓞 F) ∈ I := I.mem_of_dvd (Nat.cast_dvd_cast (dvd ⟨I, max.isPrime, ne⟩)) I.absNorm_mem
  exact I.one_notMem (by simpa using I.sub_mem mem mem')

variable (F) in
def smallPrimes (X : ℕ) : Finset (HeightOneSpectrum (𝓞 F)) := (finite_primesUpTo F X).toFinset

@[simp] theorem mem_smallPrimes {X : ℕ} {𝔭 : HeightOneSpectrum (𝓞 F)} :
    𝔭 ∈ smallPrimes F X ↔ Ideal.absNorm 𝔭.asIdeal ≤ X := Set.Finite.mem_toFinset _

theorem coe_smallPrimes (X : ℕ) : ↑(smallPrimes F X) = primesUpTo F X := Set.Finite.coe_toFinset _

variable (F) in
theorem tendsto_smallPrimes : Tendsto (smallPrimes F) atTop atTop :=
  Monotone.tendsto_atTop_finset (fun _ _ le _ mem => mem_smallPrimes.2 ((mem_smallPrimes.1 mem).trans le))
    fun _ => ⟨_, mem_smallPrimes.2 le_rfl⟩

variable (F) in
theorem tendsto_card_smallPrimes : Tendsto (fun X => #(smallPrimes F X)) atTop atTop :=
  have := infinite_primes F
  tendsto_card_atTop_atTop.comp (tendsto_smallPrimes F)

theorem hasNaturalMean_iff_smallPrimes :
    HasNaturalMean a m ↔ Tendsto (fun X => (∑ 𝔭 ∈ smallPrimes F X, a 𝔭) / #(smallPrimes F X)) atTop (𝓝 m) := by
  simp only [HasNaturalMean, ← coe_smallPrimes, finsum_mem_coe_finset, Set.ncard_coe_finset]

def sumOfNorm (a : HeightOneSpectrum (𝓞 F) → ℂ) (p : ℕ) : ℂ :=
  ∑ᶠ 𝔭 ∈ {𝔭 : HeightOneSpectrum (𝓞 F) | Ideal.absNorm 𝔭.asIdeal = p}, a 𝔭

namespace HasNaturalMean

theorem const (c : ℂ) : HasNaturalMean (fun _ : HeightOneSpectrum (𝓞 F) => c) c := by
  refine hasNaturalMean_iff_smallPrimes.2 (tendsto_const_nhds.congr' ?_)
  filter_upwards [(tendsto_card_smallPrimes F).eventually_ne_atTop 0] with X ne
  rw [sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 ne)]

theorem add (h : HasNaturalMean a m) (h' : HasNaturalMean b m') : HasNaturalMean (fun 𝔭 => a 𝔭 + b 𝔭) (m + m') := by
  rw [hasNaturalMean_iff_smallPrimes] at *
  simpa only [sum_add_distrib, add_div] using h.add h'

theorem const_mul (h : HasNaturalMean a m) (c : ℂ) : HasNaturalMean (fun 𝔭 => c * a 𝔭) (c * m) := by
  rw [hasNaturalMean_iff_smallPrimes] at *
  simpa only [← mul_sum, mul_div_assoc] using h.const_mul c

theorem sum {I : Type} {a : I → HeightOneSpectrum (𝓞 F) → ℂ} {m : I → ℂ} (s : Finset I)
    (h : ∀ i ∈ s, HasNaturalMean (a i) (m i)) : HasNaturalMean (fun 𝔭 => ∑ i ∈ s, a i 𝔭) (∑ i ∈ s, m i) := by
  induction s using Finset.cons_induction with
  | empty => exact const 0
  | cons i s _ ih => simpa only [sum_cons] using (h i (mem_cons_self ..)).add (ih fun j hj => h j (mem_cons_of_mem hj))

theorem congr (h : HasNaturalMean a m) (eq : ∀ᶠ 𝔭 in cofinite, a 𝔭 = b 𝔭) : HasNaturalMean b m := by
  obtain ⟨c, hc⟩ : Summable fun 𝔭 => b 𝔭 - a 𝔭 := summable_zero.congr_cofinite (eq.mono fun 𝔭 eq => by simp [eq])
  have zero : HasNaturalMean (fun 𝔭 => b 𝔭 - a 𝔭) (c * 0) := hasNaturalMean_iff_smallPrimes.2 <|
    (Tendsto.comp hc (tendsto_smallPrimes F)).mul (tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_card_smallPrimes F))
  simpa using h.add zero

theorem of_near (h : ∀ ε > 0, ∃ b m', HasNaturalMean b m' ∧ ‖m - m'‖ ≤ ε ∧ ∀ᶠ 𝔭 in cofinite, ‖a 𝔭 - b 𝔭‖ ≤ ε) :
    HasNaturalMean a m := by
  refine hasNaturalMean_iff_smallPrimes.2 (Metric.tendsto_nhds.2 fun ε pos => ?_)
  replace pos : 0 < ε / 3 := by positivity
  obtain ⟨b, m', mean, close, near⟩ := h _ pos
  obtain ⟨b, mean, near⟩ : ∃ b, HasNaturalMean b m' ∧ ∀ 𝔭, ‖a 𝔭 - b 𝔭‖ ≤ ε / 3 :=
    ⟨fun 𝔭 => if ‖a 𝔭 - b 𝔭‖ ≤ ε / 3 then b 𝔭 else a 𝔭, mean.congr (near.mono fun _ le => (if_pos le).symm), fun 𝔭 => by
      by_cases le : ‖a 𝔭 - b 𝔭‖ ≤ ε / 3 <;> simp [le, pos.le]⟩
  filter_upwards [Metric.tendsto_nhds.1 (hasNaturalMean_iff_smallPrimes.1 mean) _ pos] with X hX
  generalize smallPrimes F X = s at hX ⊢
  have le : dist ((∑ 𝔭 ∈ s, a 𝔭) / #s) ((∑ 𝔭 ∈ s, b 𝔭) / #s) ≤ ε / 3 := by
    rw [dist_eq_norm, ← sub_div, ← sum_sub_distrib, norm_div, Complex.norm_natCast]
    refine div_le_of_le_mul₀ (Nat.cast_nonneg _) pos.le ((norm_sum_le_of_le s fun 𝔭 _ => near 𝔭).trans_eq ?_)
    rw [sum_const, nsmul_eq_mul']
  rw [← dist_eq_norm'] at close
  linarith [dist_triangle4 ((∑ 𝔭 ∈ s, a 𝔭) / #s) ((∑ 𝔭 ∈ s, b 𝔭) / #s) m' m]

end HasNaturalMean

end FontaineMazurTheory.SatoTate
