import Gln.Reciprocity.FontaineMazur.Character.Cover.Sheets.Defs
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Equidistribution.Main

open MeasureTheory Filter Topology FontaineMazurTheory.Monodromy

namespace FontaineMazurTheory.Character

variable {Λ : DepthSpace} {P : PrimeDepths Λ} {G : Ground Λ} {K : Type} [Group K] [CompactGroup K] {V : Frobenius P K}

theorem integrable_of_continuous {μ : Measure K} [IsFiniteMeasure μ] {F : K → ℝ} (h : Continuous F) : Integrable F μ :=
  h.integrable_of_hasCompactSupport (.of_compactSpace _)

variable (V) in
theorem isProbabilityMeasure_frobenius {p : ℕ} (prime : p.Prime) : IsProbabilityMeasure (V.law p) :=
  ⟨by rw [V.law_univ, if_pos prime]⟩

theorem integral_le_of_rare {μ : Measure K} [IsProbabilityMeasure μ] {F : K → ℝ} (hF : Continuous F) {η C : ℝ}
    (le : ∀ k, F k ≤ η + C) : ∫ k, F k ∂μ ≤ η + μ.real {k | η < F k} * C := by
  have meas : MeasurableSet {k | η < F k} := measurableSet_lt measurable_const hF.measurable
  have int := (integrable_const (μ := μ) C).indicator meas
  refine (integral_mono (integrable_of_continuous hF) ((integrable_const η).add int) fun k => ?_).trans_eq ?_
  · by_cases h : η < F k
    · simpa [h] using le k
    · simpa [h] using not_lt.1 h
  · simp [integral_add (integrable_const η) int, meas]

theorem integral_le_of_hasMean {𝓠 : Filter ℕ} (base : G.HasBaseCurve P) (cover : V.IsCover G 𝓠) {F : K → ℝ} (hF : Continuous F)
    {a : ℕ → ℂ} {m : ℂ} (mean : HasMean a m)
    (le : ∀ ε > (0 : ℝ), ∀ᶠ p : ℕ in atTop, p.Prime → ∫ k, F k ∂V.law p ≤ (a p).re + ε) : ∫ k, F k ≤ m.re := by
  obtain ⟨X, hX, lim⟩ := cover.equidistributed base
  obtain ⟨D, cont, supp, one, nonneg, zero⟩ : ∃ D : ℝ → ℝ, Continuous D ∧ HasCompactSupport D ∧ ∫ u, D u = 1 ∧
      (∀ u, 0 ≤ D u) ∧ ∀ u, 2 ≤ |u| → D u = 0 := by
    let b : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
    refine ⟨b.normed volume, b.continuous_normed, b.hasCompactSupport_normed, b.integral_normed, b.nonneg_normed, fun u h => ?_⟩
    rw [b.normed_def, b.zero_of_le_dist (by simpa using h), zero_div]
  refine le_of_forall_pos_le_add fun ε pos => sub_le_iff_le_add.1 ?_
  have shift (μ : Measure K) [IsProbabilityMeasure μ] : ∫ k, F k - ε ∂μ = ∫ k, F k ∂μ - ε := by
    simp [integral_sub (integrable_of_continuous hF) (integrable_const (μ := μ) ε)]
  have h₁ := lim (fun x => D x.1 * (F x.2 - ε)) (by fun_prop) <| .intro (supp.prod isCompact_univ) fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport (f := D) fun h => hx ⟨h, trivial⟩, zero_mul]
  rw [Measure.volume_eq_prod, integral_prod_mul D fun k => F k - ε, one, one_mul, shift] at h₁
  have h₂ := (Complex.continuous_re.tendsto _).comp ((mean D cont supp).comp hX)
  rw [one, one_smul] at h₂
  obtain ⟨N, hN⟩ := eventually_atTop.1 (le ε pos)
  refine le_of_tendsto_of_tendsto h₁ h₂ ?_
  filter_upwards [(Set.finite_Iio N).eventually_all.2 fun p _ => hX.eventually_ge_atTop (Real.log p + 2)] with n hn
  have far : ∀ᶠ p : ℕ in atTop, D (X n - Real.log p) = 0 :=
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (X n + 2)).mono fun p hp =>
      zero _ (le_abs.2 (.inr (by dsimp at hp; linarith)))
  refine hasSum_le (fun p => ?_) (summable_zero.congr_atTop (far.mono fun p hp => by simp [hp])).hasSum
    (Complex.hasSum_re (summable_zero.congr_atTop (far.mono fun p hp => by simp [hp])).hasSum)
  rcases lt_or_ge p N with small | large
  · simp [zero (X n - Real.log p) (le_abs.2 (.inl (by linarith [hn p small])))]
  split_ifs with prime
  · have := isProbabilityMeasure_frobenius V prime
    rw [Complex.smul_re, integral_const_mul, shift, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith [hN p large prime]) (mul_nonneg (Primes.weight_nonneg p) (nonneg _))
  · simp [Measure.measure_univ_eq_zero.1 ((V.law_univ p).trans (if_neg prime))]

variable {Ω : Type} [Field Ω] [CharZero Ω] {ℓ : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ →+* ℂ} {bad : Finset ℕ}
  {w : (Gal(Ω/ℚ) → PadicAlgCl ℓ) → ℕ} {list : Set (Gal(Ω/ℚ) → PadicAlgCl ℓ)}
  {π : ∀ U : OpenNormalSubgroup Gal(Ω/ℚ), K →* Gal(Ω/ℚ) ⧸ U.toSubgroup} {f : (Gal(Ω/ℚ) → PadicAlgCl ℓ) → K → ℂ}
  {U : OpenNormalSubgroup Gal(Ω/ℚ)}

namespace ReadsList

variable (R : ReadsList σ bad w list G V π f) (hU : inertiaOutside Ω bad ≤ U.toSubgroup)

include R hU

theorem continuous_values : Continuous fun k => (π U k, fun τ : list => f τ k) :=
  .prodMk (continuous_of_continuousAt_one _ (continuousAt_const.congr
    (((R.isOpen U hU).eventually_mem (one_mem _)).mono fun _ hk => (MonoidHom.mem_ker.1 hk).symm)))
    (continuous_pi fun τ => R.continuous τ τ.2)

theorem eventually_integral_mul_le [Fintype list] {Φ : (Gal(Ω/ℚ) ⧸ U.toSubgroup) × (list → ℂ) → ℝ} (hΦ : Continuous Φ) {a : ℕ → ℝ}
    (value : ∀ p (φ : Gal(Ω/ℚ)), IsGoodFrobenius bad p φ → Φ (φ, fun τ => σ (τ.1 φ) / (√p : ℝ) ^ w τ) = a p)
    {e : K → ℝ} (he : Continuous e) {ε : ℝ} (pos : 0 < ε) : ∀ᶠ p : ℕ in atTop, p.Prime →
      ∫ k, Φ (π U k, fun τ => f τ k) * e k ∂V.law p ≤ a p * ∫ k, e k ∂V.law p + ε := by
  have cont := R.continuous_values hU
  obtain ⟨h, eq⟩ : ∃ h : C(K, ℝ), ∀ k, Φ (π U k, fun τ => f τ k) = h k := ⟨⟨_, hΦ.comp cont⟩, fun _ => rfl⟩
  lift e to C(K, ℝ) using he
  obtain ⟨η, hη, small⟩ := exists_pos_mul_lt pos ((1 + 2 * ‖h‖) * ‖e‖)
  have tube : ∀ᶠ z : list → ℂ in 𝓝 0, ∀ k ∈ Set.univ, |h k - Φ (π U k, (fun τ : list => f τ k) - z)| < η :=
    isCompact_univ.eventually_forall_of_forall_eventually fun k _ =>
      ((h.continuous.snd'.sub (hΦ.comp (cont.fst.snd'.prodMk (cont.snd.snd'.sub continuous_fst)))).abs.tendsto
        (0, k)).eventually_lt_const (by simpa [eq])
  obtain ⟨δ, hδ, near⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 tube
  filter_upwards [R.large U hU (min δ (min η 2⁻¹)) (by positivity)] with p hp prime
  have := isProbabilityMeasure_frobenius V prime
  have rare : (V.law p).real {k | η < |h k - a p|} ≤ min η 2⁻¹ := by
    refine (measureReal_mono ?_).trans (hp.trans inf_le_right)
    rintro k (far : η < _) ⟨φ, hφ, image, close⟩
    have := near (x := (fun τ : list => f τ k) - fun τ : list => σ (τ.1 φ) / (√p : ℝ) ^ w τ)
      (mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg hδ.le).2 fun τ => (close τ τ.2).trans inf_le_left)) k trivial
    rw [sub_sub_cancel, image, value p φ hφ] at this
    exact far.not_gt this
  obtain ⟨k₀, hk₀⟩ : ∃ k, |h k - a p| ≤ η := by
    by_contra! all
    norm_num [all] at rare
  have mean := integral_le_of_rare (μ := V.law p) (F := fun k => |h k - a p|) (by fun_prop) (η := η) (C := 2 * ‖h‖) fun k => by
    linarith [abs_sub_le (h k) (h k₀) (a p), show |h k - h k₀| ≤ _ from h.dist_le_two_norm k k₀]
  grw [rare, min_le_left] at mean
  simp only [eq]
  rw [← sub_le_iff_le_add', ← integral_const_mul,
    ← integral_sub (integrable_of_continuous (by fun_prop)) (integrable_of_continuous (by fun_prop))]
  refine (integral_mono (g := fun k => |h k - a p| * ‖e‖) (integrable_of_continuous (by fun_prop))
    (integrable_of_continuous (by fun_prop)) fun k => ?_).trans ?_
  · simp only [← sub_mul]
    exact (le_abs_self _).trans (by rw [abs_mul]; gcongr; exact e.norm_coe_le_norm k)
  · grw [integral_mul_const, mean]
    linarith

end ReadsList

end FontaineMazurTheory.Character
