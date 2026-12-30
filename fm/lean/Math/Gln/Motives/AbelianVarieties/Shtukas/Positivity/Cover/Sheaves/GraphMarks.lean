import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Cover.Sheaves.Cores
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ShtukaTheory.Positive.Cover.Sheaves
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Set Filter
open AbelianMotives (Z kappa logPrime QGroup)

variable {𝒲 : HeightedPlaceSystem} {X : Colours 𝒲} {k : ℕ} {p : Nat.Primes} {N : OpenNormalSubgroup GalQ} {S : Stage X k p N}
  {Ω : Type} [Finite Ω] [Nonempty Ω]

theorem mean_seen {A : Set (Z S.L.G)} (m : MeasurableSet A) (fin : kappa S.L.G A ≠ ⊤) (T : Finset Nat.Primes) {ξ b : ℝ}
    (h : ∀ y ∈ A, b ≤ ∑ q ∈ T with y.t + logPrime q ∈ Ico ξ (ξ + logPrime p), wt q) :
    let f z := ∑ q ∈ T, wt q * (S.law q).real {y | z * (frobeniusLogPair S q y)⁻¹ ∈ A}
    IntegrableOn f (S.L.period p ξ) (kappa S.L.G) ∧ b * (kappa S.L.G).real A ≤ ∫ z in S.L.period p ξ, f z ∂kappa S.L.G := by
  have : IsFiniteMeasure ((kappa S.L.G).restrict (S.L.period p ξ)) := isFiniteMeasure_restrict.2 (by simp [kappa_period])
  have := isFiniteMeasure_restrict.2 fin
  have mE (q) : MeasurableSet {a : Z S.L.G × S.Pl q | a.1 * (frobeniusLogPair S q a.2)⁻¹ ∈ A} :=
    measurable_fst.mul ((measurable_frobeniusLogPair q).comp measurable_snd).inv m
  have int (q) : IntegrableOn (fun z => (S.law q).real {y | z * (frobeniusLogPair S q y)⁻¹ ∈ A}) (S.L.period p ξ) (kappa S.L.G) :=
    Integrable.of_bound (measurable_measure_prodMk_left (mE q)).ennreal_toReal.aestronglyMeasurable 1 (.of_forall fun _ => by
      rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  let V (q) : Set (Z S.L.G) := {y | y.t + logPrime q ∈ Ico ξ (ξ + logPrime p)}
  have mV (q) : MeasurableSet (V q) := AbelianMotives.Z.measurable_t.add_const _ measurableSet_Ico
  have e (q) : ∫ z in S.L.period p ξ, (S.law q).real {y | z * (frobeniusLogPair S q y)⁻¹ ∈ A} ∂kappa S.L.G =
      ∫ y in A, (V q).indicator 1 y ∂kappa S.L.G := by
    rw [integral_indicator_one (mV q)]
    refine (integral_toReal (measurable_measure_prodMk_left (mE q)).aemeasurable (.of_forall fun _ => measure_lt_top ..)).trans
      (congrArg _ ?_)
    rw [← Measure.prod_apply (mE q), Measure.prod_apply_symm (mE q), lintegral_congr (g := fun _ => (kappa S.L.G).restrict A (V q))]
    · simp
    intro y
    rw [Measure.restrict_apply (measurable_prodMk_right (mE q)), Measure.restrict_apply (mV q),
      ← measure_preimage_mul_right _ (frobeniusLogPair S q y)]
    congr 1
    ext z
    simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, mul_inv_cancel_right]
    exact and_comm
  have iV (q) : Integrable ((V q).indicator (1 : Z S.L.G → ℝ)) ((kappa S.L.G).restrict A) := (integrable_const (1 : ℝ)).indicator (mV q)
  refine ⟨integrable_finsetSum _ fun q _ => (int q).const_mul _, ?_⟩
  rw [integral_finsetSum _ fun q _ => (int q).const_mul _]
  simp only [integral_const_mul, e]
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ fun q _ => (iV q).const_mul _, mul_comm, ← smul_eq_mul, ← setIntegral_const]
  refine setIntegral_mono_on (integrable_const _) (integrable_finsetSum _ fun q _ => (iV q).const_mul _) m fun y k => (h y k).trans_eq ?_
  rw [Finset.sum_filter]
  simp [indicator_apply, V]

set_option maxHeartbeats 2000000 in
theorem graph_setup (M : StageLattice S Ω) {C : ℝ → X.Γ → 𝒲.Flag Ω} {δ c R ε' H x s : ℝ} {n : ℕ} {A : Fin n → Set (Z S.L.G)}
    (big : Large X p δ c R) (hC : SingleIndex.Marks X R ε' H C) (le : ε' ≤ δ) (si : ∀ u, X.Simple N.toSubgroup (C u))
    (hx : x ∈ Icc R (Real.exp R)) (s0 : 0 < s)
    (co : Cores (kappa S.L.G) (Icc (Real.log (s / x) - 1 / 2) (Real.log (s / x))) (R⁻¹ / 3) (c * (R⁻¹ / 3)) δ A) :
    Nonempty (Setup M C 0 n (Icc (Real.log s) (Real.log s + R ^ 3)) (fun ξ => Real.exp ξ / s * x) δ (R⁻¹ ^ 3)
      (Real.exp (Real.log (s / x) + 1 / 4) * S.L.unit * (S.L.E / R⁻¹ ^ 3) ^ k)) := by
  obtain ⟨R0, ρ0, b1, b2, b3, b4, b5, b6⟩ := big.bounds
  have δ0 := big.δ0
  have δ1 := big.δ1
  have x0 := R0.trans_le hx.1
  have eξ := Real.log_div s0.ne' x0.ne'
  have lx := (Real.log_le_iff_le_exp x0).2 hx.2
  generalize Real.log (s / x) = ξ₀ at *
  generalize R⁻¹ ^ 3 = ρ at *
  have w0 (ξ) : 0 < Real.exp ξ / s * x := by positivity
  have lw (ξ) : Real.log (Real.exp ξ / s * x) = ξ - ξ₀ := by
    rw [Real.log_mul (by positivity) x0.ne', Real.log_div (by positivity) s0.ne', Real.log_exp]; linarith
  have wi {ξ} (h : Real.log s ≤ ξ) := big.window (Real.exp ξ / s * x)
    (hx.1.trans (le_mul_of_one_le_left x0.le ((one_le_div s0).2 ((Real.log_le_iff_le_exp s0).1 h))))
  have iff (i) (z : Z S.L.G) (q) (y : S.Pl q) : cell (A i) (ξ₀ - Real.log (q.val / (Real.exp z.t / s * x)))
      (S.L.φ (z.g ^ 0 * S.g q y * z.g⁻¹))⁻¹ (S.L.κ (z.g ^ 0 * S.g q y * z.g⁻¹))⁻¹ ↔ z * (frobeniusLogPair S q y)⁻¹ ∈ A i := by
    rw [← map_inv, ← map_inv, co.cell_iff, Real.log_div (prime_pos q).ne' (w0 _).ne', lw]
    refine iff_of_eq (congrArg (· ∈ A i) (AbelianMotives.Z.ext ?_ (by simp [frobeniusLogPair])))
    simp only [AbelianMotives.Z.t_mul, AbelianMotives.Z.t_inv, frobeniusLogPair, logPrime_eq]; ring
  have band {r i y} (h : y ∈ S.L.thick r (A i)) : y.t ∈ Icc (ξ₀ - 1 / 2 - r) (ξ₀ + r) := by
    obtain ⟨z, m, k, -⟩ := h
    obtain ⟨_, _⟩ := co.mem m
    rw [abs_lt] at k
    constructor <;> linarith
  have vol (a b : ℝ) : kappa S.L.G {z | z.t ∈ Icc a b} = .ofReal (b - a) := by rw [kappa_band_eq_volume _ measurableSet_Icc, Real.volume_Icc]
  have fin (a b : ℝ) := (vol a b).trans_ne ENNReal.ofReal_ne_top
  choose a ha using fun i => nonempty_of_measure_ne_zero (co.small i).2.1
  have ov (i) : S.L.Over (ξ₀ + 1 / 4 - 1) (ξ₀ + 1 / 4) (S.L.thick (2 * ρ) (A i)) :=
    ⟨(isOpen_thick ..).measurableSet, fun y h => ⟨by linarith [(band h).1], by linarith [(band h).2]⟩⟩
  choose K cu van using fun i => M.plainSubspaceCondition (ov i)
    (fun y ⟨y', m, k⟩ z ⟨z', m', k'⟩ => k.2.2.trans ((((co.small i).2.2 _ m').2 _ m).2.2.trans k'.2.2.symm)) ⟨ρ0, by linarith⟩
  obtain ⟨T, hT⟩ : ∃ T : Finset Nat.Primes, ∀ q, logPrime q ≤ R + R ^ 3 + 1 → q ∈ T :=
    ⟨(Finset.Iic ⌊Real.exp (R + R ^ 3 + 1)⌋₊).subtype _, fun q h => Finset.mem_subtype.2 (Finset.mem_Iic.2
      (Nat.le_floor ((Real.log_le_iff_le_exp (prime_pos q)).1 h)))⟩
  refine ⟨⟨fun ξ h => ⟨(wi h.1).1, by linarith [(abs_le.1 (wi h.1).2.2).2]⟩,
    fun i u γ σ => cell (A i) (ξ₀ - Real.log u) γ⁻¹ σ⁻¹, fun i u σ => measurable_inv (co.measurable ..), co.unique (by linarith),
    fun i => (Real.exp (ξ₀ - (a i).t), (lift S (a i).g)⁻¹), ?_, fun i => (kappa S.L.G).real (S.L.thick (c * (R⁻¹ / 3)) (A i)),
    fun i => (1 - δ) * (kappa S.L.G).real (A i), fun _ => measureReal_nonneg, fun i => ?_, ?_, ?_, K,
    fun i => curve_mono (cu i) (measureReal_mono (thick_thick (by linarith)) (measure_ne_top_of_subset (fun _ => band) (fin _ _))),
    fun i z => ∑ q ∈ T, wt q * (S.law q).real {y | z * (frobeniusLogPair S q y)⁻¹ ∈ A i}, fun i z hz => ?_, fun i ξ h => ?_, ?_⟩⟩
  · rintro i u θ u0 ⟨g, e, e', m⟩
    obtain ⟨n1, n2, n3⟩ := ((co.small i).2.2 _ m).2 _ (ha i)
    rw [simple_eq (si u) (θ := θ) (θ' := (θ.1, (lift S (a i).g).2⁻¹)) rfl (by simp [← (lifts_lift _).2, n3, e'])]
    refine (hC.close _ _ _ _ _ ?_ ?_).trans le
    · rw [← Real.exp_log u0]
      refine abs_exp_sub (by linarith [(co.mem (ha i)).1]) (by linarith [(co.mem m).1]) (lt_of_eq_of_lt ?_ n1)
      rw [abs_sub_comm]; congr 1; ring
    · rw [← dist_inv_inv, ← e]
      simp only [lift, inv_inv]
      linarith
  · exact (mul_le_of_le_one_left measureReal_nonneg (by linarith)).trans
      (measureReal_mono (subset_thick (by linarith)) (measure_ne_top_of_subset (fun _ => band) (fin _ _)))
  · refine (co.sum_le (fin _ _) fun _ _ => band).trans ?_
    rw [Measure.real, vol, ENNReal.toReal_ofReal] <;> linarith
  · have := co.le_sum (fin _ _)
    rw [Measure.real, vol, ENNReal.toReal_ofReal (by linarith), sub_sub_cancel] at this
    rw [← Finset.mul_sum]
    nlinarith only [this, δ0, δ1]
  · simp only [iff]
    refine (Finset.sum_subset (fun q m => hT q ?_) fun q _ n => ?_).ge
    · linarith [((mem_primeWindow_iff (w0 _)).1 m).2, lw z.t, hz.2]
    · rw [eq_empty_of_forall_notMem (s := {y | z * (frobeniusLogPair S q y)⁻¹ ∈ A i}) fun y m => n ?_]
      · simp
      have : z.t + -logPrime q ∈ Icc _ _ := co.mem m
      rw [mem_primeWindow_iff (w0 _), lw]
      constructor <;> linarith [this.1, this.2]
  · rw [← mul_assoc, mul_comm (logPrime p)]
    refine mean_seen (co.small i).1 (measure_ne_top_of_subset (fun _ => co.mem) (fin _ _)) T fun y m => ?_
    obtain ⟨_, _⟩ := co.mem m
    refine big.period (ξ - y.t) (by linarith [(h ⟨le_rfl, by linarith [log_pos p]⟩).1, Real.log_le_log R0 hx.1]) _ fun q k => ?_
    have : y.t + logPrime q ∈ Ico ξ (ξ + logPrime p) := ⟨by linarith [k.1], by linarith [k.2]⟩
    exact Finset.mem_filter.2 ⟨hT q (by linarith [(h this).2]), this⟩
  · intro i z q V h w u hz m mV near hh hw u0 u1
    filter_upwards [M.cross (S.good q (large_of_mem (wi hz.1).1.le (mem_window_iff₂.1 m)))] with y cross b
    have l : logPrime q ≤ 3 * R ^ 3 := by linarith [((mem_primeWindow_iff (w0 _)).1 m).2, lw z.t, hz.2, big.one]
    have w0 := wt_pos q
    refine le_trans ((M.sp y _).mono (inf_le_inf_right _ ((van i _ ⟨by linarith, u1⟩).trans
      (M.ker_anti (ov i) (measurable_mul_const _ mV) (fun v k => ⟨_, (iff ..).1 b, ?_⟩) (by linarith) le_rfl))))
      (cross _ V (-1) h (u + δ) _ w (over_of_near mV near (by linarith)) hh.1.le
        ⟨by linarith [mul_le_mul hh.2 l (log_pos q).le (sq_nonneg _), hw.1], hw.2⟩ (by positivity) ?_)
    · simpa [frobeniusLogPair] using near_mul (near _ k) (frobeniusLogPair S q y)⁻¹
    · have := depth_le (a := h) z.t u0 u1 (by nlinarith only [hh.2, ρ0, b1, b2, δ1]) ρ0 (by linarith)
      grw [min_eq_right (by simpa using (log_pos q).le), mul_right_comm, this]
      simp only [Int.cast_neg, Int.cast_one, neg_one_mul, Real.exp_add, Real.exp_neg, logPrime_eq, Real.exp_log (prime_pos q), wt]
      exact le_of_eq (by ring)

end ShtukaTheory.Positive.Cover.Sheaves
