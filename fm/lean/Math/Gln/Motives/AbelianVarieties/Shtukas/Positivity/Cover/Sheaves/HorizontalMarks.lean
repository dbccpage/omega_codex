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

variable (S) in
def frobLaw (x : ℝ) : Measure (Z S.L.G) := ∑ q ∈ win x, (wt q).toNNReal • (S.law q).map (frobeniusLogPair S q)

instance (x : ℝ) : IsFiniteMeasure (frobLaw S x) := by unfold frobLaw; infer_instance

theorem frobLaw_real (x : ℝ) {A} (h : MeasurableSet A) :
    (frobLaw S x).real A = ∑ q ∈ win x, wt q * (S.law q).real (frobeniusLogPair S q ⁻¹' A) := by
  rw [Measure.real, frobLaw, Measure.finsetSum_apply, ENNReal.toReal_sum fun _ _ => measure_ne_top _ _]
  simp [Measure.map_apply (measurable_frobeniusLogPair _) h, (wt_pos _).le, Measure.real]

theorem curve_inf {M : StageLattice S Ω} (s : Finset Nat.Primes) {K : Nat.Primes → ℝ → M.V} {μ : Nat.Primes → ℝ}
    (h : ∀ q ∈ s, M.Curve (K q) (μ q) 0) : M.Curve (fun u => s.inf fun q => K q (wt q * u)) (∑ q ∈ s, wt q * μ q) 0 := by
  refine ⟨fun u => Finset.inf_induction M.left_top (fun _ a _ => M.left_inf a) fun q m => (h q m).left _,
    fun a b l => Finset.inf_mono_fun fun q m => (h q m).anti (mul_le_mul_of_nonneg_left l (wt_pos q).le), fun u u0 => ?_,
    fun u => Finset.inf_induction (p := (M.ht · ≤ _)) (by simp [M.ht_top]) (fun _ a _ b => by grw [ht_inf, a, b]; simp)
      fun q m => (h q m).ht _⟩
  have := Scaling.gap_le_sum s ⊤ fun q => K q (wt q * u)
  simp only [GaussianFoundations.excess_of_ge₂ le_top, M.total_eq] at this
  rw [sub_le_comm, Finset.sum_mul]
  exact this.trans (Finset.sum_le_sum fun q m => by linarith [(h q m).rank _ (mul_nonneg (wt_pos q).le u0)])

set_option maxHeartbeats 2000000 in
theorem horizontal_setup (M : StageLattice S Ω) {C : ℝ → X.Γ → 𝒲.Flag Ω} {δ c x ε' : ℝ} {n : ℕ} {A : Fin n → Set (Z S.L.G)}
    (big : Large X p δ c x) (hC : SingleIndex.Marks X x ε' 0 C) (le : ε' ≤ δ) (si : ∀ u, X.Simple N.toSubgroup (C u))
    (co : Cores (frobLaw S x) (Icc (Real.log x) (Real.log x + 1 / 2)) (x⁻¹ / 3) (c * (x⁻¹ / 3)) δ A) :
    Nonempty (Setup M C 1 n univ (fun _ => x) δ (x⁻¹ ^ 3) 0) := by
  obtain ⟨x0, ρ0, b1, b2, b3, b4, b5, b6⟩ := big.bounds
  have δ0 := big.δ0
  have δ1 := big.δ1
  generalize x⁻¹ ^ 3 = ρ at *
  obtain ⟨q0, px, w⟩ := big.window x le_rfl
  rw [abs_le] at w
  have good {q} (m : q ∈ win x) := S.good q (large_of_mem q0.le (mem_window_iff₂.1 m))
  have iff (i) (q : Nat.Primes) (g) : cell (A i) (Real.log x + Real.log (q.val / x)) (S.L.φ g) (S.L.κ g) ↔ ⟨logPrime q, g⟩ ∈ A i := by
    rw [co.cell_iff, Real.log_div (prime_pos q).ne' x0.ne', add_sub_cancel, logPrime_eq]
  have mk (q) : Continuous fun g => (⟨logPrime q, g⟩ : Z S.L.G) := by fun_prop
  obtain ⟨e, e0, e1⟩ := exists_pos_mul_lt (half_pos δ0) n
  choose a ha using fun i => nonempty_of_measure_ne_zero (co.small i).2.1
  choose! K cu van using fun i q (m : q ∈ win x) => M.horizontal (good m)
    (by rintro rfl; linarith [(Galois.mem_window.1 (mem_window_iff₂.1 m)).2.2.1])
    ((isClosed_closure (s := S.L.thick (4 * ρ) (A i))).preimage (mk q)) e0
  refine ⟨⟨fun _ _ => ⟨q0, by linarith⟩, fun i u => cell (A i) (Real.log x + Real.log u), fun i u σ => co.measurable ..,
    co.unique (by linarith), fun i => (Real.exp ((a i).t - Real.log x), lift S (a i).g), ?_,
    fun i => (frobLaw S x).real (S.L.thick (c * (x⁻¹ / 3)) (A i)) + e, fun i => (frobLaw S x).real (A i), fun _ => by positivity,
    fun i => le_add_of_le_of_nonneg (measureReal_mono (subset_thick (by linarith))) e0.le, ?_, ?_, _,
    fun i => curve_mono (curve_inf _ (cu i)) ?_, fun i _ => (frobLaw S x).real (A i), fun i z _ => ?_,
    fun i ξ _ => ⟨integrableOn_const (by simp [kappa_period]), by simp [Measure.real, kappa_period, (log_pos p).le]⟩, ?_⟩⟩
  · rintro i u θ u0 ⟨g, e, e', m⟩
    obtain ⟨n1, n2, n3⟩ := ((co.small i).2.2 _ m).2 _ (ha i)
    rw [simple_eq (si u) (θ := θ) (θ' := (θ.1, (lift S (a i).g).2)) rfl (by simp [← (lifts_lift _).2, n3, e'])]
    refine (hC.close _ _ _ _ _ ?_ ?_).trans le
    · rw [← Real.exp_log u0]
      exact abs_exp_sub (by linarith [(co.mem (ha i)).2]) (by linarith [(co.mem m).2]) (by rwa [sub_sub])
    · rw [← e]
      linarith
  · have := co.sum_le (measure_ne_top _ univ) fun _ => subset_univ _
    simp only [frobLaw_real x .univ, preimage_univ, probReal_univ, mul_one] at this
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    linarith
  · have := co.le_sum (measure_ne_top _ _)
    rw [frobLaw_real x (by exact AbelianMotives.Z.measurable_t measurableSet_Icc), Finset.sum_congr (g := wt) rfl fun q m => by
      rw [eq_univ_of_forall (s := frobeniusLogPair S q ⁻¹' _) fun _ => by exact (mem_primeWindow_iff x0).1 m]; simp] at this
    nlinarith only [this, δ0, δ1, w.1]
  · simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [frobLaw_real x (isOpen_thick ..).measurableSet]
    refine add_le_add (Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left ?_ (wt_pos q).le) (mul_le_of_le_one_left e0.le (by linarith))
    exact measureReal_mono fun y h => thick_thick (by linarith) (closure_subset_thick ρ0 h)
  · simp only [iff, pow_one, frobLaw_real x (co.small i).1]
    refine (Finset.sum_congr rfl fun q m => congrArg _ ?_).le
    have mA := (mk q).measurable (co.small i).1
    have := congrArg (·.real ((⟨logPrime q, ·⟩) ⁻¹' A i)) (S.central (good m) z.g)
    simp only [map_measureReal_apply (S.measurable q) mA,
      map_measureReal_apply (((S.measurable q).const_mul z.g).mul_const z.g⁻¹) mA] at this
    exact this.symm
  · intro i z q V h w u _ m mV near hh hw u0 u1
    have w0 := wt_pos q
    have w1 : wt q ≤ 1 := (div_le_one (prime_pos q)).2 (Real.log_le_self (prime_pos q).le)
    have l : (q.val : ℝ) ≤ 3 * x ^ 3 := by
      grw [(Galois.mem_window.1 (mem_window_iff₂.1 m)).2.2.2, exp_le_three (by norm_num), ← b6]
    have hq : h * q.val ≤ δ / 2 := by linarith [mul_le_mul hh.2 l (prime_pos q).le (sq_nonneg _)]
    have hq2 : 2 * (h * q.val) ≤ δ / 2 := by linarith [mul_le_mul hh.2 l (prime_pos q).le (sq_nonneg _)]
    have lq : logPrime q = q.val * wt q := (mul_div_cancel₀ _ (prime_pos q).ne').symm
    have d := mul_le_mul_of_nonneg_left (depth_le z.t u0 u1 hq2 ρ0 (by linarith)) w0.le
    filter_upwards [van i q m (wt q * (u + δ)) ⟨by positivity, (mul_le_of_le_one_left (by positivity) w1).trans u1⟩ _ V h w (Real.exp z.t * wt q * u)
      (over_of_near mV near (by linarith)) hh.1.le ⟨by grw [lq, ← mul_assoc, hq, w1]; linarith [hw.1], hw.2⟩ (by positivity)
      (by rw [lq]; linarith)] with y k b
    refine ((M.sp y _).mono (inf_le_inf_right _ (Finset.inf_le m))).trans (k fun v mv => subset_closure ⟨_, (iff ..).1 b, ?_⟩)
    obtain ⟨-, n2, n3⟩ := near v mv
    refine ⟨by simpa, ?_, by simp [n3]⟩
    simp only [map_mul, map_inv, pow_one]
    refine (dist_triangle _ (S.L.φ z.g * S.L.φ (S.g q y) * (S.L.φ v.g)⁻¹) _).trans_lt ?_
    rw [dist_mul_right, dist_mul_right, dist_mul_left, dist_inv_inv]
    linarith

end ShtukaTheory.Positive.Cover.Sheaves
