import Gln.Reciprocity.FontaineMazur.Automorphy.Eisenstein.Unfolding
import Gln.Reciprocity.FontaineMazur.Automorphy.Basic.Smoothing
import Gln.Reciprocity.FontaineMazur.Automorphy.Poles.Places

noncomputable section

open Filter Topology MeasureTheory FontaineMazurTheory.Automorphy.Hecke
open Real (log exp)
open AutomorphicRepresentationsGL (dK)
open scoped Classical

set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 100000

namespace FontaineMazurTheory.Automorphy.Eisenstein

variable {K : Type} [Field K] [NumberField K] {n j N : ℕ} {a : Place K → Fin n → ℂ} {θ : ℝ}

theorem eventually_le_log (C : ℝ) : ∀ᶠ N : ℕ in divisible, C ≤ log N :=
  divisible_le_atTop ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop C)

theorem exp_le_pow (hN : 0 < N) {x : ℝ} {c : ℕ} (h : x ≤ c * log N) : exp x ≤ N ^ c :=
  (Real.exp_le_exp.2 h).trans_eq (by rw [Real.exp_nat_mul, Real.exp_log (mod_cast hN)])

variable (K j) in
theorem eventually_abs_degree_le : ∀ᶠ N in divisible, ∀ u ∈ near K j N, |degree u| ≤ 1 := by
  filter_upwards [divisible_le_atTop (eventually_abs_degree_near_le K j one_pos)] with N h u hu
  linarith [h u hu, hu.2]

private theorem exists_le_mean {t : Alg (G K j)} {S A} (mass : HasMass S A t) {Θ Θ₁ : G K j → ℂ} (meas : Measurable Θ)
    (meas₁ : Measurable Θ₁) {M η : ℝ} (hη : 0 ≤ η) (le : ∀ g, ‖Θ₁ g‖ ≤ M) (σ : Measure (G K j)) [IsProbabilityMeasure σ]
    {U : Set (G K j)} (ae : ∀ᵐ u ∂σ, u ∈ U) (close : ∀ x, ∀ r ∈ S, ∀ u ∈ U, ‖Θ (upper x * r * u) - Θ₁ (upper x * r * u)‖ ≤ η) :
    ∃ u ∈ U, (whittaker (act t fun g => Θ (g * u)) 1).re ≤ ‖whittaker (act t fun g => ∫ u, Θ₁ (g * u) ∂σ) 1‖ + A * η := by
  have : IsFiniteMeasure σ := ⟨prob_le_one.trans_lt ENNReal.one_lt_top⟩
  have : SFinite σ := @instSFiniteOfSigmaFinite _ _ σ (IsFiniteMeasure.toSigmaFinite σ)
  obtain ⟨ι, _, c, r, -, -, e⟩ := id mass
  have eq (F g) : act t F g = ∑ i, c i * F (g * r i) := by simp [e, act_point]
  let f (F : G K j → ℂ) (u : G K j) (x : Fin j → Fin j → Adele K) := act t (fun g => F (g * u)) (upper x) * psi K (superSum x)
  have mf {F} (h : Measurable F) : Measurable (Function.uncurry (f F)) := by
    simp only [f, eq]
    exact (Finset.measurable_sum _ fun i _ => (h.comp
      (((continuous_upper.comp continuous_snd).mul_const _).mul continuous_fst).measurable).const_mul _).mul
      ((continuous_psi.comp continuous_superSum).measurable.comp measurable_snd)
  have bound (u x) : ‖f Θ₁ u x‖ ≤ A * M * 1 :=
    norm_mul_le_of_le (mass.norm_act_le ((norm_nonneg _).trans (le 1)) fun _ _ => le _) (norm_psi _).le
  have int : Integrable (Function.uncurry (f Θ₁)) (σ.prod (matrixMeasure K j)) :=
    .of_bound (mf meas₁).aestronglyMeasurable _ (.of_forall fun _ => bound _ _)
  obtain ⟨u, hu, mean⟩ := exists_notMem_null_le_integral int.integral_prod_left.re (ae_iff.1 ae)
  replace hu : u ∈ U := not_not.1 hu
  have swap : ∫ u, ∫ x, f Θ₁ u x ∂matrixMeasure K j ∂σ = whittaker (act t fun g => ∫ u, Θ₁ (g * u) ∂σ) 1 := by
    rw [integral_integral_swap int]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have i (g) : Integrable (fun u => Θ₁ (g * u)) σ :=
      .of_bound (meas₁.comp (continuous_const_mul g).measurable).aestronglyMeasurable _ (.of_forall fun _ => le _)
    simp only [f, eq, integral_mul_const, mul_one]
    rw [integral_finsetSum _ fun _ _ => (i _).const_mul _]
    simp only [integral_const_mul]
  rw [integral_re int.integral_prod_left] at mean
  simp only [Function.uncurry_apply_pair, swap, RCLike.re_to_complex] at mean
  have small (x) : ‖f (Θ - Θ₁) u x‖ ≤ A * η * 1 :=
    norm_mul_le_of_le (mass.norm_act_le hη fun r hr => close x r hr u hu) (norm_psi _).le
  have sum : whittaker (act t fun g => Θ (g * u)) 1 = (∫ x, f Θ₁ u x ∂matrixMeasure K j) + ∫ x, f (Θ - Θ₁) u x ∂matrixMeasure K j := by
    rw [← integral_add (.of_bound (mf meas₁).of_uncurry_left.aestronglyMeasurable _ (.of_forall (bound u)))
      (.of_bound (mf (F := Θ - Θ₁) (meas.sub meas₁)).of_uncurry_left.aestronglyMeasurable _ (.of_forall small))]
    simp only [whittaker, f, eq, ← add_mul, ← Finset.sum_add_distrib, ← mul_add, Pi.sub_apply, add_sub_cancel, mul_one]
  refine ⟨u, hu, sum ▸ add_le_add (mean.trans (Complex.re_le_norm _)) ((Complex.re_le_norm _).trans ?_)⟩
  simpa using norm_integral_le_of_norm_le_const (μ := matrixMeasure K j) (.of_forall small)

theorem rough_pairing (h : SmallPairing a j θ) (ha : IsUnitary a) (hθ : 0 < θ) : ∃ c₀ : ℕ, ∀ c : ℕ, ∃ C : ℕ, ∀ B : ℕ,
    ∀ᶠ N : ℕ in divisible, ∀ Θ : G K j → ℂ, ∀ M > 0, ∀ η ≥ 0, Measurable Θ → IsAutomorphic Θ → OfLevel N Θ →
    (∀ g, Θ g ≠ 0 → c₀ * log N ≤ degree g ∧ degree g ≤ c * log N) →
    (∀ g, Tame (C * log N) g → ‖Θ g‖ ≤ M ∧ (¬SlopesLE (θ / 2 * degree g) g → ‖Θ g‖ ≤ η)) →
    ∃ y ∈ near K j (N ^ 3), (∀ v, component v y = 1) ∧ (whittaker (raise (off N a) Θ) y).re ≤ M / N ^ B + N ^ C * η := by
  obtain ⟨c₀, h⟩ := h
  obtain ⟨c₁, pos₁, smooth⟩ := Smoothing.exists_measure K j
  obtain ⟨c₂, hc₂⟩ := exists_nat_ge (6 * dK K / θ)
  obtain ⟨C₁, mass⟩ := exists_hasMass_weighted K j n
  refine ⟨c₀ * (3 * c₁) + c₂ + 2, fun c => ⟨3 * dK K * (c + 3) + C₁ * (c + 2), fun B => ?_⟩⟩
  obtain ⟨m, h⟩ := h B (c + 1)
  filter_upwards [(tendsto_pow_divisible (c := 3 * c₁) (by omega)).eventually h,
    (tendsto_pow_divisible three_ne_zero).eventually (smooth m), eventually_ge_nat (j + 2), eventually_le_log 1,
    eventually_abs_degree_le K j] with N h ⟨σ, _, ae, osc⟩ hN hL flat Θ M hM η hη meas aut level deg size
  have N0 : 0 < N := by omega
  have sub : near K j (N ^ 3) ⊆ near K j N := near_anti (dvd_pow_self _ three_ne_zero) (by positivity)
  have sub' : near K j N ⊆ ball K j N := near_subset_ball (by omega) (by omega)
  set C := 3 * dK K * (c + 3) + C₁ * (c + 2) with hC
  let S := {g | η < ‖Θ g‖} ∩ interior {g : G K j | Tame (C * log N) g}
  have meas₁ : Measurable (S.indicator Θ) :=
    meas.indicator ((measurableSet_lt measurable_const meas.norm).inter measurableSet_interior)
  have le (g) : ‖S.indicator Θ g‖ ≤ M := by
    rw [Set.indicator_apply]; split_ifs with h
    exacts [(size g (interior_subset h.2 :)).1, by simpa using hM.le]
  have stable (γ) {g} (h : g ∈ S) : rat K γ * g ∈ S := ⟨by simpa only [Set.mem_setOf_eq, aut γ] using h.1,
    (isOpenMap_mul_left (rat K γ)).mapsTo_interior (fun _ h => Tame.rat_mul h γ) h.2⟩
  have aut₁ (γ g) : S.indicator Θ (rat K γ * g) = S.indicator Θ g :=
    Set.indicator_eq_indicator ⟨fun h => by simpa using stable γ⁻¹ h, stable γ⟩ (aut γ g)
  have supp (g) (ne : ∫ u, S.indicator Θ (g * u) ∂σ ≠ 0) :
      c₀ * (3 * c₁ * log N) ≤ degree g ∧ degree g ≤ (c + 1) * log N ∧ SlopesLE (θ * degree g) g := by
    obtain ⟨u, ne, hu⟩ := ((not_eventually.1 (mt integral_eq_zero_of_ae ne)).and_eventually ae).exists
    obtain ⟨mem, ne⟩ := Set.indicator_apply_ne_zero.1 ne
    obtain ⟨d₁, d₂⟩ := deg _ ne
    obtain ⟨u₁, u₂⟩ := abs_le.1 (flat u (sub hu))
    rw [degree_mul] at d₁ d₂
    push_cast at d₁
    have p₁ : 0 ≤ c₂ * log N := by positivity
    have p₂ : 0 ≤ c₀ * (3 * c₁) * log N := by positivity
    refine ⟨by linarith, by linarith, ((not_imp_comm.1 (size _ (interior_subset mem.2 :)).2 (not_le.2 mem.1)).of_mul_ball
      (sub' (sub hu)) (by omega)).mono ?_⟩
    rw [degree_mul]
    have : c₂ * log N ≤ degree g - degree u := by linarith
    nlinarith [(div_le_iff₀ hθ).1 hc₂]
  have one₁ : (1 : ℝ) ≤ 3 * c₁ := by norm_cast; omega
  replace h := h (fun g => (M : ℂ)⁻¹ * ∫ u, S.indicator Θ (g * u) ∂σ) (fun γ g => by simp only [mul_assoc, aut₁])
    (pow_mul N 3 c₁ ▸ (osc _ M meas₁ le).normalize) fun g ne => by
      obtain ⟨a, b, s⟩ := supp g (right_ne_zero_of_mul ne)
      push_cast [Real.log_pow]
      exact ⟨a, b.trans (by gcongr _ * ?_; nlinarith), s⟩
  rw [Poles.off_pow (by omega), funext (raise_const_mul _ _ _), whittaker_const_mul, norm_mul, norm_inv,
    Complex.norm_of_nonneg hM.le, inv_mul_le_iff₀ hM] at h
  replace mass := mass N (off N a) 1 1 ((c + 1) * log N) (omits_off N a) (norm_off_le (fun v i => (ha v i).le) N) (by simp) (by positivity)
  obtain ⟨u, hu, mean⟩ := exists_le_mean mass meas meas₁ hη le σ ae fun x r hr u hu => by
    obtain ⟨D, D0, hD, mem⟩ := exists_mem_ball_of_integral hr.2.1 (displacement_eq_zero.2 hr.1.1)
    have inside : upper x * r * u ∈ interior {g : G K j | Tame (C * log N) g} := by
      rw [mem_interior_iff_mem_nhds]
      filter_upwards [eventually_inv_mul_mem_near N0 (upper x * r * u)] with g hg
      have t := tame_upper_mul (mul_mem_ball (mul_mem_ball mem (sub' (sub hu))) (sub' hg))
        (le_trans (by omega) (Nat.le_mul_of_pos_left N (by positivity))) x
      rw [← mul_assoc, ← mul_assoc _ r, mul_inv_cancel_left] at t
      refine t.mono ?_
      push_cast [hC]
      grw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), hD, Real.log_exp, hr.2.2.1.2]
      linarith [show 0 ≤ C₁ * (c + 2) * log N by positivity]
    rw [Set.indicator_apply]; split_ifs with h
    exacts [by simpa, by simpa using not_lt.1 fun k => h ⟨k, inside⟩]
  obtain ⟨y, inf, one⟩ := exists_infinite_eq (infinite u)
  have hy : y ∈ near K j (N ^ 3) := ⟨hasLevel_of_components one, displacement_congr inf ▸ hu.2⟩
  have same (g) : Θ (g * u) = Θ (g * y) := by
    simpa [mul_assoc] using level _ ((sub hy).1.symm.mul (sub hu).1) (by simp [inf]) (g * y)
  refine ⟨y, hy, one, le_of_eq_of_le (congrArg _ (integral_congr_ae (.of_forall fun x => congrArg (· * _) ?_)))
    (mean.trans (add_le_add (le_of_eq_of_le (congrArg _ (integral_congr_ae (.of_forall fun x => congrArg (· * _) ?_))) (h.trans ?_)) ?_))⟩
  · rw [raise_eq_act (x := (c + 1) * log N) (fun g ne => (deg g ne).2) _ (by
      rw [degree_mul, degree_upper]; linarith [(abs_le.1 (flat y (sub hy))).1]),
      act_right (weighted_mem (omits_off N a) _ _) level.isSpherical (mem_unitsOff_of_hasLevel hy.1)]
    simp only [same, mul_one]
  · exact (raise_eq_act (fun g ne => (supp g ne).2.1) _ (by simp)).symm
  · rw [div_eq_mul_inv]; gcongr; exact Nat.le_self_pow (by omega) N
  · rw [one_mul]
    refine mul_le_mul_of_nonneg_right (exp_le_pow N0 ?_) hη
    push_cast [hC]
    nlinarith [show 0 ≤ 3 * dK K * (c + 3) * log N by positivity, C₁.cast_nonneg (α := ℝ)]

end FontaineMazurTheory.Automorphy.Eisenstein
