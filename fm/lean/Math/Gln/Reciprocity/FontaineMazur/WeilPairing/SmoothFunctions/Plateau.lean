import Gln.Reciprocity.FontaineMazur.WeilPairing.SmoothFunctions.Basic

noncomputable section

open MeasureTheory Real Set Filter Topology
open scoped ContDiff

namespace FontaineMazurTheory.Weil

variable {a b w u C : ℝ} {D : ℝ → ℝ}

def plateau (w a b u : ℝ) : ℝ := smoothTransition ((u - a) / w) - smoothTransition ((u - b) / w)

@[simp] theorem plateau_self (w a : ℝ) : plateau w a a = 0 := by ext; simp [plateau]

theorem plateau_add_plateau (w a b c : ℝ) : plateau w a b + plateau w b c = plateau w a c := by
  ext; simp [plateau]

theorem sum_plateau (w : ℝ) (t : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, plateau w (t i) (t (i + 1)) = plateau w (t 0) (t n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, plateau_add_plateau]

theorem translate_plateau (c w a b : ℝ) :
    translate c (plateau w a b) = plateau w (a + c) (b + c) := by
  ext; simp [plateau, sub_sub, add_comm]

theorem plateau_mono (hw : 0 < w) {a' b' : ℝ} (ha : a' ≤ a) (hb : b ≤ b') :
    plateau w a b ≤ plateau w a' b' := fun _ =>
  sub_le_sub (smoothTransition.monotone (by gcongr)) (smoothTransition.monotone (by gcongr))

theorem plateau_nonneg (hw : 0 < w) (h : a ≤ b) : 0 ≤ plateau w a b := by
  simpa using plateau_mono hw (le_refl a) h

theorem abs_plateau_le (w a b u : ℝ) : |plateau w a b u| ≤ 1 :=
  abs_sub_le_of_nonneg_of_le (smoothTransition.nonneg _) (smoothTransition.le_one _)
    (smoothTransition.nonneg _) (smoothTransition.le_one _)

theorem plateau_le_one (w a b u : ℝ) : plateau w a b u ≤ 1 := le_of_abs_le (abs_plateau_le ..)

theorem smoothTransition_div_of_le (hw : 0 < w) (h : u ≤ a) : smoothTransition ((u - a) / w) = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le)

theorem smoothTransition_div_of_ge (hw : 0 < w) (h : a + w ≤ u) :
    smoothTransition ((u - a) / w) = 1 :=
  smoothTransition.one_of_one_le ((one_le_div hw).2 (by linarith))

theorem plateau_eq_one (hw : 0 < w) (ha : a + w ≤ u) (hb : u ≤ b) : plateau w a b u = 1 := by
  rw [plateau, smoothTransition_div_of_ge hw ha, smoothTransition_div_of_le hw hb, sub_zero]

theorem plateau_of_le (hw : 0 < w) (h : a ≤ b) (hu : u ≤ a) : plateau w a b u = 0 := by
  rw [plateau, smoothTransition_div_of_le hw hu, smoothTransition_div_of_le hw (hu.trans h),
    sub_self]

theorem plateau_of_ge (hw : 0 < w) (h : a ≤ b) (hu : b + w ≤ u) : plateau w a b u = 0 := by
  rw [plateau, smoothTransition_div_of_ge hw hu, smoothTransition_div_of_ge hw (by linarith),
    sub_self]

theorem block_le_plateau (hw : 0 < w) (h : a ≤ b) : block (a + w) b ≤ plateau w a b := fun u => by
  rw [block_apply]
  split_ifs with hu
  exacts [(plateau_eq_one hw hu.1.le hu.2).ge, plateau_nonneg hw h u]

theorem plateau_le_block (hw : 0 < w) (h : a ≤ b) : plateau w a b ≤ block a (b + w) := fun u => by
  rw [block_apply]
  split_ifs with hu
  · exact plateau_le_one ..
  obtain le | lt := le_or_gt u a
  exacts [(plateau_of_le hw h le).le, (plateau_of_ge hw h (by grind)).le]

@[fun_prop] theorem contDiff_plateau (w a b : ℝ) : ContDiff ℝ ∞ (plateau w a b) := by
  unfold plateau; fun_prop

@[fun_prop] theorem continuous_plateau (w a b : ℝ) : Continuous (plateau w a b) :=
  (contDiff_plateau w a b).continuous

theorem isTest_plateau (hw : 0 < w) (a b : ℝ) : IsTest (plateau w a b) := by
  refine .of_eq_zero (a := min a b) (b := max a b + w) (contDiff_plateau w a b)
    (fun u hu => ?_) fun u hu => ?_
  · rw [plateau, smoothTransition_div_of_le hw, smoothTransition_div_of_le hw] <;> grind
  · rw [plateau, smoothTransition_div_of_ge hw, smoothTransition_div_of_ge hw] <;> grind

theorem variationLE_plateau (hw : 0 < w) (a b : ℝ) : VariationLE 2 (plateau w a b) := by
  have h (a : ℝ) : VariationLE (1 - 0) fun u => smoothTransition ((u - a) / w) :=
    .of_monotone (fun _ _ _ => smoothTransition.monotone (by gcongr))
      fun _ => ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  exact ((h a).sub (h b)).mono (by norm_num)

theorem deg_plateau (hw : 0 < w) (h : a ≤ b) : deg (plateau w a b) = b - a := by
  let f (u : ℝ) := smoothTransition (u / w)
  have hf : Continuous f := by fun_prop
  have low : ∫ u in a - b..0, f u = ∫ _ in a - b..0, (0 : ℝ) :=
    intervalIntegral.integral_congr fun u hu => by
      simpa [f] using smoothTransition_div_of_le hw (a := 0) (u := u) (by grind [mem_uIcc])
  have high : ∫ u in w..b + w - a, f u = ∫ _ in w..b + w - a, (1 : ℝ) :=
    intervalIntegral.integral_congr fun u hu => by
      simpa [f] using smoothTransition_div_of_ge hw (a := 0) (u := u) (by grind [mem_uIcc])
  calc _ = ∫ u in a..b + w, f (u - a) - f (u - b) := by
        refine (intervalIntegral.integral_eq_integral_of_support_subset fun u hu => ?_).symm
        exact ⟨not_le.1 fun le => hu (plateau_of_le hw h le),
          le_of_not_ge fun le => hu (plateau_of_ge hw h le)⟩
    _ = (∫ u in (0 : ℝ)..b + w - a, f u) - ∫ u in a - b..w, f u := by
        rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _)]
        simp [intervalIntegral.integral_comp_sub_right f]
    _ = b - a := by
        rw [intervalIntegral.integral_interval_sub_interval_comm' (hf.intervalIntegrable _ _)
          (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _), low, high]
        simp
        ring

theorem exists_abs_iteratedDeriv_smoothTransition_le (k : ℕ) :
    ∃ K, ∀ u, |iteratedDeriv k smoothTransition u| ≤ K := by
  obtain _ | k := k
  · exact ⟨1, fun u => by simp [abs_of_nonneg (smoothTransition.nonneg u), smoothTransition.le_one]⟩
  have h : IsTest (deriv smoothTransition) := by
    refine .of_eq_zero (a := 0) (b := 1) (contDiff_infty_iff_deriv.1 smoothTransition.contDiff).2
      (fun u hu => ?_) fun u hu => ?_
    · exact (EventuallyEq.deriv_eq <| (eventually_le_nhds hu).mono
        fun _ => smoothTransition.zero_of_nonpos).trans (deriv_const u 0)
    · exact (EventuallyEq.deriv_eq <| (eventually_ge_nhds hu).mono
        fun _ => smoothTransition.one_of_one_le).trans (deriv_const u 1)
  simpa [iteratedDeriv_succ'] using (h.iteratedDeriv k).exists_abs_le

theorem exists_abs_iteratedDeriv_plateau_le (n : ℕ) :
    ∃ K > 0, ∀ k ≤ n, ∀ w > 0, ∀ a b u, |iteratedDeriv k (plateau w a b) u| ≤ K / w ^ k := by
  obtain ⟨K, pos, hK⟩ := exists_common_bound (g := fun _ => 1)
    (f := fun k u => |iteratedDeriv k smoothTransition u|) (by simp)
    (by simpa using exists_abs_iteratedDeriv_smoothTransition_le) n
  refine ⟨2 * K, by positivity, fun k hk w hw a b u => ?_⟩
  have one (a : ℝ) : |iteratedDeriv k (fun u => smoothTransition ((u - a) / w)) u| ≤ K / w ^ k := by
    simp only [div_eq_inv_mul]
    rw [iteratedDeriv_comp_sub_const k (fun u => smoothTransition (w⁻¹ * u)),
      iteratedDeriv_comp_const_mul smoothTransition.contDiff, abs_mul,
      abs_of_pos (by positivity), inv_pow]
    grw [hK k hk, mul_one]
  have smooth (a : ℝ) : ContDiffAt ℝ k (fun u => smoothTransition ((u - a) / w)) u :=
    (smoothTransition.contDiff.comp (by fun_prop)).contDiffAt
  unfold plateau
  rw [iteratedDeriv_fun_sub (smooth a) (smooth b)]
  grw [abs_sub, one a, one b]
  exact le_of_eq (by ring)

theorem exists_test_deg_eq_one (h : a < b) :
    ∃ g, IsTest g ∧ 0 ≤ g ∧ deg g = 1 ∧ (∀ u ≤ a, g u = 0) ∧ ∀ u, b ≤ u → g u = 0 := by
  obtain ⟨w, hw, rfl⟩ : ∃ w > 0, b = a + w + w := ⟨(b - a) / 2, by linarith, by ring⟩
  have le : a ≤ a + w := by linarith
  exact ⟨w⁻¹ • plateau w a (a + w), (isTest_plateau hw _ _).smul _,
    smul_nonneg (by positivity) (plateau_nonneg hw le), by simp [deg_plateau hw le, hw.ne'],
    fun u hu => by simp [plateau_of_le hw le hu], fun u hu => by simp [plateau_of_ge hw le hu]⟩

theorem exists_test_ge (hs : HasCompactSupport D) (hC : ∀ u, D u ≤ C) :
    ∃ g, IsTest g ∧ 0 ≤ g ∧ D ≤ g := by
  obtain ⟨R, pos, hR⟩ := hs.exists_pos_le_norm
  have h0 : 0 ≤ |C| • plateau 1 (-R - 1) R :=
    smul_nonneg (abs_nonneg C) (plateau_nonneg one_pos (by linarith))
  refine ⟨_, (isTest_plateau one_pos _ _).smul _, h0, fun u => ?_⟩
  obtain le | lt := le_or_gt R |u|
  · exact (hR u le).trans_le (h0 u)
  · rw [Pi.smul_apply, plateau_eq_one one_pos (by grind) (by grind)]
    simpa using (hC u).trans (le_abs_self C)

def cutoff (n : ℕ) (D : ℝ → ℝ) : ℝ → ℝ := plateau 1 (-n - 1) n * D

variable {n : ℕ}

private theorem ends_le (n : ℕ) : (-n - 1 : ℝ) ≤ n := by linarith [n.cast_nonneg (α := ℝ)]

theorem cutoff_of_abs_le (h : |u| ≤ n) : cutoff n D u = D u := by
  rw [cutoff, Pi.mul_apply, plateau_eq_one one_pos (by grind) (by grind), one_mul]

theorem cutoff_of_le_abs (h : n + 1 ≤ |u|) : cutoff n D u = 0 := by
  obtain h | h := le_abs'.1 h
  · simp [cutoff, plateau_of_le one_pos (ends_le n) (u := u) (by linarith)]
  · simp [cutoff, plateau_of_ge one_pos (ends_le n) h]

theorem cutoff_of_eq_zero (h : D u = 0) : cutoff n D u = 0 := by simp [cutoff, h]

theorem cutoff_add (n : ℕ) (D E : ℝ → ℝ) : cutoff n (D + E) = cutoff n D + cutoff n E := mul_add ..

theorem cutoff_smul (n : ℕ) (c : ℝ) (D : ℝ → ℝ) : cutoff n (c • D) = c • cutoff n D :=
  mul_smul_comm ..

theorem cutoff_mono {E : ℝ → ℝ} (h : D ≤ E) (n : ℕ) : cutoff n D ≤ cutoff n E :=
  mul_le_mul_of_nonneg_left h (plateau_nonneg one_pos (ends_le n))

theorem cutoff_nonneg (h : 0 ≤ D) (n : ℕ) : 0 ≤ cutoff n D :=
  mul_nonneg (plateau_nonneg one_pos (ends_le n)) h

theorem cutoff_le (h : 0 ≤ D) (n : ℕ) : cutoff n D ≤ D := fun u =>
  mul_le_of_le_one_left (h u) (plateau_le_one ..)

theorem abs_cutoff_le (n : ℕ) (D : ℝ → ℝ) (u : ℝ) : |cutoff n D u| ≤ |D u| := by
  rw [cutoff, Pi.mul_apply, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_plateau_le ..)

theorem monotone_cutoff (h : 0 ≤ D) : Monotone (cutoff · D) := fun _ _ _ =>
  mul_le_mul_of_nonneg_right (plateau_mono one_pos (by gcongr) (by gcongr)) h

theorem eventually_cutoff_eq (D : ℝ → ℝ) (R : ℝ) :
    ∀ᶠ n in atTop, ∀ u, |u| ≤ R → cutoff n D u = D u :=
  (tendsto_natCast_atTop_atTop.eventually_ge_atTop R).mono fun _ hn _ hu =>
    cutoff_of_abs_le (hu.trans hn)

theorem eventually_cutoff_eq_self (h : HasCompactSupport D) : ∀ᶠ n in atTop, cutoff n D = D := by
  obtain ⟨R, -, hR⟩ := h.exists_pos_le_norm
  filter_upwards [eventually_cutoff_eq D R] with n hn
  ext u
  obtain le | le := le_total R |u|
  exacts [(cutoff_of_eq_zero (hR u le)).trans (hR u le).symm, hn u le]

theorem eventually_le_cutoff {E : ℝ → ℝ} (hE : HasCompactSupport E) (h : E ≤ D) :
    ∀ᶠ n in atTop, E ≤ cutoff n D :=
  (eventually_cutoff_eq_self hE).mono fun n hn => hn.ge.trans (cutoff_mono h n)

theorem eventually_cutoff_eventuallyEq (D : ℝ → ℝ) (u : ℝ) :
    ∀ᶠ n in atTop, cutoff n D =ᶠ[𝓝 u] D :=
  (eventually_cutoff_eq D (|u| + 1)).mono fun _ hn =>
    ((continuous_abs.tendsto u).eventually (eventually_le_nhds (lt_add_one _))).mono hn

theorem tendsto_cutoff (D : ℝ → ℝ) (u : ℝ) : Tendsto (cutoff · D u) atTop (𝓝 (D u)) :=
  tendsto_nhds_of_eventually_eq ((eventually_cutoff_eq D |u|).mono fun _ h => h u le_rfl)

theorem hasCompactSupport_cutoff (n : ℕ) (D : ℝ → ℝ) : HasCompactSupport (cutoff n D) :=
  (isTest_plateau one_pos _ _).2.mul_right

protected theorem RegularBy.cutoff (hD : RegularBy C D) (n : ℕ) :
    RegularBy (3 * C) (cutoff n D) := by
  rw [cutoff, mul_comm _ D]
  exact (hD.mul (variationLE_plateau one_pos _ _) (abs_plateau_le _ _ _)).mono (by norm_num)

protected theorem Regular.cutoff (hD : Regular D) (n : ℕ) : Regular (cutoff n D) :=
  have ⟨_, h⟩ := hD
  (h.cutoff n).regular

theorem IsSmooth.isTest_cutoff (hD : IsSmooth D) (n : ℕ) : IsTest (cutoff n D) :=
  (isTest_plateau one_pos _ _).mul_right hD.1

theorem exists_abs_iteratedDeriv_cutoff_le (m : ℕ) : ∃ K > 0, ∀ D, ContDiff ℝ ∞ D → ∀ u b,
    (∀ k ≤ m, |iteratedDeriv k D u| ≤ b) → ∀ n, ∀ k ≤ m, |iteratedDeriv k (cutoff n D) u| ≤ K * b := by
  obtain ⟨K, pos, hK⟩ := exists_abs_iteratedDeriv_plateau_le m
  refine ⟨2 ^ m * K, by positivity, fun D hD u b hb n k hk => ?_⟩
  have b0 : 0 ≤ b := (abs_nonneg _).trans (hb k hk)
  refine (abs_iteratedDeriv_mul_le (a := K) (contDiff_plateau _ _ _) hD
    (fun i hi => by simpa using hK i (hi.trans hk) 1 one_pos _ _ u)
    fun i hi => hb i (hi.trans hk)).trans ?_
  gcongr
  norm_num

theorem IsSmooth.exists_cutoff_le_envelope (hD : IsSmooth D) (m : ℕ) :
    ∃ C > 0, ∀ n, ∀ k ≤ m, ∀ u, |iteratedDeriv k (cutoff n D) u| ≤ C * envelope u := by
  obtain ⟨K, pos, hK⟩ := exists_abs_iteratedDeriv_cutoff_le m
  obtain ⟨C, pos', hC⟩ := hD.exists_le_envelope m
  exact ⟨K * C, by positivity, fun n k hk u =>
    (hK D hD.1 u _ (hC · · u) n k hk).trans_eq (by ring)⟩

theorem IsSmooth.tendsto_integral_sub_cutoff (hD : IsSmooth D) (k : ℕ) {σ : ℝ}
    (hσ : σ ∈ Ioo (-(1 / 2)) (3 / 2)) :
    Tendsto (fun n => ∫ v, exp (σ * v) * |iteratedDeriv k (D - cutoff n D) v|) atTop (𝓝 0) := by
  obtain ⟨A, hA⟩ := hD.decay k
  obtain ⟨B, -, hB⟩ := hD.exists_cutoff_le_envelope k
  have eq (n v) : iteratedDeriv k (D - cutoff n D) v =
      iteratedDeriv k D v - iteratedDeriv k (cutoff n D) v :=
    iteratedDeriv_sub (hD.1.of_le (mod_cast le_top)).contDiffAt
      ((hD.isTest_cutoff n).1.of_le (mod_cast le_top)).contDiffAt
  rw [← integral_zero ℝ ℝ (μ := volume)]
  refine tendsto_integral_of_dominated_convergence _ (fun n => ?_)
    ((integrable_exp_mul_envelope hσ).const_mul (A + B)) (fun n => .of_forall fun v => ?_)
    (.of_forall fun v => tendsto_nhds_of_eventually_eq ?_)
  · exact (((hD.sub (hD.isTest_cutoff n).isSmooth).iteratedDeriv k).regular.abs.integrable_exp_const_mul hσ).1
  · rw [norm_of_nonneg (by positivity), eq]
    grw [abs_sub, hA, hB n k le_rfl]
    exact le_of_eq (by ring)
  · filter_upwards [eventually_cutoff_eventuallyEq D v] with n hn
    simp [eq, hn.iteratedDeriv_eq]

theorem IsSmooth.tendsto_derivs_sub_cutoff (hD : IsSmooth D) :
    Tendsto (fun n => ∫ v, exp (v / 2) * (|(D - cutoff n D) v| + |deriv (D - cutoff n D) v| +
      |deriv (deriv (D - cutoff n D)) v|)) atTop (𝓝 0) := by
  have h (k) := hD.tendsto_integral_sub_cutoff k (σ := 2⁻¹) (by norm_num)
  have sum := ((h 0).add (h 1)).add (h 2)
  simp only [add_zero, iteratedDeriv_succ, iteratedDeriv_zero, inv_mul_eq_div] at sum
  refine sum.congr fun n => ?_
  have hE := hD.sub (hD.isTest_cutoff n).isSmooth
  simp only [mul_add]
  rw [integral_add _ hE.deriv.deriv.integrable_exp_half_mul_abs,
    integral_add hE.integrable_exp_half_mul_abs hE.deriv.integrable_exp_half_mul_abs]
  exact hE.integrable_exp_half_mul_abs.add hE.deriv.integrable_exp_half_mul_abs

end FontaineMazurTheory.Weil
