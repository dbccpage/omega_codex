import Gln.Reciprocity.FontaineMazur.WeilPairing.NullDivisors.MoebiusInversion

open MeasureTheory Real Set Filter Topology

namespace FontaineMazurTheory.Weil

variable {a b c ε : ℝ} {g D : ℝ → ℝ}

theorem IsNullDivisor.deg_pos (hD : IsNullDivisor D) (h : 0 < D a) : 0 < deg D :=
  integral_pos_of_integrable_nonneg_nonzero hD.continuous hD.integrable hD.nonneg h.ne'

theorem exists_balanced_comparable : ∃ ν, IsBalancedDivisor ν ∧ IsBalancedDivisor (reflect ν) ∧
    deg ν = 1 ∧ (∀ u, 0 ≤ u → ν u = 0) ∧ (∃ C > 0, ∀ u, ν u ≤ C * exp u) ∧
    ∃ c > 0, ∀ u ≤ -4, c * exp u ≤ ν u := by
  obtain ⟨K, pos, hK⟩ := exists_tents_ge
  obtain ⟨k, hk, h0, ge, le, zero⟩ := hK (-4)
  have h := hk.isBalancedDivisor_conv_tent h0
  have posd := h.deg_pos ((exp_pos _).trans_le (ge _ le_rfl))
  have inv := inv_pos.2 posd
  refine ⟨_, h.smul inv.le, reflect_smul .. ▸ (hk.isBalancedDivisor_reflect_conv_tent h0).smul inv.le,
    by simp [posd.ne'], fun u hu => by simp [zero u (by simpa)], ⟨_, mul_pos inv pos, fun u => ?_⟩,
    _, inv, fun u hu => mul_le_mul_of_nonneg_left (ge u hu) inv.le⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (le u) inv.le

theorem exists_low_balanced (hc : 0 ≤ c) (hε : 0 < ε) (a : ℝ) :
    ∃ ν, IsBalancedDivisor ν ∧ deg ν = c ∧ wt ν ≤ ε ∧ ∀ u, a ≤ u → ν u = 0 := by
  obtain ⟨ν, hν, -, one, zero, -⟩ := exists_balanced_comparable
  obtain ⟨b, small, le⟩ := (((tendsto_exp_atBot.mul_const (wt (c • ν))).eventually_le_const
    (by simpa using hε : _ < ε)).and (eventually_le_atBot a)).exists
  exact ⟨_, (hν.smul hc).translate b, by rw [deg_translate, deg_smul, one, mul_one],
    by rwa [wt_translate], fun u hu => by simp [zero (u - b) (by linarith)]⟩

theorem IsTest.exists_tents_above (hg : IsTest g) : ∃ k, IsTest k ∧ 0 ≤ k ∧ g ≤ conv k tent := by
  obtain ⟨C, hC⟩ := (hg.mul_right (g := fun u => exp (-u)) (by fun_prop)).exists_abs_le
  have C0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.1 hg.eventually_atTop
  obtain ⟨_, -, hK⟩ := exists_tents_ge
  obtain ⟨k, hk, h0, ge, -⟩ := hK a
  refine ⟨_, hk.smul C, smul_nonneg C0 h0, fun u => ?_⟩
  obtain hu | hu := le_total a u
  · exact (ha u hu).trans_le (conv_nonneg (smul_nonneg C0 h0) tent_nonneg u)
  · grw [conv_smul_left, Pi.smul_apply, smul_eq_mul, ← ge u hu, ← le_of_abs_le (hC u)]
    simp [exp_neg]

theorem IsTest.exists_balanced_ge_atTop (hg : IsTest g) :
    ∃ ν, IsBalancedDivisor ν ∧ g ≤ ν ∧ ∀ᶠ u in atTop, ν u = 0 :=
  have ⟨_, hk, h0, le⟩ := hg.exists_tents_above
  ⟨_, hk.isBalancedDivisor_conv_tent h0, le, hk.eventually_conv_tent_eq_zero⟩

theorem IsTest.exists_balanced_ge_atBot (hg : IsTest g) :
    ∃ ν, IsBalancedDivisor ν ∧ g ≤ ν ∧ ∀ᶠ u in atBot, ν u = 0 :=
  have ⟨_, hk, h0, le⟩ := hg.reflect.exists_tents_above
  ⟨_, hk.isBalancedDivisor_reflect_conv_tent h0,
    (reflect_reflect g).ge.trans fun u => mul_le_mul_of_nonneg_left (le (-u)) (exp_nonneg _),
    (tendsto_neg_atBot_atTop.eventually hk.eventually_conv_tent_eq_zero).mono
      fun _ => mul_eq_zero_of_right _⟩

theorem IsTest.eventually_exists_tents (hg : IsTest g) (j : ℕ) (hε : 0 < ε) : ∀ᶠ a in atBot,
    ∃ b k₁ k₂, IsTest k₁ ∧ IsTest k₂ ∧ 0 ≤ k₁ ∧ 0 ≤ k₂ ∧ IsSmooth b ∧ 0 ≤ b ∧
      (∀ u, a ≤ u → b u = 0) ∧ (∀ u, b u ≤ ε * exp (u - 2 * a)) ∧ exp a * deg b ≤ ε ∧
      g + conv k₂ tent = (2 ^ j : ℝ)⁻¹ • translate (j * log 2) g + b + conv k₁ tent := by
  obtain ⟨F, hF, eqF⟩ : ∃ F, IsTest F ∧
      F - (2⁻¹ : ℝ) • translate (log 2) F = g - (2 ^ j : ℝ)⁻¹ • translate (j * log 2) g := by
    induction j with
    | zero => exact ⟨0, .zero, by ext; simp⟩
    | succ j ih =>
      obtain ⟨F, hF, eq⟩ := ih
      refine ⟨_, hF.add ((hg.translate (j * log 2)).smul (2 ^ j)⁻¹), funext fun u => ?_⟩
      have h := congrFun eq u
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, translate_apply, smul_eq_mul,
        Nat.cast_succ, show u - (j + 1) * log 2 = u - log 2 - j * log 2 by ring] at h ⊢
      linear_combination h
  filter_upwards [hF.existsLow_sub_translate ε hε] with a ⟨b, low, b0, k, hk, eq⟩
  obtain ⟨C, hC⟩ := hk.exists_abs_le
  obtain ⟨l, hl, l0, le⟩ := exists_test_ge hk.2 fun u => le_of_abs_le (hC u)
  refine ⟨b, l, l - k, hl, hl.sub hk, l0, sub_nonneg.2 le, low.1, b0, low.2,
    fun u => (le_of_abs_le (low.3 u)).trans_eq ?_, low.exp_mul_deg_le, ?_⟩
  · rw [mul_assoc, ← exp_add]
    ring_nf
  · rw [hl.conv_sub_left hk continuous_tent.locallyIntegrable]
    linear_combination (norm := module) eq - eqF

theorem IsTest.exists_low_completion (hg : IsTest g) (hε : 0 < ε) (a : ℝ) :
    ∃ r, IsSmooth r ∧ 0 ≤ r ∧ (∀ u, a ≤ u → r u = 0) ∧ wt r ≤ ε ∧ IsBalanced (g + r) := by
  obtain ⟨b, ⟨r, low, r0, h⟩, le⟩ := ((hg.existsLow_isBalanced ε hε).and (eventually_le_atBot a)).exists
  exact ⟨r, low.1, r0, fun u hu => low.2 u (le.trans hu),
    (wt_le_exp_mul_deg low.1.regular r0 fun u hu => low.2 u hu.le).trans low.exp_mul_deg_le, h⟩

theorem IsTest.exists_high_completion (hg : IsTest g) (hε : 0 < ε) (a : ℝ) :
    ∃ r, IsSmooth r ∧ 0 ≤ r ∧ (∀ u ≤ a, r u = 0) ∧ deg r ≤ ε ∧ (∀ u, r u ≤ ε) ∧
      IsNull (g + r) := by
  obtain ⟨b, ⟨r, low, r0, h⟩, le⟩ :=
    ((hg.reflect.existsLow_isBalanced ε hε).and (eventually_le_atBot (-a))).exists
  refine ⟨_, low.1.reflect, reflect_nonneg r0,
    fun u hu => mul_eq_zero_of_right _ (low.2 _ (by linarith)), ?_, fun u => ?_,
    by simpa [reflect_add] using h.1.reflect⟩
  · rw [deg_reflect]
    exact (wt_le_exp_mul_deg low.1.regular r0 fun u hu => low.2 u hu.le).trans low.exp_mul_deg_le
  obtain hu | hu := le_total b (-u)
  · simp [reflect, low.2 _ hu, hε.le]
  grw [reflect, le_of_abs_le (low.3 _), mul_comm]
  simp only [mul_assoc, ← exp_add]
  exact mul_le_of_le_one_right hε.le (exp_le_one_iff.2 (by linarith))

theorem IsTest.exists_test_completion (hg : IsTest g) (hε : 0 < ε) (a : ℝ) :
    ∃ r, IsTest r ∧ 0 ≤ r ∧ (∀ u ≤ a, r u = 0) ∧ deg r ≤ ε ∧ (∀ u, r u ≤ ε) ∧
      Q (g + r) ≤ ε := by
  obtain ⟨r, hr, r0, zero, small, le, null⟩ := hg.exists_high_completion hε a
  obtain ⟨n, hn⟩ := (((Converges.const hg.regular).add
    hr.regular.converges_cutoff).tendsto_Q.eventually_le_const (null.Q_eq.trans_lt hε)).exists
  exact ⟨_, hr.isTest_cutoff n, cutoff_nonneg r0 n, fun u hu => cutoff_of_eq_zero (zero u hu),
    (deg_mono (hr.regular.cutoff n) hr.regular (cutoff_le r0 n)).trans small,
    fun u => (cutoff_le r0 n u).trans (le u), hn⟩

theorem exists_test_ge_deg_le (hD : Continuous D) (hs : HasCompactSupport D) (hε : 0 < ε) :
    ∃ g, IsTest g ∧ D ≤ g ∧ deg g ≤ deg D + ε := by
  obtain ⟨R, pos, hR⟩ := hs.exists_pos_le_norm
  have ends : -R - 1 ≤ R := by linarith
  have test := isTest_plateau one_pos (-R - 1) R
  have P0 (u) : 0 ≤ plateau 1 (-R - 1) R u := plateau_nonneg one_pos ends u
  have same (u) : plateau 1 (-R - 1) R u * D u = D u := by
    obtain le | le := le_total R |u|
    · simp [hR u le]
    · rw [plateau_eq_one one_pos (by grind) (by grind), one_mul]
  obtain ⟨δ, hδ, small⟩ := exists_pos_mul_lt hε (2 * deg (plateau 1 (-R - 1) R))
  obtain ⟨f, hf, near⟩ := (hs.uniformContinuous_of_continuous hD).exists_contDiff_dist_le hδ
  simp only [Real.dist_eq, abs_lt] at near
  have hg := test.mul_right (hf.add (contDiff_const (c := δ)))
  have int : Integrable D := hD.integrable_of_hasCompactSupport hs
  refine ⟨_, hg, fun u => ?_, (integral_mono hg.integrable
    (int.add (test.integrable.const_mul (2 * δ))) fun u => ?_).trans ?_⟩
  · dsimp
    nlinarith [same u, near u, P0 u]
  · dsimp
    nlinarith [same u, near u, P0 u]
  · rw [integral_add' int (test.integrable.const_mul _), integral_const_mul]
    simp only [deg] at small ⊢
    linarith

theorem exists_nullDivisor_ge (hD : Continuous D) (hs : HasCompactSupport D) (h0 : 0 ≤ D)
    (hε : 0 < ε) : ∃ N, IsNullDivisor N ∧ D ≤ N ∧ deg N ≤ deg D + ε := by
  obtain ⟨g, hg, le, near⟩ := exists_test_ge_deg_le hD hs (half_pos hε)
  obtain ⟨r, hr, r0, -, small, -, null⟩ := hg.exists_high_completion (half_pos hε) 0
  refine ⟨_, ⟨hg.isSmooth.add hr, null, add_nonneg (h0.trans le) r0⟩, le_add_of_le_of_nonneg le r0, ?_⟩
  linarith [deg_add hg.regular hr.regular]

theorem exists_balanced_ge_on (h : b - a < log 2) (hc : c < 1) :
    ∃ ν, IsBalancedDivisor ν ∧ deg ν = log 2 ∧ ∀ u ∈ Icc a b, c ≤ ν u := by
  wlog pos : 0 < c
  · obtain ⟨ν, hν, eq, -⟩ := this (c := 2⁻¹) h (by norm_num) (by simp)
    exact ⟨ν, hν, eq, fun u _ => (not_lt.1 pos).trans (hν.nonneg u)⟩
  obtain ⟨w, hw, eq⟩ : ∃ w > 0, b = a - 2 * w + log 2 := ⟨(log 2 - (b - a)) / 2, by linarith, by ring⟩
  obtain ⟨g, hg, g0, one, left, right⟩ := exists_test_deg_eq_one hw
  obtain ⟨N, hN, degN, le⟩ : ∃ N, IsNullDivisor N ∧ deg N = 1 ∧ c • g ≤ N := by
    obtain ⟨N, hN, le, near⟩ := exists_nullDivisor_ge (hg.smul c).continuous (hg.smul c).2
      (smul_nonneg pos.le g0) (sub_pos.2 hc)
    obtain ⟨M, hM, degM, -⟩ := exists_low_balanced (c := 1 - deg N) (by simpa [one] using near) one_pos 0
    exact ⟨_, hN.add hM.1, by simp [deg_add hN.regular hM.regular, degM],
      le_add_of_le_of_nonneg le hM.nonneg⟩
  have ends : a - 2 * w ≤ a - 2 * w + log 2 := by linarith [log_pos one_lt_two]
  have test := isTest_plateau hw (a - 2 * w) (a - 2 * w + log 2)
  have P0 := plateau_nonneg hw ends
  have hν := hN.conv test P0
  rw [conv_comm] at hν
  refine ⟨_, ⟨hν, (IsBalanced.of_fold_eq hν.isNull hν.continuous
    (fold_conv_of_eq hN.integrable test.regular le_rfl (fold_plateau hw le_rfl _))).3⟩, ?_, fun u hu => ?_⟩
  · simp [deg_conv hN.integrable test.integrable, degN, deg_plateau hw ends]
  refine le_of_eq_of_le (by simp [one] : c = deg (c • g))
    (integral_mono (hg.smul c).integrable (test.regular.integrable_conv hN.integrable u) fun v => ?_)
  by_cases! hv : v ≤ 0 ∨ w ≤ v
  · simpa [hv.elim (left v) (right v)] using mul_nonneg (hN.nonneg v) (P0 (u - v))
  · dsimp only
    rw [plateau_eq_one hw (by linarith [hu.1]) (by linarith [hu.2]), mul_one]
    exact le v

theorem exists_balanced_near_block (a : ℝ) (hε : 0 < ε) : ∃ ν, IsBalancedDivisor ν ∧ deg ν = log 2 ∧
    (∀ u, ν u ≤ 1) ∧ ∫ u, |ν u - block a (a + log 2) u| ≤ ε := by
  have pos := log_pos one_lt_two
  obtain ⟨c, lt, c0, small⟩ := ((lt_mem_nhds one_pos).and
    (((by fun_prop : Continuous fun c => 2 * log 2 * (1 - c ^ 2)).tendsto' 1 0
      (by simp)).eventually_le_const hε)).exists_lt
  have short : c * log 2 < log 2 := by nlinarith
  obtain ⟨ν, hν, eq, ge⟩ := exists_balanced_ge_on (a := a) (b := a + c * log 2) (by linarith) lt
  refine ⟨ν, hν, eq, fun u => by simpa only [eq, div_self pos.ne'] using hν.le_deg_div u, ?_⟩
  have sum := hν.regular.add (.block a (a + log 2))
  have common := (Regular.block a (a + c * log 2)).smul (2 * c)
  refine (deg_mono (hν.regular.sub (.block a (a + log 2))).abs (sum.sub common) fun u => ?_).trans ?_
  · have h0 : 0 ≤ ν u := hν.nonneg u
    have := ge u
    simp only [Pi.abs_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, block_apply]
    clear ge small
    split_ifs <;> grind
  · rw [deg_sub sum common, deg_add hν.regular (.block _ _), deg_smul, eq, deg_block (by linarith),
      deg_block (by nlinarith)]
    linarith

end FontaineMazurTheory.Weil
