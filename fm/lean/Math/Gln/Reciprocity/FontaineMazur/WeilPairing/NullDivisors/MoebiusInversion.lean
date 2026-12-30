import Gln.Reciprocity.FontaineMazur.WeilPairing.NullDivisors.TentFunction
import Gln.Reciprocity.FontaineMazur.WeilPairing.NullDivisors.Moebius

open MeasureTheory Real Set Filter Topology
open ArithmeticFunction (moebius)

namespace FontaineMazurTheory.Weil

variable {a u ε C R : ℝ} {g k D E : ℝ → ℝ}

theorem IsTest.conv_sum_left {ι : Type*} (s : Finset ι) {k : ι → ℝ → ℝ} (h : ∀ i ∈ s, IsTest (k i))
    (hD : LocallyIntegrable D) : conv (∑ i ∈ s, k i) D = ∑ i ∈ s, conv (k i) D := by
  ext u
  simp only [conv, Finset.sum_apply, Finset.sum_mul]
  exact integral_finsetSum _ fun i hi => (h i hi).integrable_conv hD u

theorem IsTest.conv_hinge (hg : IsTest g) : conv (deriv (deriv g) - deriv g) hinge = g := by
  ext u
  have test : IsTest (deriv g * (fun v => 1 - exp (u - v)) - g) :=
    (hg.deriv.mul_right (by fun_prop)).sub hg
  have h := test.2.integral_Ioi_deriv_eq (test.1.of_le (by simp)) u
  rw [conv, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi u) fun v hv => by
    rw [hinge_eq_zero (by simpa using hv), mul_zero]]
  refine .trans (setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_) (h.trans (by simp))
  rw [(((hg.deriv.isSmooth.hasDerivAt v).mul (((hasDerivAt_id' v).const_sub u).exp.const_sub 1)).sub
    (hg.isSmooth.hasDerivAt v)).deriv, hinge_of_nonpos (sub_nonpos.2 (le_of_lt hv)), Pi.sub_apply]
  ring

theorem IsTest.conv_arches (hk : IsTest k) (zero : ∀ v, R ≤ v → k v = 0) {N : ℕ}
    (hN : ∀ m : ℕ, N < m → R ≤ u + log m) : conv k arches u =
      wt k * exp (-u) - 4 * ∑ m ∈ Finset.Ioc 0 N, oddOne m * conv k hinge (u + log m) := by
  have int (m) (_ : m ∈ Finset.Ioc 0 N) :=
    (hk.integrable_conv continuous_hinge.locallyIntegrable (u + log m)).const_mul (oddOne m)
  simp only [conv, wt, ← integral_const_mul, ← integral_mul_const]
  rw [← integral_finsetSum _ int, ← integral_const_mul,
    ← integral_sub (hk.regular.integrable_exp_mul.mul_const _) ((integrable_finsetSum _ int).const_mul _)]
  congr with v
  obtain le | le := le_total R v
  · simp [zero v le]
  have sum := (hasSum_hinge (u - v)).unique (hasSum_sum_of_ne_finset_zero (s := Finset.Ioc 0 N)
    fun m hm => by
      obtain rfl | pos := m.eq_zero_or_pos
      · simp
      · rw [hinge_eq_zero (by linarith [hN m (by grind)]), mul_zero])
  simp only [mul_left_comm (oddOne _), ← Finset.mul_sum, add_sub_right_comm, ← sum]
  rw [neg_sub, exp_sub, exp_neg]
  ring

theorem abs_conv_arches_le (le : ∀ v, |k v| ≤ C) (zero : ∀ v ≤ a, k v = 0) (u : ℝ) :
    |conv k arches u| ≤ C * exp (u - a) := by
  rw [conv, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi a) fun v hv => by
    rw [zero v (not_lt.1 hv), zero_mul]]
  refine (norm_integral_le_of_norm_le (f := fun v => k v * arches (u - v))
    ((integrableOn_exp_neg_Ioi a).const_mul (C * exp u)) (.of_forall fun v => ?_)).trans_eq ?_
  · grw [Real.norm_eq_abs, abs_mul, abs_arches_le, le, mul_assoc, ← exp_add, sub_eq_add_neg]
  · rw [integral_const_mul, integral_exp_neg_Ioi, mul_assoc, ← exp_add, sub_eq_add_neg]

theorem IsTest.eventually_exists_conv_arches_add (hg : IsTest g) (hε : 0 < ε) :
    ∀ᶠ a in atBot, ∃ k, IsTest k ∧ (∀ u, a ≤ u → conv k arches u = wt k * exp (-u) + g u) ∧
      ∀ u, |conv k arches u| ≤ ε * exp (-2 * a) * exp u := by
  obtain ⟨φ, hφ, inv⟩ : ∃ φ, IsTest φ ∧ conv φ hinge = (-4⁻¹ : ℝ) • g :=
    ⟨_, (hg.smul _).deriv.deriv.sub (hg.smul _).deriv, (hg.smul _).conv_hinge⟩
  obtain ⟨R, -, hR⟩ := hφ.exists_eq_zero
  have gR (u) (hu : R ≤ u) : g u = 0 := by
    simpa [inv] using conv_eq_zero_of_ge (k := φ) (a := R) (u := u)
      (fun v hv => hR v (hv.le.trans (le_abs_self v))) (fun _ => hinge_eq_zero) (by simpa)
  obtain ⟨B, hB⟩ := hφ.exists_abs_le
  obtain ⟨C, var, pos⟩ : ∃ C, VariationLE C φ ∧ 0 < C + B :=
    ⟨_, hφ.isSmooth.variationLE.mono (le_max_left _ (1 - B)), by grind⟩
  have far : Tendsto (fun a => ⌊exp (R - a)⌋₊) atBot atTop := tendsto_nat_floor_atTop.comp
    (tendsto_exp_atTop.comp (tendsto_atTop_add_const_left _ R tendsto_neg_atBot_atTop))
  filter_upwards [far.eventually (eventually_abs_sum_odd_moebius_le
    (ε := ε * exp (-3 * R) / (C + B)) (by positivity))] with a ha
  have le := Nat.floor_le (exp_nonneg (R - a))
  have iff {n : ℕ} (h : 0 < n) : n ≤ ⌊exp (R - a)⌋₊ ↔ log n ≤ R - a := by
    rw [Nat.le_floor_iff (exp_nonneg _), log_le_iff_le_exp (by simpa)]
  generalize ⌊exp (R - a)⌋₊ = N at *
  have test (n) (_ : n ∈ Finset.Ioc 0 N) := (hφ.translate (-log n)).smul (oddOne n * moebius n)
  have hk := IsTest.sum _ test
  have zero (v) (hv : R ≤ v ∨ v ≤ a - 2 * R) :
      (∑ n ∈ Finset.Ioc 0 N, (oddOne n * moebius n) • translate (-log n) φ) v = 0 := by
    rw [Finset.sum_apply]
    refine Finset.sum_eq_zero fun n hn => mul_eq_zero_of_right _ (hR _ (le_abs.2 ?_))
    have := (iff (Finset.mem_Ioc.1 hn).1).1 (Finset.mem_Ioc.1 hn).2
    exact hv.imp (fun _ => by linarith [log_natCast_nonneg n]) fun _ => by linarith
  refine ⟨_, hk, fun u hu => ?_, fun u => ?_⟩
  · have beyond (m : ℕ) (hm : N < m) : R ≤ u + log m := by
      linarith [not_le.1 (mt (iff (by omega)).2 hm.not_ge)]
    have sum := sum_sum_moebius_mul (G := fun n => oddOne n * g (u + log n))
      fun n hn => mul_eq_zero_of_right _ (gR _ (beyond n hn))
    simp only [oddOne_one, Nat.cast_one, log_one, add_zero, one_mul] at sum
    rw [hk.conv_arches (fun v hv => zero v (.inl hv)) beyond, ← sum, Finset.sum_comm,
      IsTest.conv_sum_left _ test continuous_hinge.locallyIntegrable, sub_eq_add_neg, ← neg_mul,
      add_right_inj]
    simp only [conv_smul_left, conv_translate_left, inv, Finset.sum_apply, Finset.mul_sum,
      Pi.smul_apply, translate_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => ?_
    rw [oddOne_mul, Nat.cast_mul, log_mul (Nat.cast_ne_zero.2 (Finset.mem_Ioc.1 hn).1.ne')
      (Nat.cast_ne_zero.2 (Finset.mem_Ioc.1 hm).1.ne')]
    ring_nf
  · have mono : Monotone fun n : ℕ => log n := monotone_nat_of_le_succ fun n =>
      n.eq_zero_or_pos.elim (by simp +contextual) fun h => log_le_log (by simpa) (by simp)
    refine (abs_conv_arches_le (C := ε * exp (-3 * R) * exp (R - a)) (fun v => ?_)
      (fun v hv => zero v (.inr hv)) u).trans_eq ?_
    · simp only [Finset.sum_apply, Pi.smul_apply, translate_apply, smul_eq_mul, sub_neg_eq_add]
      refine (var.abs_sum_mul_le hB (mono.const_add v) ha).trans ?_
      grw [le]
      exact le_of_eq (by field)
    · simp only [mul_assoc, ← exp_add]
      ring_nf

theorem IsTest.eventually_exists_conv_arches (hg : IsTest g) (hε : 0 < ε) :
    ∀ᶠ a in atBot, ∃ k, IsTest k ∧ (∀ u, a ≤ u → conv k arches u = g u) ∧
      ∀ u, |conv k arches u| ≤ ε * exp (-2 * a) * exp u := by
  obtain ⟨ψ, hψ, tail⟩ : ∃ ψ, IsTest ψ ∧ ∀ u, 0 ≤ u → conv ψ arches u = exp (-u) := by
    obtain ⟨ψ, hψ, -, one, zero, -⟩ := exists_test_deg_eq_one (zero_lt_one' ℝ)
    refine ⟨_, hψ.reflect, fun u hu => ?_⟩
    simpa [one] using hψ.reflect.conv_arches (R := 0) (N := 0) (u := u)
      (fun v hv => mul_eq_zero_of_right _ (zero _ (by simpa))) fun m _ => by positivity
  obtain ⟨A, pos, hA⟩ := hψ.exists_abs_conv_le_exp abs_arches_le
  filter_upwards [hg.eventually_exists_conv_arches_add (ε := ε / (1 + A)) (by positivity),
    hg.eventually_atBot] with a ⟨k, hk, eq, le⟩ ha
  have bump := (hψ.translate a).smul (conv k arches a)
  refine ⟨_, hk.sub bump, ?_⟩
  simp only [hk.conv_sub_left bump continuous_arches.locallyIntegrable, conv_smul_left,
    conv_translate_left, Pi.sub_apply, Pi.smul_apply, translate_apply, smul_eq_mul]
  refine ⟨fun u hu => ?_, fun u => ?_⟩
  · rw [eq u hu, eq a le_rfl, ha, tail _ (sub_nonneg.2 hu)]
    simp only [exp_neg, exp_sub]
    field
  · grw [abs_sub, abs_mul, le u, le a, hA, exp_sub]
    exact le_of_eq (by field)

theorem IsTest.isSmooth_conv_arches (hk : IsTest k) (zero : ∀ᶠ u in atTop, conv k arches u = 0) :
    IsSmooth (conv k arches) := by
  have int : LocallyIntegrable arches := continuous_arches.locallyIntegrable
  obtain ⟨b, hb⟩ := Filter.eventually_atTop.1 zero
  refine ⟨hk.contDiff_conv int, fun n => ?_⟩
  obtain ⟨K, -, hK⟩ := (hk.iteratedDeriv n).exists_abs_conv_le_exp abs_arches_le
  refine exists_le_envelope_of_le_exp (hk.iteratedDeriv_conv int n ▸ hK) ?_
  filter_upwards [eventually_gt_atTop b] with u hu
  have near : conv k arches =ᶠ[𝓝 u] fun _ => 0 := (eventually_ge_nhds hu).mono hb
  simp [near.iteratedDeriv_eq]

theorem IsTest.conv_tent_eq_conv_arches_sub (hk : IsTest k) :
    conv k tent = conv k arches - (2⁻¹ : ℝ) • translate (log 2) (conv k arches) := by
  rw [← conv_translate_right, ← conv_smul_right, ← hk.conv_sub_right
    continuous_arches.locallyIntegrable (Continuous.locallyIntegrable (by unfold translate; fun_prop))]
  exact congrArg _ (funext tent_eq_arches_sub)

theorem IsBalanced.of_sub_translate (hD : IsSmooth D)
    (h : IsBalanced (D - (2⁻¹ : ℝ) • translate (log 2) D)) : IsBalanced D := by
  have reg := (hD.regular.translate (log 2)).smul 2⁻¹
  have eq := h.1.Q_add_left reg
  rw [sub_add_cancel, Q_smul, Q_translate, exp_log two_pos] at eq
  refine .of_fold_eq (c := 2 * (deg (D - (2⁻¹ : ℝ) • translate (log 2) D) / log 2))
    ⟨hD.regular, by linarith⟩ hD.continuous fun u => ?_
  rw [← h.3 u, fold_sub hD.regular reg le_rfl, fold_smul, fold_translate,
    show fold 2 D (u - log 2) = _ from (periodic_fold 2 D).sub_eq u]
  ring

structure IsLowBy (C a : ℝ) (E : ℝ → ℝ) : Prop where
  smooth : IsSmooth E
  eq_zero : ∀ u, a ≤ u → E u = 0
  abs_le : ∀ u, |E u| ≤ C * exp u

theorem IsLowBy.exp_mul_deg_le (h : IsLowBy (ε * exp (-2 * a)) a E) : exp a * deg E ≤ ε := by
  rw [deg, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Iic a)
    fun u hu => h.eq_zero u (le_of_not_ge hu)]
  grw [integral_mono h.smooth.integrable.restrict ((integrableOn_exp_Iic a).const_mul _)
    fun u => le_of_abs_le (h.abs_le u)]
  rw [integral_const_mul, integral_exp_Iic, mul_comm]
  simp only [mul_assoc, ← exp_add]
  exact mul_le_of_le_one_right (nonneg_of_mul_nonneg_left
    (nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (h.abs_le 0)) (exp_pos _)) (exp_pos _))
    (exp_le_one_iff.2 (by linarith))

def ExistsLow (P : (ℝ → ℝ) → Prop) : Prop :=
  ∀ ε > 0, ∀ᶠ a in atBot, ∃ E, IsLowBy (ε * exp (-2 * a)) a E ∧ P E

theorem ExistsLow.map {P P' : (ℝ → ℝ) → Prop} (h : ExistsLow P) {K : ℝ} (pos : 0 < K) (c : ℝ)
    (step : ∀ C > 0, ∀ a E, IsLowBy C a E → P E → ∃ E', IsLowBy (K * C) (a + c) E' ∧ P' E') :
    ExistsLow P' := fun ε hε => by
  filter_upwards [(tendsto_atBot_add_const_right _ (-c) tendsto_id).eventually
    (h (ε * exp (-2 * c) / K) (by positivity))] with a ⟨E, low, hE⟩
  obtain ⟨E', low', hE'⟩ := step _ (by positivity) _ E low hE
  refine ⟨E', ?_, hE'⟩
  convert low' using 1
  · simp only [id, mul_add, mul_neg, exp_add, exp_neg]
    field
  · simp

theorem ExistsLow.nonneg {P : (ℝ → ℝ) → Prop} (h : ExistsLow P)
    (add : ∀ E k, IsTest k → P E → P (E + conv k tent)) : ExistsLow fun E => 0 ≤ E ∧ P E := by
  obtain ⟨K, pos, hK⟩ := exists_tents_ge
  refine h.map (K := 1 + K) (by positivity) 4 fun C hC a E low hE => ?_
  obtain ⟨k, hk, k0, ge, le, zero⟩ := hK a
  have h0 (u) : 0 ≤ conv k tent u := conv_nonneg k0 tent_nonneg u
  refine ⟨_, ⟨low.1.add ((hk.smul C).isSmooth_conv regular_tent), fun u hu => ?_, fun u => ?_⟩,
    fun u => ?_, add E _ (hk.smul C) hE⟩ <;>
    simp only [conv_smul_left, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  · simp [zero u hu, low.2 u (by linarith)]
  · grw [abs_add_le, low.3, abs_of_nonneg (mul_nonneg hC.le (h0 u)), le]
    linarith
  · obtain hu | hu := le_total u a
    · grw [← ge u hu]
      linarith [neg_le_of_abs_le (low.3 u)]
    · simpa [low.2 u hu] using mul_nonneg hC.le (h0 u)

theorem IsTest.existsLow_conv_tent (hg : IsTest g) : ExistsLow fun E => ∃ k, IsTest k ∧
    conv k tent = g + E - (2⁻¹ : ℝ) • translate (log 2) (g + E) := fun ε hε => by
  filter_upwards [hg.eventually_exists_conv_arches hε,
    eventually_forall_le_atBot.2 hg.eventually_atBot] with a ⟨k, hk, eq, le⟩ zero
  refine ⟨conv k arches - g, ⟨(hk.isSmooth_conv_arches ?_).sub hg.isSmooth,
    fun u hu => by simp [eq u hu], fun u => ?_⟩, k, hk, by rw [add_sub_cancel, hk.conv_tent_eq_conv_arches_sub]⟩
  · filter_upwards [hg.eventually_atTop, eventually_ge_atTop a] with u h hu using (eq u hu).trans h
  · obtain hu | hu := le_total u a
    · simpa [zero u hu] using le u
    · rw [Pi.sub_apply, eq u hu, sub_self, abs_zero]
      positivity

theorem IsTest.existsLow_isBalanced (hg : IsTest g) :
    ExistsLow fun r => 0 ≤ r ∧ IsBalanced (g + r) :=
  .nonneg (fun ε hε => (hg.existsLow_conv_tent ε hε).mono fun _ ⟨E, low, _, hk, eq⟩ =>
    ⟨E, low, .of_sub_translate (hg.isSmooth.add low.1) (eq ▸ isBalanced_tent.conv hk)⟩)
    fun E _ hk h => add_assoc g E _ ▸ h.add (isBalanced_tent.conv hk)

theorem IsTest.existsLow_sub_translate (hg : IsTest g) : ExistsLow fun b => 0 ≤ b ∧
    ∃ k, IsTest k ∧ g - (2⁻¹ : ℝ) • translate (log 2) g = b + conv k tent := by
  refine .nonneg (hg.existsLow_conv_tent.map two_pos (log 2) fun C hC a E low ⟨k, hk, eq⟩ => ?_)
    fun E l hl ⟨k, hk, eq⟩ => ⟨_, hk.sub hl, ?_⟩
  · have pos := log_pos one_lt_two
    refine ⟨_, ⟨((low.1.translate (log 2)).smul 2⁻¹).sub low.1, fun u hu => ?_, fun u => ?_⟩,
      k, hk, ?_⟩
    · simp [low.2 u (by linarith), low.2 (u - log 2) (by linarith)]
    · have h := low.3 (u - log 2)
      have h' := low.3 u
      rw [exp_sub, exp_log two_pos] at h
      simp only [Pi.sub_apply, Pi.smul_apply, translate_apply, smul_eq_mul, abs_le] at h h' ⊢
      constructor <;> linarith
    · rw [eq, translate_add_right]
      module
  · rw [eq, hk.conv_sub_left hl continuous_tent.locallyIntegrable]
    abel

end FontaineMazurTheory.Weil
