import Gln.Reciprocity.FontaineMazur.Character.Cover.Defs
import Gln.Reciprocity.FontaineMazur.Zeros.GaloisPairingConductor

open MeasureTheory Real Set Filter Topology

namespace FontaineMazurTheory.Character

open Zeros

theorem exists_test_at_prime {p : ℕ} (hp : p.Prime) {ε : ℝ} (hε : 0 < ε) :
    ∃ D, Weil.IsTest D ∧ 0 ≤ D ∧ D 0 = 0 ∧ D (log p) = 1 ∧ Weil.pairing D 0 ≤ log p + ε := by
  have two : (2 : ℝ) ≤ p := mod_cast hp.two_le
  have pos : 0 < log p := log_pos (by linarith)
  have near : ∀ᶠ u in 𝓝 (log p), 0 < u ∧ |exp u - p| < 1 ∧ exp (-2 * u) < 2⁻¹ ∧ u ∈ Metric.ball (log p) (ε / 4) := by
    refine (eventually_gt_nhds pos).and ((ContinuousAt.eventually_lt (by fun_prop) continuousAt_const ?_).and
      ((ContinuousAt.eventually_lt (by fun_prop) continuousAt_const ?_).and (Metric.ball_mem_nhds _ (by positivity))))
    · simp [exp_log (two_pos.trans_le two)]
    · rw [← lt_log_iff_exp_lt (by norm_num), log_inv]
      linarith [log_le_log two_pos two]
  obtain ⟨D, sub, compact, smooth, range, one⟩ := exists_contDiff_tsupport_subset (n := ⊤) near
  rw [range_subset_iff] at range
  have support {u} (h : D u ≠ 0) := sub (subset_tsupport D h)
  have zero {u} (h : u ≤ 0) : D u = 0 := by_contra fun ne => (support ne).1.not_ge h
  refine ⟨D, ⟨smooth, compact⟩, fun u => (range u).1, zero le_rfl, one, add_le_add (le_of_eq ?_) ?_⟩
  · simp only [Weil.finiteTerm, exp_zero, one_mul, zero_add, zero_sub, zero (neg_nonpos.2 (log_natCast_nonneg _)),
      zero_div, add_zero]
    rw [tsum_eq_single p fun n ne => ?_, one, mul_one, ArithmeticFunction.vonMangoldt_apply_prime hp]
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    refine mul_eq_zero_of_right _ (by_contra fun h => ne ?_)
    have := (support h).2.1
    rw [exp_log (mod_cast hn), abs_sub_lt_iff, sub_lt_iff_lt_add, sub_lt_iff_lt_add] at this
    norm_cast at this
    omega
  let bound := (Metric.ball (log p) (ε / 4)).indicator fun _ => (2 : ℝ)
  have nonneg (t) : 0 ≤ bound t := indicator_nonneg (fun _ _ => zero_le_two) t
  have integrable : Integrable bound := (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball
  simp only [Weil.archTerm, exp_zero, one_mul, zero le_rfl, mul_zero, zero_add, zero_sub, sub_zero]
  calc _ ≤ ∫ t in Ioi 0, bound t := (le_norm_self _).trans <| norm_integral_le_of_norm_le integrable.restrict <|
        ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => by
          rw [zero (neg_nonpos.2 (le_of_lt ht)), mul_zero, add_zero]
          by_cases h : D t = 0
          · simpa [h] using nonneg t
          obtain ⟨-, -, half, mem⟩ := support h
          simp only [bound, indicator_of_mem mem]
          rw [norm_of_nonneg (div_nonneg (range t).1 (by linarith)), div_le_iff₀ (by linarith)]
          linarith [(range t).2]
    _ ≤ ∫ t, bound t := setIntegral_le_integral integrable (.of_forall nonneg)
    _ = ε := by
      rw [integral_indicator_const _ measurableSet_ball, volume_real_ball (by positivity), smul_eq_mul]
      ring

variable {K : Type} [Group K] [SheetGroup K] {law : Cover.FrobeniusLaw K} {Q : Cover.Form K} {c : K → ℝ}

theorem measure_ext_of_isSmoothInEntries {μ ν : Measure K} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ c : K → ℝ, IsSmoothInEntries c → (∀ k, c k ∈ Icc 0 1) → ∫ k, c k ∂μ = ∫ k, c k ∂ν) : μ = ν := by
  suffices ∀ C : Set K, IsClosed C → μ C = ν C from ext_of_generate_finite _
    (BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed) isPiSystem_isClosed this (this _ isClosed_univ)
  intro C closed
  obtain ⟨F, smooth, range, -, one⟩ := exists_contMDiff_zero_iff_one_iff_of_isClosed (n := ⊤)
    (modelWithCornersSelf ℝ (Fin (SheetGroup.rank K) → Fin (SheetGroup.rank K) → ℝ)) isClosed_empty
    (closed.isCompact.image continuous_entries).isClosed (empty_disjoint _)
  rw [range_subset_iff] at range
  replace one (k : K) := injective_entries.mem_set_image.symm.trans (one (entries k))
  have pow (n : ℕ) : IsSmoothInEntries fun k : K => F (entries k) ^ n := ⟨_, smooth.contDiff.pow n, fun _ => rfl⟩
  have mem (n : ℕ) (k : K) : F (entries k) ^ n ∈ Icc 0 1 := ⟨pow_nonneg (range _).1 n, pow_le_one₀ (range _).1 (range _).2⟩
  have lim (μ : Measure K) [IsFiniteMeasure μ] : Tendsto (fun n : ℕ => ∫ k, F (entries k) ^ n ∂μ) atTop (𝓝 (μ.real C)) := by
    rw [← integral_indicator_one closed.measurableSet]
    refine tendsto_integral_of_dominated_convergence _ (fun n => (pow n).continuous.aestronglyMeasurable)
      (integrable_const (1 : ℝ)) (fun n => .of_forall fun k => (norm_of_nonneg (mem n k).1).trans_le (mem n k).2)
      (.of_forall fun k => ?_)
    by_cases hk : k ∈ C
    · simp [hk, (one k).1 hk]
    · rw [indicator_of_notMem hk]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (range _).1 ((range _).2.lt_of_ne (mt (one k).2 hk))
  exact (measureReal_eq_measureReal_iff).1 (tendsto_nhds_unique ((lim μ).congr fun n => h _ (pow n) (mem n)) (lim ν))

theorem integral_conj_le_atOne (sees : SeesPrimes Q law) {p : ℕ} (hp : p.Prime) {D : ℝ → ℝ} (hD : Weil.IsTest D) (nonneg : 0 ≤ D)
    (zero : D 0 = 0) (one : D (log p) = 1) (hc : IsSmoothInEntries c) (c0 : 0 ≤ c) (κ : K) :
    log p * ∫ k, c (κ⁻¹ * k * κ) ∂law.measure p ≤ atOne Q c D := by
  let g : Pt K := ⟨0, κ⟩
  have test := isTest_outer hD hc
  have eq (x) : Cover.left g (Cover.right g (outer D c)) x = D x.u * c (κ⁻¹ * x.sheet * κ) := by
    simp [Cover.left, Cover.right, outer, g]
  have central := Q.map_left (test.right g) g g⁻¹
  rw [Q.map_right test, mul_inv_cancel, inv_mul_cancel, show g.freq = 1 from exp_zero, one_mul] at central
  have := sees _ ⟨(test.right g).left g, fun x => eq x ▸ mul_nonneg (nonneg _) (c0 _)⟩ (by rw [eq]; simp [zero]) {(p, 1)}
  refine le_trans ?_ (this.trans_eq central)
  simp only [eq]
  simp [one, hp.one_le]

theorem integral_conj_le (sees : SeesPrimes Q law) (p : ℕ) (hc : IsSmoothInEntries c) (range : ∀ k, c k ∈ Icc 0 1) (κ κ' : K) :
    ∫ k, c (κ⁻¹ * k * κ) ∂law.measure p ≤ ∫ k, c (κ'⁻¹ * k * κ') ∂law.measure p := by
  by_cases good : law.Good p
  swap; · simp [law.measure_eq_zero good]
  have := law.isProbabilityMeasure good
  have continuous := hc.continuous
  refine le_of_mul_le_mul_left (le_of_forall_pos_le_add fun ε hε => ?_) (log_pos (Nat.one_lt_cast.2 good.1.one_lt))
  obtain ⟨D, hD, nonneg, zero, one, small⟩ := exists_test_at_prime good.1 hε
  have h₁ := integral_conj_le_atOne sees good.1 hD nonneg zero one hc (fun k => (range k).1) κ
  have h₂ := integral_conj_le_atOne sees good.1 hD nonneg zero one (IsSmoothInEntries.one.sub hc) (fun k => sub_nonneg.2 (range k).2) κ'
  rw [atOne_sub Q .one hc hD, atOne_one Q hD] at h₂
  simp only [Pi.sub_apply, Pi.one_apply] at h₂
  rw [integral_sub (integrable_const _) (Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)),
    integral_const, probReal_univ, one_smul] at h₂
  linarith

theorem HasCurve.measurePreserving_conj (h : HasCurve law) (p : ℕ) (κ : K) :
    MeasurePreserving (fun k => κ⁻¹ * k * κ) (law.measure p) (law.measure p) := by
  obtain ⟨_, _, _, _, _, _, curve⟩ := h
  refine ⟨by fun_prop, measure_ext_of_isSmoothInEntries fun c hc range => ?_⟩
  have le := integral_conj_le curve.seesPrimes p hc range
  rw [integral_map (by fun_prop) hc.continuous.aestronglyMeasurable]
  simpa using (le κ 1).antisymm (le 1 κ)

end FontaineMazurTheory.Character
