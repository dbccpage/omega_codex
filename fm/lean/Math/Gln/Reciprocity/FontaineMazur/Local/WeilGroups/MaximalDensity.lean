import Mathlib

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal

namespace FontaineMazurTheory.Local.Groups

def HasLowerDensity (μ : Measure ℝ) (k l a : ℝ) : Prop := ∀ s ≤ l, k * s ≤ μ.real (Icc a (a + s))

structure IsFlattened (μ : Measure ℝ) (A : AddSubgroup ℝ) : Prop where
  finite : ∀ t, μ (Iic t) ≠ ⊤
  closed : IsClosed (A : Set ℝ)
  ae_mem : ∀ᵐ t ∂μ, t ∈ A ∧ 0 < t
  hasLowerDensity_add : ∀ {k l a b}, 0 < k → 0 < a → 0 < b → HasLowerDensity μ k l a → HasLowerDensity μ k l b → HasLowerDensity μ k l (a + b)
  far : ∀ h ∈ A, ∀ η > 0, ∀ M, ∀ᶠ x in atTop, ∀ y, M ≤ μ.real (Icc x y) →
    M ≤ μ.real (Icc (x + h - η) (y + h + η)) * (1 + η)

namespace IsFlattened

variable {μ : Measure ℝ} {A : AddSubgroup ℝ} {k k' l a U : ℝ} {s : Set ℝ} (h : IsFlattened μ A)
include h

theorem ne_top (bdd : BddAbove s) : μ s ≠ ⊤ := bdd.elim fun t le => measure_ne_top_of_subset le (h.finite t)

theorem exists_mem (pos : 0 < μ.real s) : ∃ t ∈ s, t ∈ A ∧ 0 < t :=
  Measure.exists_mem_of_measure_ne_zero_of_ae (ENNReal.toReal_pos_iff.1 pos).1.ne' (ae_restrict_of_ae h.ae_mem)

theorem Iic_eq_zero (le : U ≤ 0) : μ (Iic U) = 0 :=
  measure_eq_zero_iff_ae_notMem.2 (h.ae_mem.mono fun _ m => (le.trans_lt m.2).not_ge)

theorem exists_start (ne : 0 < μ.real s) {ε : ℝ} (pos : 0 < ε) : ∃ u ∈ A, 0 < u ∧ μ.real (Iio u) < ε := by
  obtain dense | ⟨a, rfl⟩ := A.dense_or_cyclic
  · have lim := tendsto_measure_biInter_gt (μ := μ) (s := Iio) (a := (0 : ℝ)) (fun _ _ => nullMeasurableSet_Iio)
      (fun _ _ _ => Iio_subset_Iio) ⟨1, one_pos, h.ne_top bddAbove_Iio⟩
    rw [measure_mono_null (fun x hx => le_of_forall_gt (mem_iInter₂.1 hx)) (h.Iic_eq_zero le_rfl)] at lim
    obtain ⟨u, lt, hu⟩ := ((lim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 pos))).and self_mem_nhdsWithin).exists
    exact ⟨u, h.closed.closure_subset (dense u), hu, ENNReal.toReal_lt_of_lt_ofReal lt⟩
  · obtain ⟨t, -, mem, ht⟩ := h.exists_mem ne
    have ne : a ≠ 0 := by rintro rfl; simp [AddSubgroup.closure_singleton_zero, ht.ne'] at mem
    have least : IsLeast {y | y ∈ AddSubgroup.closure {a} ∧ 0 < y} |a| :=
      AddSubgroup.isLeast_of_closure_iff_eq_abs.2 ⟨rfl, abs_pos.2 ne⟩
    refine ⟨|a|, least.1.1, least.1.2, not_le.1 fun le => ?_⟩
    obtain ⟨t, lt, mem⟩ := h.exists_mem (pos.trans_le le)
    exact (least.2 mem).not_gt lt

theorem exists_weight_bound₂ (hk : 0 < k) (hU : 0 < U) (lt : k * U < μ.real (Iic U)) :
    ∃ a ∈ A, ∃ l ∈ A, 0 < a ∧ 0 < l ∧ HasLowerDensity μ k l a := by
  obtain ⟨u, hu, pos, small⟩ := h.exists_start ((mul_pos hk hU).trans lt) (sub_pos.2 lt)
  obtain ⟨v, hv, gt, le⟩ : ∃ v ∈ A, v ∈ Ioc U (U + u) := by
    obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ioc pos 0 U
    exact ⟨_, A.add_mem A.zero_mem (A.zsmul_mem hu n), hn⟩
  have big := measureReal_mono (Iic_subset_Iio.2 gt) (h.ne_top bddAbove_Iio)
  have uv : u ≤ v := not_lt.1 fun lt => by
    nlinarith [measureReal_mono (Iio_subset_Iio lt.le) (h.ne_top bddAbove_Iio)]
  obtain ⟨a, lub⟩ := Real.exists_isLUB (s := {t | t ≤ v ∧ μ.real (Iio t) ≤ μ.real (Iio u) + k * (t - u)})
    ⟨u, uv, by simp⟩ ⟨v, fun _ m => m.1⟩
  have ua : u ≤ a := lub.1 ⟨uv, by simp⟩
  have at_a : μ.real (Iio a) ≤ μ.real (Iio u) + k * (a - u) := by
    obtain ⟨x, mono, lt, lim⟩ := exists_seq_strictMono_tendsto a
    have := tendsto_measure_iUnion_atTop (μ := μ) mono.monotone.Iic
    rw [iUnion_Iic_eq_Iio_of_lt_of_tendsto lt lim] at this
    refine le_of_tendsto' ((ENNReal.tendsto_toReal (h.ne_top bddAbove_Iio)).comp this) fun n => ?_
    obtain ⟨t, m, lt, le⟩ := lub.exists_between (lt n)
    exact (measureReal_mono (Iic_subset_Iio.2 lt) (h.ne_top bddAbove_Iio)).trans (m.2.trans (by gcongr))
  have av : a < v := (lub.2 fun _ m => m.1).lt_of_ne (by rintro rfl; nlinarith)
  have heavy : HasLowerDensity μ k (v - a) a := fun s le => not_lt.1 fun lt => by
    have := (measureReal_mono (s₁ := Iio (a + s)) (s₂ := Iio a ∪ Icc a (a + s)) (by grind)
      (h.ne_top (bddAbove_Iio.union bddAbove_Icc))).trans (measureReal_union_le ..)
    have : a + s ≤ a := lub.1 ⟨by linarith, by linarith⟩
    nlinarith [measureReal_nonneg.trans_lt lt]
  have mem : a ∈ A := h.closed.closure_subset <| Metric.mem_closure_iff.2 fun ε pos => by
    obtain ⟨t, near, m, -⟩ := h.exists_mem ((mul_pos hk (lt_min (sub_pos.2 av) (half_pos pos))).trans_le (heavy _ (min_le_left ..)))
    exact ⟨t, m, by rw [Real.dist_eq]; grind⟩
  exact ⟨a, mem, _, A.sub_mem hv mem, pos.trans_le ua, sub_pos.2 av, heavy⟩

theorem eventually_step (hk : 0 < k) (pos : 0 < a) (mem : a ∈ A) (heavy : HasLowerDensity μ k l a) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x in atTop, x ∈ A → k * (l - 5 * η) / (1 + η) ≤ μ.real (Ioc (x - 3 * η) (x + l - 3 * η)) := by
  have multiples (n : ℕ) (le : 1 ≤ n) : HasLowerDensity μ k l (n * a) := by
    induction n, le using Nat.le_induction with
    | base => simpa
    | succ n le ih => simpa [add_mul] using h.hasLowerDensity_add hk (by positivity) pos ih heavy
  obtain ⟨net, sub, finite, cover⟩ := finite_cover_balls_of_compact ((isCompact_Icc (a := 0) (b := a)).inter_right h.closed) hη
  have top : Tendsto (fun x : ℝ => ⌊x / a⌋₊) atTop atTop := tendsto_nat_floor_atTop.comp (tendsto_id.atTop_div_const pos)
  filter_upwards [eventually_ge_atTop 0, top.eventually_ge_atTop 1, top.eventually <|
    (tendsto_natCast_atTop_atTop.atTop_mul_const pos).eventually
      (finite.eventually_all.2 fun t ht => h.far t (sub ht).2 η hη (k * (l - 5 * η)))] with x x0 one far hx
  have lo := (le_div_iff₀ pos).1 (Nat.floor_le (div_nonneg x0 pos.le))
  have hi := (div_lt_iff₀ pos).1 (Nat.lt_floor_add_one (x / a))
  obtain ⟨t, ht, near⟩ := mem_iUnion₂.1 (@cover (x - ⌊x / a⌋₊ * a)
    ⟨⟨by linarith, by linarith⟩, A.sub_mem hx (by simpa using A.nsmul_mem mem ⌊x / a⌋₊)⟩)
  rw [Real.ball_eq_Ioo] at near
  exact ((div_le_iff₀ (by positivity)).2 (far t ht _ (multiples _ one _ (by linarith)))).trans
    (measureReal_mono (fun y m => ⟨by linarith [m.1, near.2], by linarith [m.2, near.1]⟩) (h.ne_top bddAbove_Ioc))

theorem eventually_le (hk : 0 ≤ k) (hU : 0 < U) (lt : k < μ.real (Iic U) / U) : ∀ᶠ N in atTop, k * N ≤ μ.real (Iic N) := by
  obtain ⟨k', gt, lt⟩ := exists_between lt
  obtain ⟨a, ha, l, hl, a0, l0, heavy⟩ := h.exists_weight_bound₂ (hk.trans_lt gt) hU ((lt_div_iff₀ hU).1 lt)
  obtain ⟨η, hη, gain⟩ := (ContinuousAt.eventually_lt (x₀ := (0 : ℝ)) (f := fun _ => k * l)
    (g := fun η => k' * (l - 5 * η) / (1 + η)) (by fun_prop) (by fun_prop (disch := simp)) (by simp; gcongr)).exists_gt
  obtain ⟨n₀, step⟩ := eventually_atTop.1 ((tendsto_natCast_atTop_atTop.atTop_mul_const l0).eventually
    (h.eventually_step (hk.trans_lt gt) a0 ha heavy hη))
  generalize k' * (l - 5 * η) / (1 + η) = y at *
  have sum (n : ℕ) (le : n₀ ≤ n) : (n - n₀) * y ≤ μ.real (Iic (n * l - 3 * η)) := by
    induction n, le using Nat.le_induction with
    | base => simp
    | succ n le ih =>
      rw [Nat.cast_succ, add_one_mul, ← Iic_union_Ioc_eq_Iic (a := n * l - 3 * η) (by linarith),
        measureReal_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc (h.finite _) (h.ne_top bddAbove_Ioc)]
      linarith [step n le (by simpa using A.nsmul_mem hl n)]
  have top : Tendsto (fun x : ℝ => ⌊x / l⌋₊) atTop atTop := tendsto_nat_floor_atTop.comp (tendsto_id.atTop_div_const l0)
  filter_upwards [eventually_ge_atTop 0, top.eventually_ge_atTop n₀, top.eventually <|
    (tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.2 gain)).eventually_ge_atTop (n₀ * y + k * l)] with N N0 le far
  have lo := (le_div_iff₀ l0).1 (Nat.floor_le (div_nonneg N0 l0.le))
  have hi := (div_lt_iff₀ l0).1 (Nat.lt_floor_add_one (N / l))
  exact le_trans (by nlinarith) ((sum _ le).trans (measureReal_mono (Iic_subset_Iic.2 (by linarith)) (h.finite N)))

theorem le_liminf (hU : 0 < U) : μ (Iic U) / .ofReal U ≤ liminf (fun n : ℕ => μ (Iic (n : ℝ)) / .ofReal n) atTop := by
  have eq {U} (hU : 0 < U) : μ (Iic U) / .ofReal U = .ofReal (μ.real (Iic U) / U) := by
    rw [ENNReal.ofReal_div_of_pos hU, ofReal_measureReal (h.finite U)]
  refine ENNReal.le_of_forall_nnreal_lt fun k lt => le_liminf_of_le (by isBoundedDefault) ?_
  rw [eq hU, ENNReal.coe_lt_ofReal] at lt
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ((eventually_gt_atTop 0).and (h.eventually_le k.coe_nonneg hU lt))] with n hn
  rw [eq hn.1, ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hn.1).2 hn.2)

end IsFlattened

theorem ae_eq_smul_volume {X : Type*} [MeasurableSpace X] {ν : Measure X} {μ : X → Measure ℝ} {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (meas : ∀ U, Measurable fun v => μ v (Iic U)) (flat : ∀ v, (∀ t, μ v (Iic t) ≠ ⊤) → ∃ A, IsFlattened (μ v) A)
    (total : ∀ U, ∫⁻ v, μ v (Iic U) ∂ν = c * .ofReal U) :
    ∀ᵐ v ∂ν, μ v (Iic 1) ≠ ⊤ ∧ μ v = μ v (Iic 1) • volume.restrict (Ioi 0) := by
  have flat : ∀ᵐ v ∂ν, ∃ A, IsFlattened (μ v) A :=
    (ae_all_iff.2 fun n : ℕ => ae_lt_top (meas n) (by rw [total]; finiteness)).mono fun v hv =>
      flat v fun t => measure_ne_top_of_subset (Iic_subset_Iic.2 (Nat.le_ceil t)) (hv _).ne
  have mean {U} (hU : 0 < U) : ∫⁻ v, μ v (Iic U) / .ofReal U ∂ν = c := by
    simp only [div_eq_mul_inv]
    rw [lintegral_mul_const _ (meas U), total, ENNReal.mul_inv_cancel_right (by simpa) (by simp)]
  have each {U} (hU : 0 < U) : ∀ᵐ v ∂ν, μ v (Iic U) / .ofReal U = liminf (fun n : ℕ => μ v (Iic (n : ℝ)) / .ofReal n) atTop := by
    refine ae_eq_of_ae_le_of_lintegral_le (flat.mono fun _ ⟨_, h⟩ => h.le_liminf hU) ((mean hU).trans_ne hc)
      (Measurable.liminf fun _ => (meas _).div_const _).aemeasurable
      ((lintegral_liminf_le fun _ => (meas _).div_const _).trans ?_)
    rw [mean hU, liminf_congr ((eventually_gt_atTop 0).mono fun n pos => mean (Nat.cast_pos.2 pos)), liminf_const]
  filter_upwards [flat, each one_pos, ae_all_iff.2 fun U : ℚ => ae_all_iff.2 (each (U := U))] with v ⟨A, h⟩ one all
  refine ⟨h.finite 1, Measure.ext_of_generateFrom_of_iUnion _ (fun n : ℕ => Iic ((n : ℚ) : ℝ)) Real.borel_eq_generateFrom_Iic_rat
    Real.isPiSystem_Iic_rat (iUnion_eq_univ_iff.2 fun x => by simpa using exists_nat_ge x) (fun n => mem_iUnion.2 ⟨n, rfl⟩)
    (fun _ => h.finite _) fun s hs => ?_⟩
  obtain ⟨U, rfl⟩ := mem_iUnion.1 hs
  rw [Measure.smul_apply, Measure.restrict_apply measurableSet_Iic, Iic_inter_Ioi, Real.volume_Ioc, sub_zero, smul_eq_mul]
  obtain le | pos := le_or_gt (U : ℝ) 0
  · rw [h.Iic_eq_zero le, ENNReal.ofReal_of_nonpos le, mul_zero]
  · rw [ENNReal.ofReal_one, div_one, ← all U pos] at one
    rw [one, ENNReal.div_mul_cancel (ENNReal.ofReal_pos.2 pos).ne' (by simp)]

end FontaineMazurTheory.Local.Groups
