import Gln.Reciprocity.FontaineMazur.Local.WeilGroups.WeilKernel

noncomputable section

open MeasureTheory Real Set Filter Topology Metric
open scoped ENNReal

namespace FontaineMazurTheory.Local

open Groups

variable {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ}
  {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] (T : Tower K Ω G) {q : ℕ}

def logFrequencies (H : Subgroup (Pt K)) : AddSubgroup ℝ where
  carrier := Pt.u '' (H : Set (Pt K))
  zero_mem' := ⟨1, H.one_mem, rfl⟩
  add_mem' := fun ⟨x, hx, e⟩ ⟨y, hy, f⟩ => ⟨x * y, H.mul_mem hx hy, by simp [e, f]⟩
  neg_mem' := fun ⟨x, hx, e⟩ => ⟨x⁻¹, H.inv_mem hx, by simp [e]⟩

namespace Tower

theorem ae_kernel_ofDegree :
    ∀ᵐ v, ∀ p j, p.Prime → 0 < j → T.kernel v (ofDegree p j) = if T.prime v = p then 1 else 0 := by
  simp only [ae_all_iff]
  intro p j hp pos
  have set := (isCompact_ofDegree (K := K) p j).measurableSet
  have int : ∫⁻ v, (if T.prime v = p then 1 else 0) = .ofReal (log p) := by
    rw [← T.volume_prime hp, ← lintegral_indicator_one (measurableSet_eq_fun T.measurable_prime measurable_const)]
    simp [indicator_apply]
  refine (ae_eq_of_ae_le_of_lintegral_le ?_ (int.trans_ne ENNReal.ofReal_ne_top)
    (T.measurable_kernel_apply set).aemeasurable (by rw [int, ← T.total_apply set, T.total_ofDegree hp pos])).symm
  filter_upwards [T.one_le_kernel hp pos] with v hv
  split_ifs with h
  exacts [hv h, bot_le]

theorem ae_prime_eq : ∀ᵐ v, ∀ᵐ φ ∂T.kernel v, ∀ p j : ℕ, p.Prime → 0 < j → φ.u = j * log p → T.prime v = p := by
  filter_upwards [T.ae_kernel_ofDegree] with v hv
  refine ae_all_iff.2 fun p => ae_all_iff.2 fun j => ae_all_iff.2 fun hp => ae_all_iff.2 fun pos => ?_
  by_cases h : T.prime v = p
  · simp [h]
  · exact (measure_eq_zero_iff_ae_notMem.1 ((hv p j hp pos).trans (if_neg h))).mono fun _ k u => (k u).elim

theorem ae_notMem_closure (hq : q.Prime) {θ : ℝ} (ne : θ ∉ range Int.cast) :
    ∀ᵐ v, T.prime v = q → θ * log q ∉ closure (Pt.u '' localSet (T.kernel v)) := by
  have pos := Primes.log_prime_pos hq
  have top : Tendsto (fun j : ℕ => j * log q) atTop atTop := tendsto_natCast_atTop_atTop.atTop_mul_const pos
  have lim : Tendsto (fun r : ℝ => ENNReal.ofReal (8 * r)) (𝓝[>] 0) (𝓝 0) :=
    ((ENNReal.continuous_ofReal.comp (continuous_const_mul 8)).tendsto' _ _ (by simp)).mono_left nhdsWithin_le_nhds
  have near : ∀ᶠ t in 𝓝 (θ * log q), t / log q ∉ range Int.cast :=
    (Int.isClosedEmbedding_coe_real.isClosed_range.isOpen_compl.preimage (continuous_id.div_const (log q))).mem_nhds
      (by simpa only [mem_preimage, mem_compl_iff, id, mul_div_cancel_right₀ _ pos.ne'] using ne)
  refine ae_iff.2 (nonpos_iff_eq_zero.1 (ge_of_tendsto lim ?_))
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_closedBall_subset near)] with r (hr : 0 < r) miss
  let I (j : ℕ) := closedBall (θ * log q + j * log q) r
  have far : ∀ᶠ j in atTop, ∀ t ∈ I j, 1 ≤ t := (top.eventually_ge_atTop (1 + r - θ * log q)).mono fun j le t ht => by
    linarith [(abs_le.1 (show |t - (θ * log q + j * log q)| ≤ r from ht)).1]
  have set (j) : MeasurableSet (I j \ primePowers) := measurableSet_closedBall.diff countable_primePowers.measurableSet
  let B (j : ℕ) := {v | 1 ≤ T.kernel v (rectangle (I j \ primePowers) univ) * 2}
  have small (j) (far : ∀ t ∈ I j, 1 ≤ t) : volume (B j) ≤ .ofReal (8 * r) := by
    have meas := measurableSet_rectangle (K := K) (set j) .univ
    refine (meas_le_lintegral₀ ((T.measurable_kernel_apply meas).mul_const 2).aemeasurable fun _ h => h).trans ?_
    grw [lintegral_mul_const' _ _ (by simp), ← T.total_apply meas, T.total_base_le (set j) fun t ht => one_pos.trans_le (far t ht.1),
      termMeasure_diff fun _ => le_rfl, setLIntegral_mono' (g := fun _ => .ofReal 2) measurableSet_closedBall
        fun t ht => ENNReal.ofReal_le_ofReal (archDensity_le_two (far t ht))]
    simp [ENNReal.ofReal_mul]
    exact le_of_eq (by ring)
  refine le_trans (measure_mono_ae (t := ⋃ J, ⋂ j ≥ J, B j) ?_) ?_
  · filter_upwards [T.ae_kernel_ofDegree, T.ae_prime_eq] with v one atoms bad
    obtain ⟨above, mem⟩ := Classical.not_imp.1 bad
    obtain ⟨_, close, φ, hφ, rfl⟩ := mem_closure_iff_nhds.1 (not_not.1 mem) _ (ball_mem_nhds _ hr)
    have h := T.isLocalKernel v
    suffices ∀ᶠ j in atTop, v ∈ B j from mem_iUnion.2 (by simpa only [eventually_atTop, mem_iInter] using this)
    filter_upwards [far, eventually_gt_atTop 0, top.eventually (h.eventually_min_le_measure hφ
      (TowerGroup.continuous_u.tendsto φ (closedBall_mem_nhds_of_mem close)) one_lt_two 1)] with j far hj le
    have away := isAway_rectangle (K := K) (s := I j) (isCompact_closedBall ..) isClosed_univ
      fun m => (one_pos.not_ge (far 0 m)).elim
    have le := le away subset_rfl (isAway_ofDegree hq.one_lt hj) (fun x hx => hx.ge) fun ψ hψ x hx => by
      simpa [I, mem_ofDegree.1 hx] using hψ.1
    rw [Measure.real, one q j hq hj, if_pos above, ENNReal.toReal_one, min_self] at le
    have sub : rectangle (I j) univ ≤ᵐ[T.kernel v] rectangle (I j \ primePowers) univ := by
      filter_upwards [atoms] with ψ hψ m
      refine ⟨⟨m.1, fun ⟨p, i, hp, hi, u⟩ => ?_⟩, trivial⟩
      obtain rfl := above.symm.trans (hψ p i hp hi u)
      exact miss (a := ψ.u - j * log q) (by simpa only [mem_closedBall, dist_sub_eq_dist_add_left, I] using m.1)
        ⟨i - j, by rw [u]; push_cast; field⟩
    change 1 ≤ _ * (2 : ℝ≥0∞)
    grw [← measure_mono_ae sub]
    simpa only [ENNReal.ofReal_one, ENNReal.ofReal_mul measureReal_nonneg, ENNReal.ofReal_ofNat,
      ofReal_measureReal (h.ne_top_of_isAway away)] using ENNReal.ofReal_le_ofReal le
  · rw [Monotone.measure_iUnion fun _ _ le => biInter_subset_biInter_left fun _ => le.trans]
    refine iSup_le fun J => ?_
    obtain ⟨j, le, far⟩ := ((eventually_ge_atTop J).and far).exists
    exact (measure_mono (iInter₂_subset j le)).trans (small j far)

theorem ae_isPrimeKernel (hq : q.Prime) : ∀ᵐ v, T.prime v = q → IsPrimeKernel q (T.kernel v) := by
  filter_upwards [T.ae_kernel_ofDegree, ae_all_iff.2 fun θ : ℚ => ae_all_iff.2 (T.ae_notMem_closure hq (θ := θ))]
    with v one none above
  have one {j} (pos : 0 < j) := (one q j hq pos).trans (if_pos above)
  refine ⟨T.isLocalKernel v, hq.one_lt, fun φ mem => ?_, one⟩
  have integer (θ : ℚ) (h : θ * log q ∈ closure (Pt.u '' localSet (T.kernel v))) : ∃ j : ℤ, (j : ℝ) = θ :=
    not_not.1 fun k => none θ k above h
  obtain dense | ⟨a, eq⟩ := (logFrequencies (T.isLocalKernel v).group).dense_or_cyclic
  · obtain ⟨j, e⟩ := integer (1 / 2) (dense _)
    have : 2 * j = 1 := by rify; simp [e]
    omega
  · obtain ⟨ψ, u, hψ⟩ := exists_mem_localSet ((one one_pos).trans_ne one_ne_zero)
    obtain ⟨m, hm⟩ := AddSubgroup.mem_closure_singleton.1 (eq.le ⟨ψ, hψ, rfl⟩)
    obtain ⟨k, hk⟩ := AddSubgroup.mem_closure_singleton.1 (eq.le ⟨φ, mem, rfl⟩)
    rw [mem_ofDegree.1 u, Nat.cast_one, one_mul, zsmul_eq_mul] at hm
    have ne : (m : ℝ) ≠ 0 := left_ne_zero_of_mul (hm.trans_ne (Primes.log_prime_pos hq).ne')
    have e : φ.u = (k / m : ℚ) * log q := by rw [← hm, ← hk, zsmul_eq_mul]; push_cast; field
    obtain ⟨j, hj⟩ := integer (k / m) (subset_closure ⟨φ, mem, e⟩)
    exact ⟨j, hj ▸ e⟩

end Tower

end FontaineMazurTheory.Local
