import Gln.Reciprocity.FontaineMazur.Local.WeilGroups.TriangleInequality

noncomputable section

open MeasureTheory Set Real Filter Topology Metric
open scoped Pointwise

namespace FontaineMazurTheory.Local

variable {K : Type} {q j : ℕ} {φ : Pt K}

def ofDegree (q j : ℕ) : Set (Pt K) := {φ | φ.u = j * log q}

@[simp] theorem mem_ofDegree : φ ∈ ofDegree q j ↔ φ.u = j * log q := .rfl

variable [Group K] [TowerGroup K] {κ : Measure (Pt K)}

theorem isCompact_ofDegree (q j : ℕ) : IsCompact (ofDegree q j : Set (Pt K)) := by
  convert isCompact_range (f := fun k : K => Pt.mk (j * log q) k) (by fun_prop)
  ext x
  simp [Pt.ext_iff, eq_comm]

theorem isAway_ofDegree (hq : 1 < q) (hj : 0 < j) : IsAway (ofDegree q j : Set (Pt K)) :=
  ⟨isCompact_ofDegree q j, (mul_pos (by positivity) (log_pos (mod_cast hq))).ne⟩

structure IsPrimeKernel (q : ℕ) (κ : Measure (Pt K)) : Prop extends IsLocalKernel κ where
  one_lt : 1 < q
  exists_degree : ∀ φ ∈ localSet κ, ∃ j : ℤ, φ.u = j * log q
  measure_ofDegree : ∀ {j}, 0 < j → κ (ofDegree q j) = 1

namespace IsPrimeKernel

variable (h : IsPrimeKernel q κ)
include h

theorem log_pos : 0 < log q := Real.log_pos (mod_cast h.one_lt)

theorem real_ofDegree (hj : 0 < j) : κ.real (ofDegree q j) = 1 := by simp [Measure.real, h.measure_ofDegree hj]

theorem exists_mem (j : ℕ) : ∃ φ ∈ localSet κ, φ.u = j * log q := by
  obtain ⟨φ, u, mem⟩ := exists_mem_localSet ((h.measure_ofDegree one_pos).trans_ne one_ne_zero)
  exact ⟨φ ^ j, h.pow_mem mem j, by simp_all⟩

theorem u_eq {ψ : Pt K} (hφ : φ ∈ localSet κ) (hψ : ψ ∈ localSet κ) (near : |ψ.u - φ.u| < log q) : ψ.u = φ.u := by
  obtain ⟨i, hi⟩ := h.exists_degree φ hφ
  obtain ⟨j, hj⟩ := h.exists_degree ψ hψ
  rw [hi, hj, ← sub_mul, abs_mul, abs_of_pos h.log_pos, mul_lt_iff_lt_one_left h.log_pos] at near
  rw [hi, hj, sub_eq_zero.1 (Int.abs_lt_one_iff.1 (show |j - i| < 1 from mod_cast near))]

theorem eventually_u_eq (hφ : φ ∈ localSet κ) : ∀ᶠ ψ in 𝓝 φ, ψ ∈ localSet κ → ψ.u = φ.u := by
  filter_upwards [TowerGroup.continuous_u.tendsto φ (ball_mem_nhds _ h.log_pos)] with ψ near hψ using h.u_eq hφ hψ near

theorem tendsto_degree : Tendsto (fun j : ℕ => j * log q) atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_mul_const h.log_pos

theorem eventually_le_measure {O : Set (Pt K)} (hO : IsOpen O) {ι : Type*} (s : Finset ι) (g : ι → Pt K)
    (mem : ∀ i ∈ s, g i ∈ localSet κ ∧ (g i).u = 0) (cover : ∀ x ∈ localSet κ, x.u = 0 → ∃ i ∈ s, (g i)⁻¹ * x ∈ O) :
    ∀ᶠ j : ℕ in atTop, ∀ φ ∈ localSet κ, φ.u = j * log q →
      (2 * s.card : ℝ)⁻¹ ≤ κ.real (ofDegree q j ∩ {x | x * φ⁻¹ ∈ O}) := by
  obtain ⟨C, compact, sub, eq⟩ := ((isCompact_ofDegree q 0).inter_right (isClosed_localSet κ)).finite_compact_cover s
    (fun i => {x | (g i)⁻¹ * x ∈ O}) (fun i _ => hO.preimage (by fun_prop))
    fun x hx => by simpa using cover x hx.2 (by simpa using hx.1)
  have near (i) : ∀ᶠ ψ in 𝓝 (g i)⁻¹, ∀ x ∈ C i, ψ * x ∈ O :=
    (compact i).eventually_forall_of_forall_eventually fun x hx => tendsto_mul (hO.mem_nhds (sub i hx))
  filter_upwards [eventually_gt_atTop 0, h.tendsto_degree.eventually <| s.eventually_all.2 fun i hi =>
    h.eventually_min_le_measure (h.inv_mem (mem i hi).1) ((near i).and (h.eventually_u_eq (h.inv_mem (mem i hi).1)))
      one_lt_two 1] with j pos far φ hφ u
  have away := isAway_ofDegree (K := K) h.one_lt pos
  let B (i) := ofDegree q j ∩ {x | x * φ⁻¹ ∈ C i}
  have each (i) (hi : i ∈ s) : κ.real (B i) ≤ κ.real (ofDegree q j ∩ {x | x * φ⁻¹ ∈ O}) * 2 := by
    refine le_trans (le_min le_rfl ?_) (far i hi (B := B i) away inter_subset_left
      (away.inter ((compact i).isClosed.preimage (by fun_prop))) (fun x hx => hx.1.ge) fun ψ hψ x hx => ⟨?_, ?_⟩)
    · exact (measureReal_mono inter_subset_left (h.ne_top_of_isAway away)).trans (h.real_ofDegree pos).le
    · simpa [hψ.1.2 hψ.2, (mem i hi).2] using hx.1
    · simpa [mul_assoc] using hψ.1.1 _ hx.2
  have whole : 1 ≤ ∑ i ∈ s, κ.real (B i) := by
    grw [← measureReal_biUnion_finset_le, ← h.real_ofDegree pos, ← real_inter_localSet]
    refine measureReal_mono (fun x hx => ?_)
      (measure_ne_top_of_subset (iUnion₂_subset fun _ _ => inter_subset_left) (h.ne_top_of_isAway away))
    obtain ⟨i, hi, m⟩ := mem_iUnion₂.1 ((Set.ext_iff.1 eq (x * φ⁻¹)).1
      ⟨by simp [u, mem_ofDegree.1 hx.1], h.mul_mem hx.2 (h.inv_mem hφ)⟩)
    exact mem_iUnion₂.2 ⟨i, hi, hx.1, m⟩
  grw [Finset.sum_le_card_nsmul s _ _ each, nsmul_eq_mul] at whole
  rw [← one_div]
  exact div_le_of_le_mul₀ (by positivity) measureReal_nonneg (by linarith)

theorem eventually_integral_le {f : K → ℝ} (hf : Continuous f) (hφ : φ ∈ localSet κ) {m : ℕ} (u : φ.u = m * log q)
    {ε : ℝ} (pos : 0 < ε) : ∀ᶠ j : ℕ in atTop,
      ∫ x in ofDegree q j, f (φ.sheet * x.sheet) ∂κ ≤ (∫ x in ofDegree q (j + m), f x.sheet ∂κ) + 2 * ε := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have bound (k) := abs_le.1 (hM k trivial)
  have near : ∀ᶠ ψ in 𝓝 φ, ∀ k ∈ univ, f (φ.sheet * k) < f (ψ.sheet * k) + ε :=
    isCompact_univ.eventually_forall_of_forall_eventually fun k _ =>
      (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (by simpa)
  filter_upwards [eventually_gt_atTop 0, h.tendsto_degree.eventually <|
    h.eventually_min_le hφ (near.and (h.eventually_u_eq hφ)) pos (M + M)] with j hj far
  have hB := isAway_ofDegree (K := K) h.one_lt hj
  have hA := isAway_ofDegree (K := K) h.one_lt (show 0 < j + m by omega)
  have key := far (D := fun x => f (φ.sheet * x.sheet) + M) (E := fun x => f x.sheet + (M + 2 * ε)) hA hB (by fun_prop)
    (by fun_prop) (fun x => by dsimp; linarith [(bound x.sheet).1])
    (fun x => by dsimp; linarith [(bound (φ.sheet * x.sheet)).1]) (fun x hx => hx.ge) fun ψ hψ x hx =>
      ⟨by simp [hψ.1.2 hψ.2, u, mem_ofDegree.1 hx]; ring, by dsimp; linarith [hψ.1.1 x.sheet trivial]⟩
  have le : ∫ x in ofDegree q j, f (φ.sheet * x.sheet) ∂κ ≤ M := by
    simpa [h.real_ofDegree hj] using setIntegral_mono (h.integrableOn_of_isAway hB (by fun_prop))
      (h.integrableOn_of_isAway hB continuous_const) fun x => (bound (φ.sheet * x.sheet)).2
  rw [integral_add (h.integrableOn_of_isAway hB (by fun_prop)) (h.integrableOn_of_isAway hB continuous_const),
    integral_add (h.integrableOn_of_isAway hA (by fun_prop)) (h.integrableOn_of_isAway hA continuous_const),
    setIntegral_const, setIntegral_const, h.real_ofDegree hj, h.real_ofDegree (by omega), one_smul, one_smul,
    min_eq_left (by linarith)] at key
  linarith

theorem tendsto_integral_sub {f : K → ℝ} (hf : Continuous f) (hφ : φ ∈ localSet κ) {m : ℕ} (u : φ.u = m * log q) :
    Tendsto (fun j => (∫ x in ofDegree q j, f (φ.sheet * x.sheet) ∂κ) - ∫ x in ofDegree q (j + m), f x.sheet ∂κ)
      atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε pos => ?_
  have pos' : 0 < ε / 3 := by positivity
  filter_upwards [h.eventually_integral_le hf hφ u pos', h.eventually_integral_le (f := fun k => -f k) hf.neg hφ u pos']
    with j le ge
  simp only [integral_neg] at ge
  rw [dist_zero_right, norm_eq_abs, abs_lt]
  constructor <;> linarith

end IsPrimeKernel

end FontaineMazurTheory.Local
