import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Equidistribution.ClosedSetBound

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

open Metric Frobenius

variable {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} {K : Type} [Group K] [CompactGroup K] {V : Frobenius P K}
  {𝓠 : Filter ℕ} {𝓜 : Filter (Set K → ℝ → G.Sub)} {Ω C : Set K} {ε : ℝ}

namespace HeckeEquidistribution

open Primes

theorem integrable (f : C(K, ℝ)) (μ : Measure K) [IsFiniteMeasure μ] : Integrable f μ :=
  f.2.integrable_of_hasCompactSupport (.of_compactSpace _)

variable (V) in
def bias (p : ℕ) : C(K, ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∫ g, f g ∂V.law p - ∫ g, f g
  map_add' f f' := by simp only [ContinuousMap.add_apply, integral_add (integrable f _) (integrable f' _)]; ring
  map_smul' c f := by simp [integral_const_mul, mul_sub]

theorem bias_apply (p : ℕ) (f : C(K, ℝ)) : bias V p f = ∫ g, f g ∂V.law p - ∫ g, f g := rfl

theorem abs_bias_le {p : ℕ} {f : C(K, ℝ)} (hp : p.Prime) (le : ∀ k, |f k| ≤ ε) : |bias V p f| ≤ 2 * ε := by
  have := V.isProbabilityMeasure hp
  have bound (μ : Measure K) [IsProbabilityMeasure μ] : |∫ g, f g ∂μ| ≤ ε := by
    simpa using norm_integral_le_of_norm_le_const (μ := μ) (f := f) (.of_forall le)
  exact (abs_sub ..).trans (by linarith [bound (V.law p), bound volume])

theorem sum_steps_mem {t η : ℝ} (ht : 0 ≤ t) (hη : 0 < η) (n : ℕ) :
    (∑ k ∈ Finset.range n, if k * η ≤ t then η else 0) ∈ Icc (min t (n * η)) (min (t + η) (n * η)) := by
  induction n with
  | zero => simp; positivity
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ, add_one_mul]
    generalize (∑ k ∈ Finset.range n, if k * η ≤ t then η else 0) = s, n * η = a at *
    grind

theorem low_bias (base : G.HasBaseCurve P) (h : V.IsCover G 𝓠) (f : C(K, ℝ)) : Low (bias V · f) := .of_approx fun η hη => by
  obtain ⟨n, large⟩ := Archimedean.arch (2 * ‖f‖) hη
  rw [nsmul_eq_mul] at large
  let C (k : ℕ) := {g | k * η ≤ f g + ‖f‖}
  have closed (k) : IsClosed (C k) := isClosed_le (by fun_prop) (by fun_prop)
  let step (g : K) := ∑ k ∈ Finset.range n, (C k).indicator (fun _ => η) g
  have between (g) : step g ∈ Icc (f g + ‖f‖) (f g + (‖f‖ + η)) := by
    obtain ⟨_, _⟩ := abs_le.1 (f.norm_coe_le_norm g)
    have := sum_steps_mem (t := f g + ‖f‖) (by linarith) hη n
    simp only [step, indicator_apply, C, mem_setOf_eq]
    exact Icc_subset_Icc (le_min le_rfl (by linarith)) (min_le_of_left_le (by linarith)) this
  have means (μ : Measure K) [IsProbabilityMeasure μ] :
      ∑ k ∈ Finset.range n, η * μ.real (C k) ∈ Icc (∫ g, f g ∂μ + ‖f‖) (∫ g, f g ∂μ + (‖f‖ + η)) := by
    have int (k) (_ : k ∈ Finset.range n) := (integrable_const (μ := μ) η).indicator (closed k).measurableSet
    have shift (c : ℝ) : ∫ g, f g ∂μ + c = ∫ g, f g + c ∂μ := by simp [integral_add (integrable f μ) (integrable_const c)]
    have eq : ∫ g, step g ∂μ = ∑ k ∈ Finset.range n, η * μ.real (C k) := (integral_finset_sum _ int).trans
      (Finset.sum_congr rfl fun k _ => (integral_indicator_const _ (closed k).measurableSet).trans (mul_comm ..))
    rw [← eq, shift, shift]
    exact ⟨integral_mono ((integrable f μ).add (integrable_const _)) (integrable_finset_sum _ int) fun g => (between g).1,
      integral_mono (integrable_finset_sum _ int) ((integrable f μ).add (integrable_const _)) fun g => (between g).2⟩
  refine ⟨_, Low.sum (fun k => (low_of_isClosed base h (closed k)).const_mul hη) n, fun p hp => ?_⟩
  have := V.isProbabilityMeasure hp
  simp only [mul_sub, Finset.sum_sub_distrib, bias_apply]
  linarith [(means (V.law p)).1, (means volume).2]

def cutoff (n : ℕ) (u : ℝ) : ℝ := max 0 (min 1 (n + 1 - |u|))

variable (V) in
def error (n : ℕ) (x : ℝ) : C(ℝ × K, ℝ) →ₗ[ℝ] ℝ :=
  ∑ p ∈ between (exp (x - (n + 1))) (exp (x - -(n + 1))),
    (log p / p * cutoff n (x - log p)) • bias V p ∘ₗ ⟨⟨fun D => D.curry (x - log p), fun _ _ => rfl⟩, fun _ _ => rfl⟩

theorem error_apply (n : ℕ) (x : ℝ) (D : C(ℝ × K, ℝ)) : error V n x D = ∑ p ∈ between (exp (x - (n + 1))) (exp (x - -(n + 1))),
    log p / p * cutoff n (x - log p) * bias V p (D.curry (x - log p)) := LinearMap.sum_apply ..

theorem tendsto_error_of_approx {F : Filter ℝ} {n : ℕ} {D : C(ℝ × K, ℝ)}
    (h : ∀ η > (0 : ℝ), ∀ S, IsCompact S → ∃ D', Tendsto (error V n · D') F (𝓝 0) ∧ ∀ a ∈ S, |D a - D' a| ≤ η) :
    Tendsto (error V n · D) F (𝓝 0) := Metric.tendsto_nhds.2 fun ε pos => by
  obtain ⟨η, hη, small⟩ := exists_pos_mul_lt (half_pos pos) (8 * (2 * (n + 1) + 1))
  obtain ⟨D', lim, near⟩ := h η hη _ ((isCompact_Icc (a := -(n + 1 : ℝ)) (b := n + 1)).prod isCompact_univ)
  filter_upwards [Metric.tendsto_nhds.1 lim _ (half_pos pos)] with x lt
  have : dist (error V n x D) (error V n x D') ≤ 4 * (2 * (n + 1) + 1) * (2 * η) := by
    rw [Real.dist_eq, ← map_sub, error_apply]
    refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum (g := fun p : ℕ => log p / p * (2 * η)) fun p mem => ?_).trans ?_)
    · obtain ⟨hp, _, _⟩ := mem_between_exp.1 mem
      rw [abs_mul, abs_of_nonneg (mul_nonneg (weight_nonneg p) (le_max_left ..) : 0 ≤ _ * cutoff n _)]
      exact mul_le_mul (mul_le_of_le_one_right (weight_nonneg p) (max_le zero_le_one (min_le_left ..)))
        (abs_bias_le hp fun k => near (x - log p, k) ⟨⟨by linarith, by linarith⟩, trivial⟩) (abs_nonneg _) (weight_nonneg p)
    · rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (sum_weight_le (by positivity) fun p mem =>
        (mem_between_exp.1 mem).imp_right (.imp_right fun _ => by linarith)) (by positivity)
  linarith [dist_triangle (error V n x D) (error V n x D') 0]

theorem tendsto_error (base : G.HasBaseCurve P) (h : V.IsCover G 𝓠) (n : ℕ) (D : C(ℝ × K, ℝ)) :
    Tendsto (error V n · D) mostly (𝓝 0) := tendsto_error_of_approx fun η hη S hS => by
  let products : Submonoid C(ℝ × K, ℝ) :=
    { carrier := {D | ∃ (w : C(ℝ, ℝ)) (f : C(K, ℝ)), ∀ a, D a = w a.1 * f a.2}
      one_mem' := ⟨1, 1, by simp⟩
      mul_mem' := fun ⟨w, f, h⟩ ⟨w', f', h'⟩ => ⟨w * w', f * f', fun a => by simp [h, h']; ring⟩ }
  have separates : (Algebra.adjoin ℝ (products : Set C(ℝ × K, ℝ))).SeparatesPoints := fun a b ne => by
    by_cases eq : a.1 = b.1
    · exact ⟨_, ⟨⟨fun a => dist a.2 b.2, by fun_prop⟩, Algebra.subset_adjoin ⟨1, ⟨(dist · b.2), by fun_prop⟩, by simp⟩, rfl⟩,
        by simpa using fun h => ne (Prod.ext eq h)⟩
    · exact ⟨_, ⟨.fst, Algebra.subset_adjoin ⟨.id ℝ, 1, by simp⟩, rfl⟩, eq⟩
  obtain ⟨D', mem, near⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints separates D hS hη
  refine ⟨D', ?_, fun a ha => (abs_sub_comm ..).trans_le (near a ha).le⟩
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, Submonoid.closure_eq] at mem
  clear near
  induction mem using Submodule.span_induction with
  | zero => simpa only [map_zero] using tendsto_const_nhds
  | add _ _ _ _ a b => simpa using a.add b
  | smul c _ _ a => simpa using a.const_mul c
  | mem D mem =>
    obtain ⟨w, f, eq⟩ := mem
    have zero (v) (out : v ∉ Icc (-(n + 1 : ℝ)) (n + 1)) : cutoff n v * w v = 0 :=
      mul_eq_zero_of_left (max_eq_left (min_le_of_right_le (sub_nonpos.2 (not_le.1 (mt abs_le.1 out)).le))) _
    refine ((low_bias base h f).tendsto_primeSum (by simpa only [map_neg, Pi.neg_def] using low_bias base h (-f))
      (by unfold cutoff; fun_prop) (by positivity) zero).congr fun x => ?_
    rw [primeSum_eq_sum_between _ zero, error_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [show D.curry (x - log p) = w (x - log p) • f from ContinuousMap.ext fun k => eq _, _root_.map_smul, smul_eq_mul]; ring

theorem exists_seq (base : G.HasBaseCurve P) (h : V.IsCover G 𝓠) :
    ∃ x : ℕ → ℝ, Tendsto x atTop atTop ∧ ∀ n D, Tendsto (error V n · D) (atTop.map x) (𝓝 0) := by
  obtain ⟨D, dense⟩ := TopologicalSpace.exists_dense_seq C(ℝ × K, ℝ)
  let F := atTop ⊓ ⨅ i : ℕ × ℕ, comap (error V i.1 · (D i.2)) (𝓝 0)
  have : F.NeBot := neBot_of_le (le_inf mostly_le (le_iInf fun _ => (tendsto_error base h ..).le_comap))
  obtain ⟨x, lim⟩ := exists_seq_tendsto F
  simp only [F, tendsto_inf, tendsto_iInf, tendsto_comap_iff] at lim
  refine ⟨x, lim.1, fun n D' => tendsto_error_of_approx fun η hη S hS => ?_⟩
  obtain ⟨k, near⟩ := dense.mem_nhds (Metric.tendstoUniformlyOn_iff.1
    (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1 (tendsto_id (x := 𝓝 D')) S hS) η hη)
  exact ⟨D k, lim.2 (n, k), fun a ha => (near a ha).le⟩

end HeckeEquidistribution

open HeckeEquidistribution Primes in
theorem Frobenius.IsCover.equidistributed (base : G.HasBaseCurve P) (h : V.IsCover G 𝓠) :
    ∃ x : ℕ → ℝ, Tendsto x atTop atTop ∧ ∀ D : ℝ × K → ℝ, Continuous D → HasCompactSupport D →
      Tendsto (fun n => ∑' p : ℕ, log p / p * ∫ g, D (x n - log p, g) ∂V.law p) atTop (𝓝 (∫ a, D a)) := by
  obtain ⟨x, far, lim⟩ := exists_seq base h
  refine ⟨x, far, fun D hD support => ?_⟩
  obtain ⟨R, bound⟩ := support.isCompact.exists_bound_of_continuousOn continuous_fst.continuousOn
  obtain ⟨n, le⟩ := exists_nat_ge R
  have zero {u : ℝ} (out : ¬|u| ≤ n) (k) : D (u, k) = 0 := by_contra fun ne => out ((bound _ (subset_tsupport D ne)).trans le)
  have zero' {u : ℝ} (out : u ∉ Icc (-(n + 1 : ℝ)) (n + 1)) := zero (u := u) fun le => out (abs_le.1 (by linarith))
  have base (u) (out : u ∉ Icc (-(n + 1 : ℝ)) (n + 1)) : ∫ k, D (u, k) = 0 := by simp [zero' out]
  have main := hasDensity_one.tendsto_primeSum (D := fun u => ∫ k, D (u, k))
    (by simpa using continuous_parametric_integral_of_continuous (μ := volume) (f := fun u (k : K) => D (u, k)) hD isCompact_univ)
    (.intro isCompact_Icc base)
  have total := (lim n ⟨D, hD⟩).add (main.mono_left far)
  rw [zero_add, one_mul, tendsto_map'_iff] at total
  rw [Measure.volume_eq_prod, integral_prod _ (hD.integrable_of_hasCompactSupport support)]
  refine Tendsto.congr (fun i => ?_) total
  rw [Function.comp, primeSum_eq_sum_between _ base, error_apply, ← Finset.sum_add_distrib, tsum_eq_sum]
  · refine Finset.sum_congr rfl fun p _ => ?_
    by_cases near : |x i - log p| ≤ n
    · rw [cutoff, min_eq_left (by linarith)]; simp [bias_apply]; ring
    · simp [bias_apply, zero near]
  · intro p out
    by_cases hp : p.Prime
    · simp [zero' (u := x i - log p) fun mem => out (mem_between_exp.2 ⟨hp, by linarith [mem.2], by linarith [mem.1]⟩)]
    · simp [V.law_eq_zero hp]

end FontaineMazurTheory.Monodromy
