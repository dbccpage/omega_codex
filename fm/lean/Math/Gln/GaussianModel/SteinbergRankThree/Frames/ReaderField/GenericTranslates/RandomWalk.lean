import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.ConditionalProbability
import Mathlib.Analysis.SpecificLimits.Basic

namespace SteinbergRankThree.Spread
open MeasureTheory Filter Topology Set
open scoped ENNReal Pointwise

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasureSpace G] [BorelSpace G]
  {Λ C V : Set G}

theorem exists_sample (μ : Measure G) [IsProbabilityMeasure μ] (o : IsOpen V) (v : 1 ∈ V) :
    ∃ n > 0, ∃ u : Fin n → G, ∀ O : Set G, {j | ∀ v ∈ V, v * u j ∈ O}.ncard ≤ 2 * μ.real O * n := by
  classical
  obtain ⟨g, d⟩ := TopologicalSpace.exists_dense_seq G
  let D := disjointed fun i => {x | x * (g i)⁻¹ ∈ V}
  have meas : ∀ i, MeasurableSet (D i) := .disjointed fun i => (o.preimage (by fun_prop)).measurableSet
  have all : ⋃ i, D i = univ := iUnion_disjointed.trans <| iUnion_eq_univ_iff.2 fun x =>
    d.exists_mem_open (s := {y | x * y⁻¹ ∈ V}) (o.preimage (by fun_prop)) ⟨x, by simpa⟩
  have one : ∑' i, μ (D i) = 1 := by rw [← measure_iUnion (disjoint_disjointed _) meas, all, measure_univ]
  have sum := ENNReal.hasSum_toReal (f := fun i => μ (D i)) (by simp [one])
  rw [← ENNReal.tsum_toReal_eq (by simp), one] at sum
  obtain ⟨m, big⟩ := (sum.tendsto_sum_nat.eventually_const_lt (u := 3 / 4) (by norm_num)).exists
  let k (i) := ⌊4 * (m + 1) * μ.real (D i)⌋₊
  let ι := Σ i : Fin m, Fin (k i)
  have many : 2 * (m + 1 : ℝ) ≤ Fintype.card ι := by
    have := Finset.sum_le_sum (s := .range m) fun i _ => (Nat.lt_floor_add_one (4 * (m + 1) * μ.real (D i))).le
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_range fun i => (k i : ℝ)] at this
    simp only [Measure.real, Finset.sum_const, Finset.card_range, nsmul_one] at this
    simp only [ι, Fintype.card_sigma, Fintype.card_fin, Nat.cast_sum]; nlinarith [m.cast_nonneg (α := ℝ)]
  let e := (Fintype.equivFin ι).symm
  refine ⟨_, Nat.cast_pos.1 (many.trans_lt' (by positivity)), fun j => g (e j).1, fun O => ?_⟩
  let s : Finset (Fin m) := {i | ∀ v ∈ V, v * g i ∈ O}
  have a : {j | ∀ v ∈ V, v * g (e j).1 ∈ O}.ncard = ∑ i ∈ s, k i := by
    rw [ncard_eq_toFinset_card', Finset.card_equiv e (t := s.sigma fun _ => .univ) (by simp [s, ι])]; simp [ι]
  have b : ∑ i ∈ s, μ.real (D i) ≤ μ.real O := by
    rw [← measureReal_biUnion_finset (f := fun i : Fin m => D i) (fun i _ j _ n => disjoint_disjointed _ (Fin.val_ne_of_ne n)) fun i _ => meas i]
    exact measureReal_mono (iUnion₂_subset fun i h x a => by simpa using (Finset.mem_filter.1 h).2 _ (disjointed_subset _ _ a))
  rw [a, Nat.cast_sum]
  refine (Finset.sum_le_sum fun i _ => Nat.floor_le (by positivity)).trans ?_
  grw [← Finset.mul_sum, b, ← many]; linarith

variable [T2Space G] [LocallyCompactSpace G] [(volume : Measure G).IsHaarMeasure] [(volume : Measure G).IsMulRightInvariant]
  (c : IsCompact C) (h : ∀ g, ∃ γ ∈ Λ, g * γ ∈ C)
include c h

omit [SecondCountableTopology G] in
theorem exists_step : ∃ ν : Measure G, IsProbabilityMeasure ν ∧ ∃ θ < 1, ∀ (φ : G → ℝ≥0∞) d, (∀ γ ∈ Λ, ∀ g, φ (g * γ) = φ g) →
    (∀ g g', φ g ≤ φ g' + d) → ∀ g g', ∫⁻ u, φ (u * g) ∂ν ≤ ∫⁻ u, φ (u * g') ∂ν + θ * d := by
  obtain ⟨V, k, v⟩ := exists_compact_mem_nhds (1 : G)
  let A := V ∪ V * C⁻¹
  have a : IsCompact A := k.union (k.mul c.inv)
  have p := (Measure.measure_pos_of_mem_nhds volume v).ne'
  have q : volume A ≠ 0 := mt (measure_mono_null subset_union_left) p
  refine ⟨ProbabilityTheory.cond volume A, ProbabilityTheory.cond_isProbabilityMeasure_of_finite q a.measure_ne_top,
    (volume A)⁻¹ * (volume A - volume V), ?_, fun φ d inv osc g g' => ?_⟩
  · rw [← ENNReal.div_eq_inv_mul, ENNReal.div_lt_iff (.inl q) (.inl a.measure_ne_top), one_mul]; exact ENNReal.sub_lt_self a.measure_ne_top q p
  have split (g) : ∃ B, volume B = volume A - volume V ∧ ∫⁻ u in A, φ (u * g) = (∫⁻ u in V, φ u) + ∫⁻ u in B, φ u := by
    obtain ⟨γ, m, b⟩ := h g
    have s : V ⊆ (· * (g * γ)⁻¹) ⁻¹' A := fun v m => .inr (mul_mem_mul m (inv_mem_inv.2 b))
    refine ⟨(· * (g * γ)⁻¹) ⁻¹' A \ V, by rw [measure_sdiff s k.nullMeasurableSet k.measure_ne_top, measure_preimage_mul_right], ?_⟩
    conv_rhs => arg 1; rw [← inter_eq_right.2 s]
    rw [lintegral_inter_add_sdiff _ _ k.measurableSet,
      ← (measurePreserving_mul_right volume (g * γ)⁻¹).setLIntegral_comp_preimage_emb (MeasurableEquiv.mulRight _).measurableEmbedding]
    exact lintegral_congr fun u => by rw [← inv γ m]; simp [mul_assoc]
  obtain ⟨B, b, e⟩ := split g
  obtain ⟨B', b', e'⟩ := split g'
  have up (g) : φ g ≤ (⨅ g, φ g) + d := by rw [ENNReal.iInf_add]; exact le_iInf (osc g)
  simp only [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul]
  rw [mul_assoc, ← mul_add, e, e', add_assoc]
  gcongr _ * (_ + ?_)
  refine (lintegral_mono up).trans (le_trans ?_ (add_le_add_left (lintegral_mono (iInf_le φ)) _))
  simp only [setLIntegral_const, b, b', add_mul, mul_comm d, le_rfl]

theorem exists_walk {ε : ℝ} (p : 0 < ε) : ∃ μ : Measure G, IsProbabilityMeasure μ ∧ ∀ O : Set G, MeasurableSet O →
    (∀ γ ∈ Λ, ∀ g, g * γ ∈ O ↔ g ∈ O) → ∀ g g', μ.real {u | u * g ∈ O} ≤ μ.real {u | u * g' ∈ O} + ε := by
  obtain ⟨ν, _, θ, t, step⟩ := exists_step c h
  have key (n : ℕ) : ∃ μ : Measure G, IsProbabilityMeasure μ ∧ ∀ O : Set G, MeasurableSet O →
      (∀ γ ∈ Λ, ∀ g, g * γ ∈ O ↔ g ∈ O) → ∀ g g', μ {u | u * g ∈ O} ≤ μ {u | u * g' ∈ O} + θ ^ n := by
    induction n with
    | zero => exact ⟨ν, ‹_›, fun _ _ _ _ _ => le_add_left (by simpa using prob_le_one)⟩
    | succ n ih =>
      obtain ⟨μ, _, ih⟩ := ih
      have f : Measurable fun p : G × G => p.2 * p.1 := by fun_prop
      refine ⟨(ν.prod μ).map fun p => p.2 * p.1, ⟨by rw [Measure.map_apply f .univ]; simp⟩, fun O m inv g g' => ?_⟩
      have e (g) : (ν.prod μ).map (fun p => p.2 * p.1) {u | u * g ∈ O} = ∫⁻ a, μ {u | u * (a * g) ∈ O} ∂ν := by
        have m : MeasurableSet {u | u * g ∈ O} := measurable_mul_const g m
        rw [Measure.map_apply f m, Measure.prod_apply (f m)]; simp [mul_assoc]
      rw [e, e, pow_succ']
      exact step (fun g => μ {u | u * g ∈ O}) _ (fun γ m g => by simp only [← mul_assoc, inv γ m]) (ih O m inv) g g'
  obtain ⟨n, l⟩ := ((ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one t).eventually_le_const (ENNReal.ofReal_pos.2 p)).exists
  obtain ⟨μ, _, k⟩ := key n
  refine ⟨μ, ‹_›, fun O m inv g g' => ?_⟩
  simpa [p.le, Measure.real] using ENNReal.toReal_le_add ((k O m inv g g').trans (add_le_add_right l _)) (by simp) (by simp)

theorem exists_translates (v : V ∈ 𝓝 1) {ε : ℝ} (p : 0 < ε) : ∃ n > 0, ∃ u : Fin n → G, ∀ A : Set G, (∀ γ ∈ Λ, ∀ g, g * γ ∈ A ↔ g ∈ A) →
    ∀ m > 0, ∀ k : Fin m → G, (∀ g, {i | g * k i ∈ A}.ncard ≤ ε * m) → ∀ g, {j | ∀ v ∈ V, v * u j * g ∈ A}.ncard ≤ 4 * ε * n := by
  classical
  obtain ⟨μ, _, walk⟩ := exists_walk c h p
  obtain ⟨n, pos, u, sample⟩ := exists_sample μ isOpen_interior (mem_interior_iff_mem_nhds.2 v)
  refine ⟨n, pos, u, fun A inv m q k few g => ?_⟩
  have meas (g) : MeasurableSet {u | u * g ∈ interior A} := measurable_mul_const g measurableSet_interior
  replace walk := walk (interior A) measurableSet_interior (fun γ m => Set.ext_iff.1 <|
    ((Homeomorph.mulRight γ).preimage_interior A).trans (congrArg _ (ext (inv γ m)))) g
  have a : ∑ i, μ {u | u * k i ∈ interior A} ≤ .ofReal (ε * m) := by
    simp only [← lintegral_indicator_one (meas _)]
    rw [← lintegral_finsetSum _ fun i _ => measurable_one.indicator (meas _)]
    refine lintegral_le_const (.of_forall fun g => ?_)
    grw [← few g, ← ncard_le_ncard (s := {i | g * k i ∈ interior A}) (t := {i | g * k i ∈ A}) fun _ m => interior_subset (s := A) m]
    simp [indicator_apply, ncard_eq_toFinset_card']
  replace a := ENNReal.toReal_le_of_le_ofReal (by positivity) a
  rw [ENNReal.toReal_sum (by simp)] at a
  have b : μ.real {u | u * g ∈ interior A} ≤ 2 * ε := le_of_mul_le_mul_left (a := (m : ℝ)) (by
    have := Finset.sum_le_sum (s := .univ) fun i _ => walk (k i)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Measure.real] at this ⊢
    linarith) (by positivity)
  refine le_trans ?_ ((sample {u | u * g ∈ interior A}).trans (by grw [b]; linarith))
  refine Nat.cast_le.2 (ncard_le_ncard fun j l v m => ?_)
  have := interior_mono (t := Homeomorph.mulRight (u j * g) ⁻¹' A) (fun v m => by simpa [mul_assoc] using l v m) m
  rw [← Homeomorph.preimage_interior] at this; simpa [mul_assoc] using this

end SteinbergRankThree.Spread
