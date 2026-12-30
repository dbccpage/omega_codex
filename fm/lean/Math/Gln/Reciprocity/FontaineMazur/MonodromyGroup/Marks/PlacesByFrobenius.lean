import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Marks.Defs
import Gln.Reciprocity.FontaineMazur.Ground.Lattice.Chart

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

variable {Λ : DepthSpace} {P : PrimeDepths Λ} {K : Type} [Group K] [CompactGroup K] (V : Frobenius P K) {p : ℕ}
  {C C' : Set K} {κ : Type*} {s : Finset κ} {A : κ → Set K} {d : Λ}

theorem size_prime_le_log (P : PrimeDepths Λ) (p : ℕ) : size (P p) ≤ log p := by
  by_cases hp : p.Prime
  · exact (P.size_eq hp).le
  · rw [show P p = 0 from P.eq_zero hp, size_zero]; positivity

namespace Frobenius

theorem isProbabilityMeasure (hp : p.Prime) : IsProbabilityMeasure (V.law p) := ⟨by simp [V.law_univ, hp]⟩

theorem law_eq_zero (hp : ¬p.Prime) : V.law p = 0 := Measure.measure_univ_eq_zero.1 (by simp [V.law_univ, hp])

instance (p : ℕ) : IsZeroOrProbabilityMeasure (V.law p) := ⟨by rw [V.law_univ]; split_ifs <;> simp⟩

theorem integrable_indicator (p : ℕ) (m : MeasurableSet C) : Integrable (C.indicator (1 : K → ℝ)) ((log p).toNNReal • V.law p) :=
  (integrable_const 1).indicator m

@[simp] theorem above_univ (p : ℕ) : V.above p univ = P p := by rw [above, indicator_univ, V.chart_one]

@[simp] theorem above_empty (p : ℕ) : V.above p ∅ = 0 := by simp [above]

theorem above_mono (p : ℕ) (m : MeasurableSet C) (m' : MeasurableSet C') (sub : C ⊆ C') : V.above p C ≤ V.above p C' :=
  (V.chart p).mono (V.integrable_indicator p m) (V.integrable_indicator p m') (indicator_le_indicator_of_subset sub zero_le_one)

theorem above_nonneg (p : ℕ) (m : MeasurableSet C) : 0 ≤ V.above p C := by simpa using V.above_mono p .empty m (empty_subset _)

theorem above_le (p : ℕ) (m : MeasurableSet C) : V.above p C ≤ P p := by simpa using V.above_mono p m .univ (subset_univ _)

theorem above_of_not_prime (hp : ¬p.Prime) (m : MeasurableSet C) : V.above p C = 0 :=
  ((V.above_le p m).trans_eq (P.eq_zero hp)).antisymm (V.above_nonneg p m)

theorem size_above (p : ℕ) (m : MeasurableSet C) : size (V.above p C) = log p * (V.law p).real C := by
  rw [above, (V.chart p).size_eq (V.integrable_indicator p m), integral_smul_nnreal_measure, integral_indicator_one m,
    NNReal.smul_def, coe_toNNReal _ (by positivity), smul_eq_mul]

theorem size_above_le (p : ℕ) (m : MeasurableSet C) : size (V.above p C) ≤ log p :=
  (size_mono (V.above_le p m)).trans (size_prime_le_log P p)

theorem size_above_div (p : ℕ) (m : MeasurableSet C) : size (V.above p C) / log p = (V.law p).real C := by
  rw [V.size_above p m]
  by_cases hp : p.Prime
  · exact mul_div_cancel_left₀ _ (log_pos (mod_cast hp.one_lt)).ne'
  · simp [V.law_eq_zero hp]

theorem above_inter (p : ℕ) (m : MeasurableSet C) (m' : MeasurableSet C') : V.above p (C ∩ C') = V.above p C ⊓ V.above p C' := by
  refine Eq.trans (congrArg (V.chart p) (funext fun k => ?_))
    ((V.chart p).map_inf (V.integrable_indicator p m) (V.integrable_indicator p m'))
  by_cases h : k ∈ C <;> by_cases h' : k ∈ C' <;> simp [h, h']

theorem above_union (p : ℕ) (m : MeasurableSet C) (m' : MeasurableSet C') : V.above p (C ∪ C') = V.above p C ⊔ V.above p C' := by
  refine Eq.trans (congrArg (V.chart p) (funext fun k => ?_))
    ((V.chart p).map_sup (V.integrable_indicator p m) (V.integrable_indicator p m'))
  by_cases h : k ∈ C <;> by_cases h' : k ∈ C' <;> simp [h, h']

theorem above_inf_eq_zero (p : ℕ) (m : MeasurableSet C) (m' : MeasurableSet C') (h : Disjoint C C') :
    V.above p C ⊓ V.above p C' = 0 := by rw [← V.above_inter p m m', h.inter_eq, above_empty]

theorem above_add_above (p : ℕ) (m : MeasurableSet C) (m' : MeasurableSet C') (h : Disjoint C C') :
    V.above p C + V.above p C' = V.above p (C ∪ C') := by
  rw [V.above_union p m m', Depth.sup_eq_add (V.above_inf_eq_zero p m m' h)]

theorem above_add_compl (p : ℕ) (m : MeasurableSet C) : V.above p C + V.above p Cᶜ = P p := by
  simp [V.above_add_above p m m.compl disjoint_compl_right]

theorem inf_above_add_inf_compl (hd : d ∈ Icc 0 (P p)) (m : MeasurableSet C) : d ⊓ V.above p C + d ⊓ V.above p Cᶜ = d := by
  have a := V.above_nonneg p m
  have b := V.above_nonneg p m.compl
  refine le_antisymm ?_ ((Depth.inf_add_le hd.1 a b).trans' (by rw [V.above_add_compl p m]; exact le_inf le_rfl hd.2))
  rw [← Depth.sup_eq_add (Depth.inf_eq_zero_of_le (V.above_inf_eq_zero p m m.compl disjoint_compl_right) (le_inf hd.1 a)
    (le_inf hd.1 b) inf_le_right inf_le_right)]
  exact sup_le inf_le_left inf_le_left

theorem apart_above (p : ℕ) (m : ∀ k ∈ s, MeasurableSet (A k)) (disj : (s : Set κ).PairwiseDisjoint A) :
    Depth.Apart s fun k => V.above p (A k) :=
  ⟨fun k hk => V.above_nonneg p (m k hk), fun k hk l hl ne => V.above_inf_eq_zero p (m k hk) (m l hl) (disj hk hl ne)⟩

theorem sum_above (p : ℕ) (m : ∀ k ∈ s, MeasurableSet (A k)) (disj : (s : Set κ).PairwiseDisjoint A) :
    ∑ k ∈ s, V.above p (A k) = V.above p (⋃ k ∈ s, A k) := by
  rw [above, Finset.indicator_biUnion s A disj, (V.chart p).fun_sum fun k hk => V.integrable_indicator p (m k hk)]; rfl

theorem apart_above_fibre (p : ℕ) (r : SimpleFunc K κ) : Depth.Apart r.range fun k => V.above p (r ⁻¹' {k}) :=
  V.apart_above p (fun _ _ => r.measurableSet_fiber _) (pairwiseDisjoint_fiber _ _)

theorem sum_above_fibre (p : ℕ) (r : SimpleFunc K κ) : ∑ k ∈ r.range, V.above p (r ⁻¹' {k}) = P p := by
  rw [V.sum_above p (fun _ _ => r.measurableSet_fiber _) (pairwiseDisjoint_fiber _ _), ← V.above_univ p]
  exact congrArg _ (eq_univ_of_forall fun k => mem_biUnion (r.mem_range_self k) rfl)

def push {H : Type} [Group H] [CompactGroup H] {f : K → H} (hf : Measurable f) : Frobenius P H where
  law p := (V.law p).map f
  law_univ p := by rw [Measure.map_apply hf .univ]; exact V.law_univ p
  chart p := (V.chart p).comp ⟨hf, Measure.map_smul _ hf.aemeasurable⟩
  chart_one := V.chart_one

@[simp] theorem push_law {H : Type} [Group H] [CompactGroup H] {f : K → H} (hf : Measurable f) (p : ℕ) :
    (V.push hf).law p = (V.law p).map f := rfl

@[simp] theorem push_above {H : Type} [Group H] [CompactGroup H] {f : K → H} (hf : Measurable f) (p : ℕ) (C : Set H) :
    (V.push hf).above p C = V.above p (f ⁻¹' C) := rfl

theorem isClosed_support : IsClosed V.support :=
  isClosed_iff_nhds.2 fun _ h U hU =>
    have ⟨_, mem, supp⟩ := h _ (eventually_mem_nhds_iff.2 hU)
    supp U mem

theorem tendsto_law_of_disjoint (closed : IsClosed C) (disj : Disjoint C V.support) :
    Tendsto (fun p => (V.law p).real C) atTop (𝓝 0) := by
  refine closed.isCompact.induction_on (p := fun C => Tendsto (fun p => (V.law p).real C) atTop (𝓝 0)) (by simp)
    (fun _ _ sub h => squeeze_zero (fun _ => measureReal_nonneg) (fun _ => measureReal_mono sub) h)
    (fun _ _ h h' => squeeze_zero (fun _ => measureReal_nonneg) (fun _ => measureReal_union_le ..) (by simpa using h.add h'))
    fun g hg => ?_
  by_contra! no
  exact disj.notMem_of_mem_left hg fun U hU => no U (mem_nhdsWithin_of_mem_nhds hU)

end Frobenius

end FontaineMazurTheory.Monodromy
