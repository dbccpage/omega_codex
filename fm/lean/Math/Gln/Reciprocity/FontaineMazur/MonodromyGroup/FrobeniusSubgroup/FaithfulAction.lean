import Gln.Reciprocity.FontaineMazur.MonodromyGroup.FrobeniusSubgroup.Boxes

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

variable {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} {ι X K : Type} {F : Filter ι} [MeasurableSpace X] {𝔪 : Measure X}
  [IsProbabilityMeasure 𝔪]

namespace Block

theorem tendsto_curry_uniformly {f : ℕ → ι × ℝ → ℝ} {a : ℕ → ℝ} {b : ℝ} (h : ∀ n, Tendsto (f n) (F ×ˢ ⊤) (𝓝 (a n)))
    (lim : Tendsto a atTop (𝓝 b)) : Tendsto (fun i : (ℕ × ι) × ℝ => f i.1.1 (i.1.2, i.2)) (atTop.curry F ×ˢ ⊤) (𝓝 b) :=
  tendsto_nhds.2 fun _ isOpen mem => eventually_uniformly.2 <| eventually_curry_iff.2 <|
    (lim.eventually_mem (isOpen.mem_nhds mem)).mono fun n hn => eventually_uniformly.1 ((h n).eventually_mem (isOpen.mem_nhds hn))

theorem asympGrading_of_relVal {Z : ι → Set X → G.Sub}
    (one : ∀ ⦃Ω⦄, MeasurableSet Ω → Tendsto (fun i => val (Z i Ω)) F (𝓝 (𝔪.real Ω)))
    (two : ∀ ⦃Ω Ω'⦄, MeasurableSet Ω → MeasurableSet Ω' → Tendsto (fun i => relVal (Z i Ω) (Z i Ω')) F (𝓝 (𝔪.real (Ω \ Ω')))) :
    AsympGrading F 𝔪 Z := by
  refine ⟨one, fun Ω Ω' m m' => ?_⟩
  have le {A} (mA : MeasurableSet A) (sub : Ω ∩ Ω' ⊆ A) : AsympLE F (Z · (Ω ∩ Ω')) (Z · A) := by
    simpa only [AsympLE, diff_eq_empty.2 sub, measureReal_empty] using two (m.inter m') mA
  refine ((le m inter_subset_left).le_inf (le m' inter_subset_right)).asympEq (one (m.inter m')) ?_
  rw [eq_sub_of_add_eq (measureReal_inter_add_diff (μ := 𝔪) (s := Ω) m')]
  simpa only [relVal, sub_sub_cancel] using (one m).sub (two m m')

variable (𝔪) in
theorem real_diff_le (A B A' B' : Set X) :
    𝔪.real (A \ B) ≤ 𝔪.real (A' \ B') + (𝔪.real (symmDiff A A') + 𝔪.real (symmDiff B B')) := by
  grw [← measureReal_union_le, ← measureReal_union_le]
  exact measureReal_mono fun x h => by simp only [mem_union, mem_symmDiff, mem_diff] at h ⊢; tauto

theorem tendsto_real_diff {A B : ι → Set X} {A' B' : Set X} (hA : Tendsto (fun i => 𝔪.real (symmDiff (A i) A')) F (𝓝 0))
    (hB : Tendsto (fun i => 𝔪.real (symmDiff (B i) B')) F (𝓝 0)) :
    Tendsto (fun i => 𝔪.real (A i \ B i)) F (𝓝 (𝔪.real (A' \ B'))) := by
  refine tendsto_iff_dist_tendsto_zero.2 (tendsto_zero_of_le_add hA hB (fun _ => dist_nonneg) fun i => ?_)
  have := real_diff_le 𝔪 A' B' (A i) (B i)
  rw [symmDiff_comm A', symmDiff_comm B'] at this
  exact abs_le.2 ⟨by linarith, by linarith [real_diff_le 𝔪 (A i) (B i) A' B']⟩

end Block

variable [MetricSpace X] [BorelSpace X] [CompactSpace X] [𝔪.IsOpenPosMeasure] [Group K] [CompactGroup K] [MulAction K X]
  [ContinuousSMul K X] [FaithfulSMul K X] {V : Frobenius P K} {𝓜 : Filter (Set X → ℝ → G.Sub)}

open Block in
theorem Frobenius.Moves.exists_on_group (moves : V.Moves atTop 𝓜) (moving : IsMoving P 𝓜 𝔪)
    (keeps : ∀ g : K, MeasurePreserving (g • ·) 𝔪 𝔪) :
    ∃ 𝓚 : Filter (Set K → ℝ → G.Sub), IsMoving P 𝓚 volume ∧ V.Moves atTop 𝓚 := by
  obtain ⟨φ, hφ, equivariant⟩ := exists_measurePreserving_equivariant keeps
  have (Ω : Set K) (m : MeasurableSet Ω) := exists_tendsto_region 𝔪 (hφ.1 m)
  choose! t lim using this
  have := moving.neBot
  have : ((atTop : Filter ℕ).curry 𝓜).NeBot :=
    ⟨fun h => (eventually_curry_iff.1 (eventually_false_iff_eq_bot.2 h)).exists.choose_spec.exists.choose_spec⟩
  refine ⟨(atTop.curry 𝓜).map fun i Ω => mark i.2 (t Ω i.1), .of_indexed (fun Ω _ => ?_)
    (asympGrading_of_relVal (fun Ω m => ?_) fun Ω Ω' m m' => ?_), fun C Ω Ω' hC hΩ hΩ' maps ε pos => ?_⟩
  · exact fine_bot_iff.2 fun ε pos => eventually_curry_iff.2 (.of_forall fun n => (fine_mark moving (t Ω n)).tame pos)
  · refine tendsto_curry_uniformly (fun n => tendsto_val_mark moving tendsto_fst Prod.snd (t Ω n)) ?_
    simpa only [diff_empty, hφ.measureReal_preimage m.nullMeasurableSet] using
      tendsto_real_diff (B := fun _ => ∅) (B' := ∅) (lim Ω m) (by simp)
  · refine tendsto_curry_uniformly (fun n => tendsto_relVal_mark moving tendsto_fst Prod.snd (t Ω n) (t Ω' n)) ?_
    rw [← hφ.measureReal_preimage (m.diff m').nullMeasurableSet]
    exact tendsto_real_diff (lim Ω m) (lim Ω' m')
  rw [eventually_map, eventually_curry_iff]
  have third : 0 < ε / 3 := by positivity
  filter_upwards [(lim Ω hΩ.measurableSet).eventually_le_const third, (lim Ω' hΩ'.measurableSet).eventually_le_const third] with n a b
  have small (g) (hg : g ∈ C) : (sequenceLaw 𝔪).real (region (t Ω n) \ (g • ·) ⁻¹' region (t Ω' n)) ≤ 0 + (ε / 3 + ε / 3) := by
    refine (real_diff_le _ _ _ (φ ⁻¹' Ω) ((g • ·) ⁻¹' (φ ⁻¹' Ω'))).trans (add_le_add (le_of_eq ?_) (add_le_add a ?_))
    · rw [measureReal_eq_zero_iff, measure_eq_zero_iff_ae_notMem]
      exact (equivariant g).mono fun w eq h => h.2 (show φ (g • w) ∈ Ω' from eq ▸ maps g hg _ h.1)
    · rwa [← preimage_symmDiff, (measurePreserving_sequenceLaw (keeps g)).measureReal_preimage
        ((isOpen_region _).measurableSet.symmDiff (hφ.1 hΩ'.measurableSet)).nullMeasurableSet]
  exact (Frobenius.lengthMod_le_of_modLE (c := ε) hC (by linarith) (by linarith) fun g hg =>
    (modLE_mark moving moves g (t Ω n) (t Ω' n)).mono (small g hg)).mono fun _ h => (eventually_mem_nhdsWithin.and h).exists

end FontaineMazurTheory.Monodromy
