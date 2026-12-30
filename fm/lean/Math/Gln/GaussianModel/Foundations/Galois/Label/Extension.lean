import Gln.GaussianModel.Foundations.Galois.Label.Basic

noncomputable section
namespace GaussianFoundations.Galois
open Lin.Sub MeasureTheory Filter Topology Set
open scoped symmDiff
variable {L : Lin} [Ranked L] [Complete L] {T : Type*} [m : MeasurableSpace T] {𝒜 : Set (Set T)}

theorem Label.exists_of_algebra (μ : Measure T) [IsProbabilityMeasure μ] (a : IsSetAlgebra 𝒜) (gen : m = .generateFrom 𝒜) (e : Set T → L.Sub Unit)
    (union : ∀ V ∈ 𝒜, ∀ W ∈ 𝒜, e (V ∪ W) = e V ⊔ e W) (r : ∀ V ∈ 𝒜, rk (e V) = μ.real V) : ∃ u : Label L T, u.law = μ ∧ ∀ V ∈ 𝒜, u V = e V := by
  have D := Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite μ a gen
  have d {V W} (v : V ∈ 𝒜) (w : W ∈ 𝒜) : dist (e V) (e W) = μ.real (V ∆ W) := by
    have x {V W} (v : V ∈ 𝒜) (w : W ∈ 𝒜) : exc (e V) (e W) = μ.real (V \ W) := by
      rw [exc, ← union V v W w, r _ (a.union_mem v w), r W w, ← measureReal_sdiff subset_union_right (D.measurable W w), union_sdiff_right]
    rw [dist_eq_excess_add_excess, x v w, x w v, measureReal_symmDiff_eq (D.measurable V v) (D.measurable W w)]
  have tri (A B C : Set T) : μ.real (A ∆ C) ≤ μ.real (A ∆ B) + μ.real (B ∆ C) := measureReal_symmDiff_le C
  have seq {V} (h : MeasurableSet V) : ∃ W : ℕ → 𝒜, Tendsto (fun n => μ.real (V ∆ W n)) atTop (𝓝 0) := by
    choose W w l using fun n : ℕ => D.approx V h (by simp) (1 / (n + 1)) (by positivity)
    exact ⟨fun n => ⟨W n, w n⟩, squeeze_zero (by simp) (fun n => (ENNReal.toReal_lt_of_lt_ofReal (l n)).le) tendsto_one_div_add_atTop_nhds_zero_nat⟩
  have ex V : ∃ X : L.Sub Unit, (¬MeasurableSet V → X = ⊥) ∧ (MeasurableSet V → ∀ W : 𝒜, dist X (e W) = μ.real (V ∆ W)) := by
    by_cases h : MeasurableSet V; swap; · simp [h]
    obtain ⟨W, l⟩ := seq h
    refine (exists_dist_eq (fun W : 𝒜 => e W) (fun W => μ.real (V ∆ W)) W l fun C => ?_).imp fun _ k => ⟨(absurd h ·), fun _ => k⟩
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (by simp) (fun n => ?_) l)
    rw [d (W n).2 C.2, Real.dist_eq, abs_le]
    have := tri (W n) V C; rw [symmDiff_comm _ V] at this
    constructor <;> linarith [tri V (W n) C]
  choose f junk k using ex
  have lim {V} (h : MeasurableSet V) {W : ℕ → 𝒜} (l : Tendsto (fun n => μ.real (V ∆ W n)) atTop (𝓝 0)) : Tendsto (fun n => e (W n)) atTop (𝓝 (f V)) :=
    tendsto_iff_dist_tendsto_zero.2 (l.congr fun n => by rw [dist_comm, k V h])
  refine ⟨⟨f, μ, ‹_›, fun h h' => ?_, fun h => ?_, junk _⟩, rfl, fun V v => by simpa using k V (D.measurable V v) ⟨V, v⟩⟩
  · obtain ⟨W, l⟩ := seq h; obtain ⟨W', l'⟩ := seq h'
    refine tendsto_nhds_unique (lim (h.union h') (W := fun n => ⟨_, a.union_mem (W n).2 (W' n).2⟩) ?_)
      (((lim h l).sup_nhds (lim h' l')).congr fun n => (union _ (W n).2 _ (W' n).2).symm)
    exact squeeze_zero (by simp) (fun n => (measureReal_mono union_symmDiff_union_subset).trans (measureReal_union_le ..)) (by simpa using l.add l')
  · simpa [show e ∅ = ⊥ by simpa using r ∅ a.empty_mem, Set.symmDiff_def] using k _ h ⟨∅, a.empty_mem⟩

variable [TopologicalSpace T]

theorem Label.exists_of_compact [CompactSpace T] (a : IsSetAlgebra 𝒜) (gen : m = .generateFrom 𝒜) (e : Set T → L.Sub Unit)
    (union : ∀ V ∈ 𝒜, ∀ W ∈ 𝒜, e (V ∪ W) = e V ⊔ e W) (inter : ∀ V ∈ 𝒜, ∀ W ∈ 𝒜, e (V ∩ W) = e V ⊓ e W) (bot : e ∅ = ⊥) (top : e univ = ⊤)
    (reg : ∀ V ∈ 𝒜, ∀ ε > 0, ∃ C ∈ 𝒜, IsClosed C ∧ C ⊆ V ∧ exc (e V) (e C) ≤ ε) : ∃ u : Label L T, ∀ V ∈ 𝒜, u V = e V := by
  let c : AddContent ENNReal 𝒜 := a.isSetRing.addContent_of_union (fun V => .ofReal (rk (e V))) (by simp [bot]) fun v w d => by
    rw [← ENNReal.ofReal_add (by simp) (by simp), ← rk_sup_add_inf, ← inter _ v _ w]; simp [d.inter_eq, bot, union _ v _ w]
  have z ⦃V : ℕ → Set T⦄ (v : ∀ n, V n ∈ 𝒜) (anti : Antitone V) (em : ⋂ n, V n = ∅) : Tendsto (fun n => c (V n)) atTop (𝓝 0) := by
    suffices Tendsto (fun n => rk (e (V n))) atTop (𝓝 0) by simpa using! ENNReal.tendsto_ofReal this
    refine tendsto_order.2 ⟨fun _ h => .of_forall fun _ => h.trans_le (by simp), fun ε p => ?_⟩
    choose C mem cl sub le using fun n => reg _ (v n) (ε / 2 / 2 ^ n) (by positivity)
    obtain ⟨s, h⟩ := isCompact_univ.elim_finite_subfamily_closed C cl (by simpa using subset_eq_empty (iInter_mono sub) em)
    filter_upwards [(eventually_all_finset s).2 fun i _ => eventually_ge_atTop i] with n l
    have (t : Finset ℕ) : e (⋂ i ∈ t, C i) = t.inf fun i => e (C i) := by
      induction t using Finset.induction with
      | empty => simpa
      | insert i t _ q => rw [Finset.set_biInter_insert, inter _ (mem i) _ (a.biInter_mem t fun i _ => mem i), q, Finset.inf_insert]
    obtain ⟨N, hN⟩ := s.exists_nat_subset_range
    calc _ ≤ exc (s.inf fun i => e (V i)) (s.inf fun i => e (C i)) := by
          rw [← this, show ⋂ i ∈ s, C i = ∅ by simpa using h, bot, excess_bot₂]
          exact rk_mono (Finset.le_inf fun i h => by rw [← inf_eq_left, ← inter _ (v n) _ (v i), inter_eq_left.2 (anti (l i h))])
      _ ≤ ∑ i ∈ s, ε / 2 / 2 ^ i := (exc_finsetInf_le_sum₂ ..).trans (Finset.sum_le_sum fun i _ => le i)
      _ < ∑ i ∈ insert N s, ε / 2 / 2 ^ i := by rw [Finset.sum_insert fun h => by simpa using hN h]; exact lt_add_of_pos_left _ (by positivity)
      _ ≤ ε := sum_le_hasSum _ (fun _ _ => by positivity) (hasSum_geometric_two' ε)
  have σ := isSigmaSubadditive_of_addContent_iUnion_eq_tsum a.isSetRing
    (addContent_iUnion_eq_sum_of_tendsto_zero a.isSetRing c (fun _ _ => ENNReal.ofReal_ne_top) z)
  let μ := c.measure a.isSetRing.isSetSemiring gen.le σ
  have q {V} (v : V ∈ 𝒜) : μ V = .ofReal (rk (e V)) := c.measure_eq _ gen σ v
  have : IsProbabilityMeasure μ := ⟨by simp [q a.univ_mem, top]⟩
  exact (exists_of_algebra μ a gen e union fun V v => by simp [Measure.real, q v]).imp fun _ h => h.2

def Label.cells (μ : Measure T) : Set (Set T) := {V | MeasurableSet V ∧ μ (frontier V) = 0}

theorem Label.isSetAlgebra_cells (μ : Measure T) : IsSetAlgebra (cells μ) where
  empty_mem := by simp [cells]
  compl_mem := by simp [cells]
  union_mem V W v w := ⟨v.1.union w.1, measure_mono_null ((frontier_union_subset V W).trans (by grind)) (measure_union_null v.2 w.2)⟩

theorem Label.generate_cells [TopologicalSpace.PseudoMetrizableSpace T] [BorelSpace T] (μ : Measure T) [SFinite μ] : m = .generateFrom (cells μ) := by
  let _ := TopologicalSpace.pseudoMetrizableSpacePseudoMetric T
  refine le_antisymm ((BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed).trans_le (MeasurableSpace.generateFrom_le fun F c => ?_))
    (MeasurableSpace.generateFrom_le fun _ h => h.1)
  choose r p z using fun n : ℕ => exists_null_frontier_thickening μ F (Nat.one_div_pos_of_nat (n := n))
  rw [← IsClosed.closure_eq c, Metric.closure_eq_iInter_thickening' F (range r) (range_subset_iff.2 fun n => (p n).1)
    fun ε h => let ⟨n, l⟩ := exists_nat_one_div_lt h; ⟨r n, ⟨n, rfl⟩, (p n).1, ((p n).2.trans l).le⟩, biInter_range]
  exact .iInter fun n => .basic _ ⟨Metric.isOpen_thickening.measurableSet, z n⟩

end GaussianFoundations.Galois
