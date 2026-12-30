import Gln.GaussianModel.QuaternionForms.Walls.Smooth.Measures

noncomputable section
namespace QuaternionForms.Walls
open Set Filter Topology MeasureTheory
open scoped ENNReal ContDiff

variable {X X' X'' κ : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace X''] {H H₁ : Set (X → ℝ≥0∞)} {H' : Set (X' → ℝ≥0∞)}
  {H'' : Set (X'' → ℝ≥0∞)} {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {x : X} {K U V : Set X} {f g φ ψ : X → ℝ} {u w : X → F} {h : X → ℝ≥0∞} {r : ℝ} {q : Form X} {c c' : Multiset (Form X)} {π : X' → X}

set_option linter.unusedSectionVars false
variable [MeasurableSpace X] [BorelSpace X] [T2Space X] [MeasurableSpace X'] [BorelSpace X'] [T2Space X']
variable {L L' : (X → ℝ) → F}

namespace Elem
variable {μ : Measure X} {p : X → F}

theorem ae_eq_zero [CompleteSpace F] [LocallyCompactSpace X] [IsFiniteMeasure μ] [μ.Regular] (i : Integrable p μ) (o : IsOpen U)
    (e : ∀ ψ : X → ℝ, Continuous ψ → HasCompactSupport ψ → 0 ≤ ψ → tsupport ψ ⊆ U → ∫ x, ψ x • p x ∂μ = 0) : ∀ᵐ x ∂μ, x ∈ U → p x = 0 := by
  refine ae_imp_of_ae_restrict (i.restrict.ae_eq_zero_of_forall_setIntegral_eq_zero fun A m _ => ?_)
  rw [Measure.restrict_restrict m, ← enorm_eq_zero]
  replace m := m.inter o.measurableSet
  by_contra n
  obtain ⟨δ, q, b⟩ := exists_pos_setLIntegral_lt_of_measure_lt i.2.ne n
  have q := (ENNReal.half_pos q.ne').ne'
  obtain ⟨C, s, k, l⟩ := m.exists_isCompact_sdiff_lt (measure_ne_top μ _) q
  obtain ⟨O, s', o', -, l'⟩ := m.exists_isOpen_sdiff_lt (measure_ne_top μ _) q
  obtain ⟨ψ, a, k, t, r⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen k (o.inter o') fun x i => ⟨(s i).2, s' (s i)⟩
  refine (b _ ((measure_union_le ..).trans_lt ((ENNReal.add_lt_add l l').trans_eq δ.add_halves))).not_ge ?_
  rw [← sub_zero (integral ..), ← e ψ ψ.2 k (fun x => (r x).1) (t.trans inter_subset_left), ← integral_indicator m,
    ← integral_sub (i.indicator m) (integrable_smul (.of_continuous ψ.continuous k) i)]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (A ∩ U) \ C ∪ O \ (A ∩ U))]
  · refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun x => enorm_le_iff_norm_le.2 ?_)
    have b {r : ℝ} (m : r ∈ Icc 0 1) : ‖r • p x‖ ≤ ‖p x‖ := by grw [norm_smul_of_nonneg m.1, m.2, one_mul]
    by_cases j : x ∈ A ∩ U
    · simpa only [indicator_of_mem j, sub_smul, one_smul] using b (Icc.one_sub_mem (r x))
    · simpa only [indicator_of_notMem j, zero_sub, norm_neg] using b (r x)
  intro x n
  by_cases j : x ∈ A ∩ U
  · simp [indicator_of_mem j, @a x (by grind)]
  · simp [indicator_of_notMem j, image_eq_zero_of_notMem_tsupport (mt (@t x) (by grind))]

theorem exists_exhaustion [LocallyCompactSpace X] (o : IsOpen U ∧ IsSigmaCompact U ∨ IsCompact U) : ∃ (K : ℕ → Set X) (ι : X → ℕ),
    (∀ n, IsCompact (K n)) ∧ (∀ n, K n ⊆ U) ∧ Measurable ι ∧ (∀ x ∈ U, x ∈ K (ι x)) ∧ ∀ C ⊆ U, IsCompact C → ∃ N, ∀ x ∈ C, ι x ≤ N := by
  obtain ⟨m, K, k, s, b⟩ : MeasurableSet U ∧ ∃ K : ℕ → Set X, (∀ n, IsCompact (K n)) ∧ (∀ n, K n ⊆ U) ∧
      ∀ C ⊆ U, IsCompact C → ∃ N, ∀ x ∈ C, ∃ n ≤ N, x ∈ K n := by
    obtain ⟨o, C, k, rfl⟩ | k := o
    · choose K k i s using fun n => exists_compact_between (k n) o (subset_iUnion C n)
      refine ⟨o.measurableSet, K, k, s, fun C s k => ?_⟩
      obtain ⟨t, s⟩ := k.elim_finite_subcover _ (fun _ => isOpen_interior) (s.trans (iUnion_mono i))
      exact ⟨t.sup id, fun x m => (mem_iUnion₂.1 (s m)).imp fun n ⟨i, m⟩ => ⟨t.le_sup (f := id) i, interior_subset m⟩⟩
    · exact ⟨k.measurableSet, _, fun _ => k, fun _ => le_rfl, fun C s _ => ⟨0, fun x m => ⟨0, le_rfl, s m⟩⟩⟩
  classical
  have e (x : X) : ∃ n, x ∈ Uᶜ ∪ K n := by
    by_cases i : x ∈ U
    · obtain ⟨N, b⟩ := b {x} (by simpa) isCompact_singleton
      exact (b x rfl).imp fun n m => .inr m.2
    · exact ⟨0, .inl i⟩
  exact ⟨K, fun x => Nat.find (e x), k, s, measurable_find e fun n => m.compl.union (k n).measurableSet,
    fun x i => (Nat.find_spec (e x)).resolve_left (· i),
    fun C s k => (b C s k).imp fun N b x i => (b x i).elim fun n m => (Nat.find_le (.inr m.2)).trans m.1⟩

theorem innerRegular_withDensity [IsFiniteMeasure μ] [μ.InnerRegular] (i : ∫⁻ x, h x ∂μ ≠ ⊤) : (μ.withDensity h).InnerRegular := by
  refine ⟨fun A m r l => ?_⟩
  obtain ⟨δ, q, b⟩ := exists_pos_setLIntegral_lt_of_measure_lt i (tsub_pos_of_lt l).ne'
  obtain ⟨C, s, k, d⟩ := m.exists_isCompact_sdiff_lt (measure_ne_top μ _) q.ne'
  exact ⟨C, s, k, lt_of_tsub_lt_tsub_left (le_measure_sdiff.trans_lt ((withDensity_apply' ..).trans_lt (b _ d)))⟩

theorem exists_measure_compact {L : (X → ℝ) → ℝ} (m : IsMeasureOn L K) (k : IsCompact K) (p : ∀ φ, IsTest φ → 0 ≤ φ → tsupport φ ⊆ K → 0 ≤ L φ) :
    ∃ ν : Measure X, IsFiniteMeasure ν ∧ ν.InnerRegular ∧ ∀ φ, IsTest φ → tsupport φ ⊆ K → L φ = ∫ x, φ x ∂ν := by
  obtain ⟨μ, q, _, _, i, e⟩ := m K le_rfl k
  have b : ∀ᵐ x ∂μ, x ∈ K → 0 ≤ q x := ae_imp_of_ae_restrict <| ae_nonneg_of_forall_setIntegral_nonneg i.restrict fun A m _ => by
    have t := isTest_indicator (m.inter k.measurableSet) inter_subset_right k
    have s := tsupport_indicator_subset_of (φ := 1) (inter_subset_right (s := A)) k
    rw [Measure.restrict_restrict m, ← integral_indicator_smul (m.inter k.measurableSet), ← e _ t s]
    exact p _ t (indicator_nonneg (by simp)) s
  refine ⟨_, isFiniteMeasure_withDensity_ofReal i.2, innerRegular_withDensity i.lintegral_lt_top.ne, fun φ t s => ?_⟩
  rw [e φ t s, integral_withDensity_eq_integral_toReal_smul₀ i.aemeasurable.ennreal_ofReal (by simp)]
  refine integral_congr_ae (b.mono fun x b => ?_)
  by_cases i : x ∈ K
  · simp [b i, mul_comm]
  · simp [image_eq_zero_of_notMem_tsupport (mt (@s x) i)]

theorem exists_measure_iSup {ν : κ → Measure X} (d : Directed (· ≤ ·) ν) : ∃ μ : Measure X, ∀ A, MeasurableSet A → μ A = ⨆ i, ν i A := by
  refine ⟨.ofMeasurable (fun A _ => ⨆ i, ν i A) (by simp) fun A m j => ?_, Measure.ofMeasurable_apply⟩
  simp only [measure_iUnion j m, ENNReal.tsum_eq_iSup_sum]
  exact iSup_comm.trans (iSup_congr fun s => (ENNReal.finsetSum_iSup fun i j => (d i j).imp fun k l n => ⟨l.1 _, l.2 _⟩).symm)

end Elem
open Elem

namespace IsMeasureOn

theorem ext [CompleteSpace F] [LocallyCompactSpace X] (m : IsMeasureOn L U) (n : IsMeasureOn L' U) (o : IsOpen U) (a : IsTest φ) (s : tsupport φ ⊆ U)
    (e : ∀ x ∈ tsupport φ, ∃ V ∈ 𝓝 x, ∀ ψ, Continuous ψ → HasCompactSupport ψ → 0 ≤ ψ → tsupport ψ ⊆ V → L ψ = L' ψ) : L φ = L' φ := by
  obtain ⟨K, k, t, s⟩ := exists_compact_between a.compact o s
  obtain ⟨μ, p, _, _, i, d⟩ := m.add (n.clm (-.id ℝ F)) K s k
  replace d (ψ) (a : IsTest ψ) (s : tsupport ψ ⊆ K) : L ψ = L' ψ ↔ ∫ x, ψ x • p x ∂μ = 0 := by simp [← d ψ a s, add_neg_eq_zero]
  have z : ∀ᵐ x ∂μ, x ∈ tsupport φ → p x = 0 := by
    refine a.compact.induction_on (p := fun S => ∀ᵐ x ∂μ, x ∈ S → p x = 0) (by simp) (fun _ _ s z => z.mono fun _ z i => z (s i))
      (fun _ _ a b => (a.and b).mono fun _ => or_imp.2) fun x j => ?_
    obtain ⟨V, m, e⟩ := e x j
    refine ⟨_, nhdsWithin_le_nhds (interior_mem_nhds.2 (inter_mem m (mem_interior_iff_mem_nhds.1 (t j)))), ae_eq_zero i isOpen_interior fun ψ c k p s => ?_⟩
    have s := subset_inter_iff.1 (s.trans interior_subset)
    exact (d ψ (.of_continuous c k) s.2).1 (e ψ c k p s.1)
  exact (d φ a (t.trans interior_subset)).2
    (integral_eq_zero_of_ae (z.mono fun x z => smul_eq_zero.2 (or_iff_not_imp_left.2 fun n => z (subset_tsupport _ n))))

theorem exists_common [Countable κ] {L : κ → (X → ℝ) → F} {U : κ → Set X} [LocallyCompactSpace X] [CompleteSpace F] (m : ∀ i, IsMeasureOn (L i) (U i))
    (o : ∀ i, IsOpen (U i) ∧ IsSigmaCompact (U i) ∨ IsCompact (U i)) : ∃ (μ : Measure X) (p : κ → X → F), IsFiniteMeasure μ ∧ μ.Regular ∧ ∀ i,
      StronglyMeasurable (p i) ∧ (∀ K ⊆ U i, IsCompact K → IntegrableOn (p i) K μ) ∧
        ∀ φ, IsTest φ → tsupport φ ⊆ U i → L i φ = ∫ x, φ x • p i x ∂μ := by
  choose K ι k s j l b using fun i => exists_exhaustion (o i)
  obtain ⟨μ, a, r, e⟩ := exists_densities (fun i : κ × ℕ => (m i.1).mono (s i.1 i.2)) fun _ => k ..
  choose p d n e using e
  have j (i : κ) (n : ℕ) : MeasurableSet {x | ι i x = n} := j i (.singleton n)
  let P (i : κ) (N : ℕ) (x : X) := ∑ n ∈ Finset.Iic N, {x | ι i x = n}.indicator (p (i, n)) x
  have v {i N x} (b : ι i x ≤ N) : P i N x = p (i, ι i x) x := by simp [P, indicator_apply, b]
  refine ⟨μ, fun i x => p (i, ι i x) x, a, r, fun i => ⟨?_, fun C s k => ?_, fun φ t s => ?_⟩⟩
  · exact stronglyMeasurable_of_tendsto (f := P i) atTop (fun N => Finset.stronglyMeasurable_fun_sum _ fun n _ => (d _).indicator (j i n))
      (tendsto_pi_nhds.2 fun x => tendsto_atTop_of_eventually_const fun _ => v)
  · obtain ⟨N, b⟩ := b i C s k
    exact .congr_fun (f := P i N) (integrable_finsetSum _ fun _ _ => (n _).indicator (j ..)).integrableOn (fun x m => v (b x m)) k.measurableSet
  obtain ⟨N, b⟩ := b i _ s t.compact
  have z (x : X) : ι i x ≤ N ∨ φ x = 0 := or_iff_not_imp_right.2 fun n => b x (subset_tsupport _ n)
  have t (n : ℕ) := isTest_restrict t (j i n)
  have e (n : ℕ) := e (i, n) _ (t n) (closure_minimal (by
    rw [support_indicator]
    rintro x ⟨rfl, m⟩
    exact l i x (s (subset_tsupport _ m))) (k i n).isClosed)
  trans L i (∑ n ∈ Finset.Iic N, {x | ι i x = n}.indicator φ)
  · congr with x
    obtain z | z := z x <;> simp [indicator_apply, z]
  rw [(m i).apply_sum fun n _ => ⟨t n, tsupport_indicator_subset.trans s⟩, Finset.sum_congr rfl fun n _ => e n,
    ← integral_finsetSum _ fun _ _ => integrable_smul (t _) (n _)]
  congr with x
  obtain z | z := z x <;> simp [indicator_apply, z]

theorem exists_measure [LocallyCompactSpace X] {L : (X → ℝ) → ℝ} (m : IsMeasureOn L U) (o : IsOpen U)
    (p : ∀ φ, IsTest φ → 0 ≤ φ → tsupport φ ⊆ U → 0 ≤ L φ) : ∃ μ : Measure X, μ.InnerRegular ∧ μ Uᶜ = 0 ∧ (∀ K ⊆ U, IsCompact K → μ K < ⊤) ∧
      ∀ φ, IsTest φ → tsupport φ ⊆ U → L φ = ∫ x, φ x ∂μ := by
  let ι := {K // K ⊆ U ∧ IsCompact K}
  choose ν _ _ e using fun K : ι => exists_measure_compact (m.mono K.2.1) K.2.2 fun φ a b s => p φ a b (s.trans K.2.1)
  have k (K : ι) := K.2.2.measurableSet
  have v (K C : ι) {A} (m : MeasurableSet A) (s : A ⊆ K.1) (t : A ⊆ C.1) : ν K A = ν C A := by
    have e (K : ι) (s : A ⊆ K.1) := (e K _ (isTest_indicator m s K.2.2) (tsupport_indicator_subset_of s K.2.2)).trans (integral_indicator_one m)
    exact (measureReal_eq_measureReal_iff).1 ((e K s).symm.trans (e C t))
  have l (K C : ι) {A} (m : MeasurableSet A) (s : A ∩ K.1 ⊆ C.1) : (ν K).restrict K.1 A ≤ (ν C).restrict C.1 A := by
    rw [Measure.restrict_apply m, Measure.restrict_apply m, v K C (m.inter (k K)) inter_subset_right s]
    exact measure_mono (subset_inter inter_subset_left s)
  obtain ⟨μ, d⟩ := exists_measure_iSup (ν := fun K => (ν K).restrict K.1) fun K C => ⟨⟨_, union_subset K.2.1 C.2.1, K.2.2.union C.2.2⟩,
    Measure.le_iff.2 fun _ m => l _ _ m fun _ i => .inl i.2, Measure.le_iff.2 fun _ m => l _ _ m fun _ i => .inr i.2⟩
  have r (K : ι) {A} (m : MeasurableSet A) (s : A ⊆ K.1) : μ A = ν K A := by
    rw [d A m, ← (ν K).restrict_eq_self s]
    exact le_antisymm (iSup_le fun C => l C K m (inter_subset_left.trans s)) (le_iSup_of_le K le_rfl)
  refine ⟨μ, ⟨fun A m t b => ?_⟩, ?_, fun K s c => (r ⟨K, s, c⟩ c.measurableSet le_rfl).trans_lt (measure_lt_top ..), fun φ t s => ?_⟩
  · simp only [d A m, lt_iSup_iff, Measure.restrict_apply m] at b
    obtain ⟨K, b⟩ := b
    obtain ⟨C, s, c, b⟩ := (m.inter (k K)).exists_lt_isCompact b
    exact ⟨C, s.trans inter_subset_left, c, by rwa [r K c.measurableSet (s.trans inter_subset_right)]⟩
  · rw [d _ o.measurableSet.compl, ENNReal.iSup_eq_zero]
    exact fun K => by rw [Measure.restrict_apply' (k K), (disjoint_compl_left_iff_subset.2 K.2.1).inter_eq, measure_empty]
  let K : ι := ⟨_, s, t.compact⟩
  have z (μ : Measure X) := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := μ) fun _ => image_eq_zero_of_notMem_tsupport (f := φ)
  rw [e K φ t le_rfl, ← z μ, ← z (ν K), (Measure.restrict_congr_meas (k K)).2 fun A s m => r K m s]

end IsMeasureOn

end QuaternionForms.Walls
