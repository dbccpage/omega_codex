import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.Topology.Metrizable.Urysohn

namespace SteinbergForms.Canonical.Share
open Filter Topology MeasureTheory Set Function Metric

variable {R : Type} [TopologicalSpace R] [T2Space R] [CompactSpace R] [SecondCountableTopology R] [MeasurableSpace R] [BorelSpace R] {ν : Measure R} [IsFiniteMeasure ν]
  {δ : ℝ} (null : ∀ q, ν {q} = 0) (pos : 0 < δ)
include null pos

theorem exists_compacts : ∃ (k : ℕ) (C : Fin k → Set R), (∀ p, IsCompact (C p) ∧ ν.real (C p) < δ) ∧ Pairwise (Disjoint on C) ∧ ν.real (⋃ p, C p)ᶜ < δ := by
  choose O mem o small using fun q => exists_isOpen_lt_of_lt {q} _ ((null q).trans_lt (ENNReal.ofReal_pos.2 pos))
  obtain ⟨s, cover⟩ := isCompact_univ.elim_finite_subcover O o fun q _ => mem_iUnion_of_mem q (mem q rfl)
  obtain ⟨ε, e, tiny⟩ := exists_pos_mul_lt pos s.card
  let U (p : Fin s.card) := O (s.equivFin.symm p)
  choose C sub c big using fun p => (disjointedRec (f := U) (p := MeasurableSet) (fun _ _ h => h.diff (o _).measurableSet) (i := p)
    (o _).measurableSet).exists_isCompact_sdiff_lt (measure_ne_top ν _) (ENNReal.ofReal_pos.2 e).ne'
  refine ⟨_, C, fun p => ⟨c p, ENNReal.toReal_lt_of_lt_ofReal ((measure_mono ((sub p).trans (disjointed_subset ..))).trans_lt (small _))⟩,
    fun p q h => (disjoint_disjointed U h).mono (sub p) (sub q), lt_of_le_of_lt ?_ tiny⟩
  refine (measureReal_mono (s₂ := ⋃ p, disjointed U p \ C p) fun q h => ?_).trans ((measureReal_iUnion_fintype_le _).trans
    ((Finset.sum_le_sum fun p _ => (ENNReal.toReal_lt_of_lt_ofReal (big p)).le).trans (by simp)))
  obtain ⟨r, m, k⟩ := mem_iUnion₂.1 (cover (mem_univ q))
  obtain ⟨p, k⟩ := mem_iUnion.1 ((iUnion_disjointed (f := U)).ge (mem_iUnion_of_mem (s.equivFin ⟨r, m⟩) (by simpa [U] using k)))
  exact mem_iUnion_of_mem p ⟨k, fun k => h (mem_iUnion_of_mem p k)⟩

theorem exists_pieces (H : Type) [Monoid H] [TopologicalSpace H] [MulAction H R] [ContinuousSMul H R] : ∃ (k : ℕ) (U D B : Fin k → Set R),
    (∀ p, IsOpen (U p) ∧ IsClosed (D p) ∧ IsOpen (B p) ∧ D p ⊆ B p ∧ ν.real (D p) < δ) ∧ Pairwise (Disjoint on B) ∧ ν.real (⋃ p, U p)ᶜ < δ ∧
      ∀ᶠ h : H in 𝓝 1, ∀ p, ∀ q ∈ U p, h • q ∈ D p := by
  obtain ⟨k, C, h, d, most⟩ := exists_compacts null pos
  let _ := TopologicalSpace.metrizableSpaceMetric R
  have apart (p q) : ∀ᶠ r in 𝓝 0, p ≠ q → Disjoint (thickening (2 * r) (C p)) (thickening (2 * r) (C q)) := eventually_imp_distrib_left.2 fun ne =>
    let ⟨r, z, k⟩ := (d ne).exists_thickenings (h p).1 (h q).1.isClosed
    (eventually_le_nhds (half_pos z)).mono fun _ _ => k.mono (thickening_mono (by linarith) _) (thickening_mono (by linarith) _)
  obtain ⟨r, z, apart, small⟩ := ((eventually_all.2 fun p => eventually_all.2 (apart p)).and (eventually_all.2 fun p =>
    ((ENNReal.tendsto_toReal (measure_ne_top ν _)).comp (tendsto_measure_cthickening_of_isCompact (h p).1)).eventually_lt_const (h p).2)).exists_gt
  refine ⟨k, (thickening (r / 2) <| C ·), (cthickening r <| C ·), (thickening (2 * r) <| C ·),
    fun p => ⟨isOpen_thickening, isClosed_cthickening, isOpen_thickening, cthickening_subset_thickening' (by linarith) (by linarith) _, small p⟩, fun p q => apart p q,
    (measureReal_mono (compl_subset_compl.2 (iUnion_mono fun _ => self_subset_thickening (half_pos z) _))).trans_lt most, ?_⟩
  filter_upwards [isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : H)) (P := fun h (q : R) => dist (h • q) q < r / 2) fun q _ =>
    ((by fun_prop : Continuous fun x : H × R => dist (x.1 • x.2) x.2).tendsto' _ 0 (by simp)).eventually_lt_const (half_pos z)] with g near p q m
  exact thickening_subset_cthickening _ _ (add_halves r ▸ thickening_thickening_subset _ _ _ (mem_thickening_iff.2 ⟨q, m, near q trivial⟩))

end SteinbergForms.Canonical.Share
