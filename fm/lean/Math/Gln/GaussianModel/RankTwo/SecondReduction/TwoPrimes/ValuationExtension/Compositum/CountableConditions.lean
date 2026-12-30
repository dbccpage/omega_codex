import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.MeanOverPlaces

namespace RankTwoForms.PlaceLaw
open GaussianFoundations GaussianFoundations.Places GaussianFoundations.Motives Filter Topology MeasureTheory Set TopologicalSpace
open Maass.Reduction.ValuationRanks.Valuations (ord)

variable {L : Lin} [World L] [Sheaves L] [Places L] {V : L.Div} {m : Measure L.Place} (h : PlaceLaw V m) {J P : Type*}
include h

theorem exists_countable_union {U : J → Set L.Place} (o : ∀ i, IsOpen (U i)) : ∃ D : Set J, D.Countable ∧ ∀ᵐ v ∂m, ∀ i, v ∈ U i → ∃ k ∈ D, v ∈ U k := by
  have := h.isProbability
  obtain ⟨_, l, c, a⟩ := Measure.exists_ae_subset_biUnion_countable m (forall_mem_range.2 fun i => (o i).measurableSet)
  obtain ⟨D, rfl, inj⟩ := exists_image_eq_injOn_of_subset_range l
  refine ⟨D, countable_of_injective_of_countable_image inj c, h.ae_iff.2 ?_⟩
  obtain ⟨g, cont, e⟩ := Orders.exists_continuous (measurable_one.indicator (isOpen_biUnion fun i (_ : i ∈ D) => o i).measurableSet)
  have pos : IsOpen {v | 0 < ord V v} := by simp only [Maass.Reduction.ValuationRanks.Valuations.ord, ENNReal.toReal_pos_iff]; exact isOpen_Ioo.preimage (continuous_ordAt V)
  have one (i) : EqOn g 1 (U i ∩ {v | 0 < ord V v}) := by
    refine volume.eqOn_open_of_ae_eq ((ae_restrict_iff' ((o i).inter pos).measurableSet).2 ?_) ((o i).inter pos) cont.continuousOn continuousOn_const
    filter_upwards [e, h.ae_iff.1 (a _ ⟨i, rfl⟩)] with v e a u
    rw [← e, indicator_of_mem (sUnion_image .. ▸ a u.2 u.1)]
  filter_upwards [e] with v e p i u
  simpa using (indicator_eq_one_iff_mem _).1 (e.trans (one i ⟨u, p⟩))

theorem exists_countable_closed [TopologicalSpace P] [SecondCountableTopology P] {C : J → Set (L.Place × P)} (c : ∀ i, IsClosed (C i)) :
    ∃ D : Set J, D.Countable ∧ ∀ᵐ v ∂m, ∀ y, (∀ i ∈ D, (v, y) ∈ C i) → ∀ i, (v, y) ∈ C i := by
  choose D d a using fun b : countableBasis P => h.exists_countable_union fun i => isOpen_interior (s := {v | ∀ y ∈ b.1, (v, y) ∉ C i})
  refine ⟨_, countable_iUnion d, (ae_all_iff.2 a).mono fun v a y all i => by_contra fun n => ?_⟩
  obtain ⟨⟨U, b⟩, ⟨u, basic, mem⟩, l⟩ := ((𝓝 v).basis_sets.prod_nhds (isBasis_countableBasis P).nhds_hasBasis).mem_iff.1 ((c i).compl_mem_nhds n)
  obtain ⟨k, d, n⟩ := a ⟨b, basic⟩ i (mem_interior_iff_mem_nhds.2 (mem_of_superset u fun _ u _ b => l ⟨u, b⟩))
  exact interior_subset n y mem (all k (mem_iUnion_of_mem _ d))

end RankTwoForms.PlaceLaw
