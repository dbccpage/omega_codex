import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.HalfTwist.Defs

set_option autoImplicit false

namespace AbelianMotives.ClassicalResults₂.HalfTwist₂
open Filter Topology

theorem stGeneral : StGeneral := by
  intro n B ι _ f hB hc hne hf
  by_contra h
  push Not at h
  have : LocallyCompactSpace B := hB.locallyCompactSpace
  have : Nonempty B := hne.to_subtype
  obtain ⟨i, x, hx⟩ := nonempty_interior_of_iUnion_of_closed
    (f := fun i : {i // ∃ y ∈ B, f i y ≠ 0} => {x : B | f i.1 x = 0})
    (fun i => isClosed_eq (hf i.1).continuousOn.domRestrict continuous_const)
    (Set.eq_univ_of_forall fun x => by
      obtain ⟨i, h1, h2⟩ := h x x.2
      exact Set.mem_iUnion.2 ⟨⟨i, h2⟩, h1⟩)
  obtain ⟨y, hy, hy'⟩ := i.2
  refine hy' ((hf i.1).eqOn_zero_of_preconnected_of_eventuallyEq_zero hc x.2 ?_ hy)
  have := hB.isOpenEmbedding_subtypeVal.image_mem_nhds.2 (mem_interior_iff_mem_nhds.1 hx)
  filter_upwards [this]
  rintro _ ⟨z, hz, rfl⟩
  exact hz

end AbelianMotives.ClassicalResults₂.HalfTwist₂
