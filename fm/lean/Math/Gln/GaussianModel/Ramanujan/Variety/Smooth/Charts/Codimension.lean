import Gln.GaussianModel.Ramanujan.Variety.Smooth.Charts.AdaptedCoordinates
import Gln.GaussianModel.Ramanujan.Variety.Smooth.Bundles.CompleteIntersection
import Gln.GaussianModel.Ramanujan.Variety.Dimension.IntegralVarieties

namespace RamanujanBound.Variety
open RingTheory.Sequence

theorem Point.Equations.length_eq_height {k : Type} [CommRing k] {X : Variety k} [IsNoetherianRing X.A] {x z : X.Point} {l : List X.Form}
    (h : x.Equations z.ideal l) (le : z ≤ x) : l.length = z.ideal.height := by
  obtain ⟨s, hs, H⟩ := h.spread
  replace h := H z (hs <| le ·)
  have m : ∀ a ∈ l.map Form.val, a ∈ z.ideal := List.forall_mem_map.2 h.mem
  have e : Ideal.ofList ((l.map Form.val).map (algebraMap X.A z.Ring)) = IsLocalRing.maximalIdeal z.Ring := by
    rw [← Ideal.map_ofList, ← Localization.AtPrime.map_eq_maximalIdeal]
    exact le_antisymm (Ideal.map_mono (Ideal.span_le.2 m))
      (Ideal.map_le_iff_le_comap.2 fun a m => (IsLocalization.algebraMap_mem_map_algebraMap_iff z.ideal.primeCompl z.Ring ..).2 (h.span a m))
  have := ringKrullDim_add_length_eq_ringKrullDim_of_isRegular _
    (.of_isWeaklyRegular_of_mem_maximalIdeal _ (fun _ m => e.le (Ideal.subset_span m)) ((isWeaklyRegular_map_algebraMap_iff z.Ring ..).2 h.regular))
  rw [e, ringKrullDim_eq_zero_of_isField ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).1 inferInstance), zero_add, List.length_map, List.length_map,
    IsLocalization.AtPrime.ringKrullDim_eq_height z.ideal] at this
  exact WithBot.coe_injective this

variable {k : Type} [Field k] {X : Variety k} [X.Projective] [X.Integral] {z : X.Point}

theorem IsLocalCompleteIntersection.isLocalCompleteIntersectionOf_codim (h : X.IsLocalCompleteIntersection z.ideal) : X.IsLocalCompleteIntersectionOf z.ideal (X.dim - z.dim) := fun x hx =>
  (h x hx).imp fun _ e => ⟨e, Nat.cast_injective ((e.length_eq_height hx).trans z.height_eq)⟩

theorem SmoothAlong.isLocalCompleteIntersectionOf_codim (h : X.SmoothAlong z.ideal) (h' : (X.cut z.ideal).SmoothAlong ⊥) : X.IsLocalCompleteIntersectionOf z.ideal (X.dim - z.dim) :=
  (h.isLocalCompleteIntersection_of_smoothAlong h').isLocalCompleteIntersectionOf_codim

end RamanujanBound.Variety
