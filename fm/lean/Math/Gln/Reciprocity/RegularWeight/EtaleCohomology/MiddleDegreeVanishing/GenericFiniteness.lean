import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.WeightsUnderBaseChange
import Gln.Functoriality.SmallRank.Schemes.Correspondences.ResidueFieldsFiniteFibres
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace RationalPointLifting

theorem lift_pt {κ : Type} [Field κ] [IsAlgClosed κ] {E X : SmallScheme₂} (e : E ⟶ X) [Surjective e]
    [LocallyOfFiniteType e] (z : Sp κ ⟶ X) : ∃ w : Sp κ ⟶ E, w ≫ e = z := by
  have hs : Surjective (pullback.snd e z) := inferInstance
  have hl : LocallyOfFiniteType (pullback.snd e z) := inferInstance
  have : JacobsonSpace ↥(pullback e z) := LocallyOfFiniteType.jacobsonSpace (pullback.snd e z)
  obtain ⟨p, -⟩ := hs.surj (closedPoint κ)
  obtain ⟨x, -, hx⟩ := nonempty_inter_closedPoints (Set.nonempty_of_mem (Set.mem_univ p))
    isClosed_univ.isLocallyClosed
  have hx' : IsClosed {x} := hx
  have ht := pointOfClosedPoint_comp (pullback.snd e z) x hx'
  refine ⟨pointOfClosedPoint (pullback.snd e z) x hx' ≫ pullback.fst e z, ?_⟩
  rw [Category.assoc, pullback.condition, ← Category.assoc, ht, Category.id_comp]

end RationalPointLifting

theorem genFin_holds : GenericWeightMatching.GenFin := by
  intro O K _ _ _ hT A' A γ xK
  have : IsAlgClosed K := hT.cl
  have : LocallyOfFiniteType γ.e := locallyOfFiniteType_of_comp γ.e γ.d₂
  refine ((MiddleDegreeVanishing.FiniteOfFinitePoints.pts_finite (γ.e ≫ γ.d₂) xK).image (· ≫ γ.e)).subset ?_
  intro z hz
  obtain ⟨w, hw⟩ := RationalPointLifting.lift_pt γ.e z
  refine ⟨w, ?_, hw⟩
  show w ≫ γ.e ≫ γ.d₂ = xK
  rw [← Category.assoc, hw]
  exact hz

end NearbyCycles
