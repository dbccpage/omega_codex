import Gln.Functoriality.SmallRank.Schemes.Correspondences.ResidueFieldsFiniteFibres
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.HeckeMaps
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace IsolatedRationalPoint

theorem isOpen_and_isClosed_singleton_rationalPoint {Ω : Type} [Field Ω] [IsAlgClosed Ω] {Z : SmallScheme₂} (f : Z ⟶ Sp Ω) [LocallyOfFiniteType f]
    (O : Set Z) (hO : IsOpen O) (hfin : {a : Sp Ω ⟶ Z | a ≫ f = 𝟙 _ ∧ a (closedPoint Ω) ∈ O}.Finite)
    (a0 : Sp Ω ⟶ Z) (h0 : a0 ≫ f = 𝟙 _) (hO0 : a0 (closedPoint Ω) ∈ O) :
    IsOpen ({a0 (closedPoint Ω)} : Set Z) ∧ IsClosed ({a0 (closedPoint Ω)} : Set Z) := by
  have : JacobsonSpace Z := LocallyOfFiniteType.jacobsonSpace f
  have hc : IsClosed ({a0 (closedPoint Ω)} : Set Z) := MiddleDegreeVanishing.HeckeCorrespondence.GroundPointFibreDim.pt_closed f ⟨a0, h0⟩
  refine ⟨?_, hc⟩
  let F : Set Z := (fun a : Sp Ω ⟶ Z => a (closedPoint Ω)) ''
    ({a : Sp Ω ⟶ Z | a ≫ f = 𝟙 _ ∧ a (closedPoint Ω) ∈ O} ∩ {a | a (closedPoint Ω) ≠ a0 (closedPoint Ω)})
  have hF : IsClosed F := by
    have hFf : F.Finite := (hfin.subset Set.inter_subset_left).image _
    rw [← F.biUnion_of_singleton]
    refine hFf.isClosed_biUnion fun z hz => ?_
    obtain ⟨a, ⟨⟨ha1, -⟩, -⟩, rfl⟩ := hz
    exact MiddleDegreeVanishing.HeckeCorrespondence.GroundPointFibreDim.pt_closed f ⟨a, ha1⟩
  have heq : O ∩ Fᶜ = {a0 (closedPoint Ω)} := by
    apply Set.Subset.antisymm
    · intro y hy
      by_contra hne
      obtain ⟨z, ⟨⟨hzO, hzF⟩, hz0⟩, hzc⟩ := nonempty_inter_closedPoints
        (Z := O ∩ Fᶜ ∩ {a0 (closedPoint Ω)}ᶜ) ⟨y, hy, hne⟩
        ((hO.inter hF.isOpen_compl).inter hc.isOpen_compl).isLocallyClosed
      obtain ⟨a, ha1, rfl⟩ := UnitaryShimuraModels.AffineOrdinaryLocusAux.rat_of_closed f z hzc
      exact hzF ⟨a, ⟨⟨ha1, hzO⟩, hz0⟩, rfl⟩
    · rintro _ rfl
      refine ⟨hO0, ?_⟩
      rintro ⟨a, ⟨-, hne⟩, he⟩
      exact hne he
  rw [← heq]
  exact hO.inter hF.isOpen_compl

theorem sec_inj {Ω : Type} [Field Ω] {Z : SmallScheme₂} (f : Z ⟶ Sp Ω) {a b : Sp Ω ⟶ Z} (ha : a ≫ f = 𝟙 _)
    (hb : b ≫ f = 𝟙 _) (h : a (closedPoint Ω) = b (closedPoint Ω)) : a = b :=
  congrArg Subtype.val (MiddleDegreeVanishing.HeckeCorrespondence.GroundPointFibreDim.pt_inj f (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) h)

end IsolatedRationalPoint
end NearbyCycles
