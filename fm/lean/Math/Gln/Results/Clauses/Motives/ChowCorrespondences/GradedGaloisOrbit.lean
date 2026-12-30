import Gln.Results.Clauses.Motives.HomologicalMotives.Steps
import Gln.Results.Clauses.Motives.Correspondences.GaloisOrbits

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace MainClauses.ArithmeticGeometry.Chow

open Orbit in
theorem st_orbitM (maps : St_maps) (sheets : SheetsOfFiniteMap) (_dim : St_dimension) : GradedCorrespondenceOrbit := by
  intro k X Y r d T a b hr ab prime
  have := prime.1
  have : Normal k CharactersWithLocalConditions.Qb := inferInstance
  obtain ⟨G, G₁, G₂⟩ : ∃ G : T ⟶ pullback X.f Y.f, G ≫ pullback.fst _ _ = a ≫ pullback.fst _ _ ∧ G ≫ pullback.snd _ _ = b ≫ pullback.fst _ _ :=
    ⟨pullback.lift _ _ (by rw [Category.assoc, Category.assoc, pullback.condition, pullback.condition, reassoc_of% ab]), pullback.lift_fst _ _ _,
      pullback.lift_snd _ _ _⟩
  obtain ⟨Z, c, ι, int, proj, closed, fst, snd, dense⟩ := exists_image maps (algebraMap k CharactersWithLocalConditions.Qb) prime.2.1 (Model.product maps X.variety.2 Y.variety.2) G
    (by rw [reassoc_of% G₂, pullback.condition, Category.assoc])
  obtain ⟨mem, all⟩ := components _ ι dense
  obtain ⟨d', hd⟩ := exists_dim proj
  have pure := isPure_of_dimension k d' Z _ proj hd
  have h := dim_eq (((sheets _ d' _).2 _ (((sheets k d' Z).2 _ pure).2.2.2 _ (algebraMap k CharactersWithLocalConditions.Qb))).2.1 ⟨_, mem⟩)
  have range : Set.range (component ⟨_, mem⟩) = Set.range ι := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  rw [← dim_range (component ⟨_, mem⟩).isEmbedding, range, dim_range ι.isEmbedding, dim_eq prime] at h
  obtain rfl : d = d' := by exact_mod_cast h
  refine ⟨⟨Z, _, c ≫ pullback.fst _ _, c ≫ pullback.snd _ _, by rw [Category.assoc, pullback.condition], Category.assoc _ _ _, d, pure, hr⟩,
    ι, closed, ?_, ?_, mem, all⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, UnitarySimilitudeShimura.bcMap, pullback.lift_fst, ← G₁, ← fst]
      simp only [Category.assoc]
    · rw [Category.assoc, UnitarySimilitudeShimura.bcMap, pullback.lift_snd, Category.comp_id, snd, ab]
  · apply pullback.hom_ext
    · rw [Category.assoc, UnitarySimilitudeShimura.bcMap, pullback.lift_fst, ← G₂, ← fst]
      simp only [Category.assoc]
    · rw [Category.assoc, UnitarySimilitudeShimura.bcMap, pullback.lift_snd, Category.comp_id, snd]

end MainClauses.ArithmeticGeometry.Chow
