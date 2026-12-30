import Gln.Results.Clauses.Motives.CorrespondenceRing.ChowStatement
import Gln.Results.Clauses.Motives.CorrespondenceRing.CompositionSteps
import Gln.Results.Clauses.Schemes.ProjectiveSpace.GenericSmoothness
import Gln.Functoriality.SmallRank.EtaleCohomology.ShimuraTower.SmoothProjectiveBaseChange

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace MainClauses.ArithmeticGeometry.Chow

attribute [local irreducible] EtaleCohomologyTheory.W gysin

theorem examples_of (fe : St_finiteEtale) : Examples := by
  refine fun k X f d hX => ⟨fun Z e _ _ dim => isPure_of_dimension k d Z _ ?_ dim, fun c => ⟨⟨c.variety.2, ⊤, by simp, ?_⟩, fun ℓ _ i => ?_⟩⟩
  · obtain ⟨n, m, _, hm⟩ : IsProjective (pullback.fst f f ≫ f) := hX.square.2
    exact ⟨n, e ≫ m, inferInstance, by rw [Category.assoc, hm]⟩
  · have := c.variety.1
    have h : SmoothOfRelativeDimension (0 + d) ((⊤ : c.C.Opens).ι ≫ c.g) := inferInstance
    rwa [zero_add] at h
  · have square := UnitarySimilitudeShimura.ShimuraTowerCohomology.bcMap_isPullback (φ := algebraMap k CharactersWithLocalConditions.Qb) c.c₂ c.h₂
    have := fe ℓ d _ _ (pullback.snd f _) (UnitarySimilitudeShimura.bcMap (algebraMap k CharactersWithLocalConditions.Qb) c.c₂ c.h₂) (hX.baseChange (.of_hasPullback _ _))
      (by rw [EtaleCohomologyTheory.Van.bcMap_snd]; exact c.variety.baseChange (.of_hasPullback _ _))
      (MorphismProperty.of_isPullback square c.finite) (MorphismProperty.of_isPullback square c.etale) i
    unfold Correspondence.act Projector.Correspondence.act
    rw [← this]

theorem composition_of (sheets : SheetsOfFiniteMap) (commute : St_commute) (compose : St_compose) (descent : St_descent) : Composition := by
  intro k X f d hX c c'
  obtain ⟨one, mul⟩ := compose d _ (pullback.snd f (UnitarySimilitudeShimura.spectrumMap₂ (algebraMap k CharactersWithLocalConditions.Qb))) (hX.baseChange (.of_hasPullback _ _))
  have alg (c : Correspondence d f) : IsAlgebraic d (pullback.snd f (UnitarySimilitudeShimura.spectrumMap₂ (algebraMap k CharactersWithLocalConditions.Qb))) fun ℓ _ i => c.act ℓ i := by
    unfold Correspondence.act
    exact one _ (UnitarySimilitudeShimura.bcMap (algebraMap k CharactersWithLocalConditions.Qb) c.a c.ha) (UnitarySimilitudeShimura.bcMap (algebraMap k CharactersWithLocalConditions.Qb) c.b c.hb)
      (by rw [EtaleCohomologyTheory.Van.bcMap_snd, EtaleCohomologyTheory.Van.bcMap_snd]) (by rw [EtaleCohomologyTheory.Van.bcMap_snd]; exact ((sheets k d c.Z).2 c.g c.pure).2.2.2 _ _)
  exact descent k X f d hX (fun ℓ _ i => c.act ℓ i * c'.act ℓ i) (mul _ _ (alg c) (alg c')) fun ℓ _ i g => (commute k X f d hX c ℓ i g).mul_left (commute k X f d hX c' ℓ i g)

end MainClauses.ArithmeticGeometry.Chow
