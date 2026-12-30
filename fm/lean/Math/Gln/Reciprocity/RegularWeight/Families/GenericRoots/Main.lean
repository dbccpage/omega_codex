import Gln.Reciprocity.RegularWeight.Families.GenericRoots.DistanceFromPowers
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.FramedDeformations.PointGluing
import Gln.Reciprocity.RegularWeight.Families.RefinedPoints.TransportAtPlace

theorem ReciprocityAssembly.nearOf_holds : ChangeOfWeight.WeightDescent₂.T.NearOf := by
  intro L _ _ n₀ mC l _ ι E I r b e hc hs hsm
  letI := I.rk
  exact ⟨hs.ok.near.1, hs.ok.near.2, ReciprocityAssembly.PointClosenessMonotone.close b _ hs.ok.near.1⟩

theorem ReciprocityAssembly.ballOf_holds : ChangeOfWeight.WeightDescent₂.T.BallOf := by
  intro L _ _ n₀ mC l _ ι E I r b e hc hs hsm hN
  exact ReciprocityAssembly.NormBallBound.ball FramedDeformation.GlobalPatchedRing.patchedRingGeneration_holds I r b e hc hs hsm hN

theorem ReciprocityAssembly.deRhamOnBase_holds : ChangeOfWeight.WeightDescent₂.T.DeRhamOnBaseHolds := by
  intro L _ _ n₀ mC l _ ι E I r b e hc hs hsm
  exact ReciprocityAssembly.DeRhamCase.dr ChangeOfWeight.PartialWeightSums.deRhamOfBlockCondition_holds I b hs.ok

theorem ReciprocityAssembly.needGGlue_holds : ChangeOfWeight.WeightDescent₂.T.NeedGGlue := ReciprocityAssembly.GenericityGluing.glue
