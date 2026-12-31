import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.CrystallineRankTwo
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SteinbergBlocks.Main
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorInduction.RepeatedBlocks
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.TraceDifference
import Gln.Reciprocity.RegularWeight.Assembly.Reciprocity.LiftingTheorems

namespace SemistableCompatibility.I
theorem blkSOf_holds : T.BlkSOf :=
  blkSOf DeRhamReciprocity.sharedTransferHypotheses_holds DeRhamReciprocity.chrX DeRhamReciprocity.AutomorphicTransferProperties.trA.2.2.1 Main0.locS EichlerShimuraIwahori.esW EichlerShimuraIwahori.wdW EichlerShimuraIwahori.r1T' EichlerShimuraIwahori.rDw DeRhamReciprocity.crBox DeRhamReciprocity.F.IrreducibleBigImage.irrBig_holds
    (SemistableCompatibility.stOffBc DeRhamReciprocity.sharedTransferHypotheses_holds DeRhamReciprocity.gal0E DeRhamReciprocity.F.IrreducibleBigImage.irrBig_holds) (fun p _ => PadicHodge.trans p) fun p _ => PadicHodge.local_admissibility_laws p
end SemistableCompatibility.I
