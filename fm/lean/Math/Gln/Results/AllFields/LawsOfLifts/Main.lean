import Gln.Results.AllFields.LawsOfLifts.AlmostAllPlaces
import Gln.Results.AllFields.LawsOfLifts.TransferSatake
import Gln.Results.AllFields.LawsOfLifts.RestrictionOfScalars
import Gln.Results.AllFields.LawsOfLifts.Branching
import Gln.Results.AllFields.LawsOfLifts.Degrees
import Gln.Results.AllFields.LawsOfLifts.Twists
import Gln.Results.AllFields.LawsOfLifts.TensorInductionAsai
import Gln.Results.AllFields.LawsOfLifts.GaloisSide
import Gln.Results.AllFields.WeilDeligneOperations.SubquotientsAboveEll
import Gln.Results.AllFields.LHomomorphisms.Main
import Gln.Results.AllFields.TensorInduction.Main
import Gln.Results.AllFields.WeilDeligneOperations.LocalMain

set_option autoImplicit false

open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.Rest in
theorem SectionsAndComplements.Close.LawsOfLifts.result : Result ∧ Rest.WeilDeligneOperations₂.SubquotientsInductionsAboveEll :=
  have H := Rest.Hom.result
  have T := Rest.TensorInduction₂.result
  have tr := transfers st_class H
  have tl := tensorLifts almostAll (LawsOfLifts.induction H) BlockLifts.result T
  ⟨⟨⟨almostAll, tr, LawsOfLifts.operations almostAll H T.1, LawsOfLifts.induction H, stages almostAll tr (LawsOfLifts.induction H), LawsOfLifts.blocks H T.1, branching, powers, twists st_degrees,
    twistsL st_degrees almostAll, tl, directSum Rest.WeilDeligneOperations₂.resultLocal, tensorInduction BlockLifts.result T tl, compositeFactors, LawsOfLifts.factors BlockLifts.result, adicTransfers H, LawsOfLifts.conjugation H⟩,
    H, T, Rest.WeilDeligneOperations₂.resultLocal, Rest.WeilDeligneOperations₂.moreAway⟩, Rest.WeilDeligneOperations₂.moreAbove⟩
