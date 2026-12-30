import Gln.Results.AllFields.LHomomorphisms.TransferFinitePlaces
import Gln.Results.AllFields.LHomomorphisms.TransferInfinitePlaces
import Gln.Results.AllFields.LGroups.HodgeTateCocharacter02
import Gln.Results.AllFields.Transfers.Existence
import Gln.Results.AllFields.Transfers.SatakeElements
import Gln.Results.AllFields.LHomomorphisms.Examples02
import Gln.Results.AllFields.LHomomorphisms.BlockDiagonalEmbeddings
import Gln.Results.AllFields.Transfers.Twists
import Gln.Results.AllFields.Transfers.TensorInductionAsaiLifts
import Gln.Results.AllFields.Transfers.OperationsAlongModels
import Gln.Results.AllFields.LawsOfLifts.LGroupLifts
import Gln.Results.AllFields.Transfers.MultipliersSigns
import Gln.Results.AllFields.Transfers.ReciprocityOperations
import Gln.Results.AllFields.WeilDeligneOperations.TensorOperations
import Gln.Results.AllFields.WeilDeligneOperations.RestrictionInduction
import Gln.Results.AllFields.WeilDeligne.GrothendieckDeligne
import Gln.Results.AllFields.Transfers.Sums
import Gln.Results.AllFields.LGroups.AttachedRepresentations

set_option autoImplicit false

theorem SectionsAndComplements.Close.Gq.laws : Result :=
  have core := core_of st_coreFin st_coreInf
  have ch := a_charts core
  have ta := a_transfersA core
  have mo := a_models ch
  have eb := a_examplesB a_criterion ch ta
  glue a_twists a_sums (a_tensor mo) (a_signs mo) (a_pairs mo) (local_of a_localA a_localB) mo ch a_criterion ta (a_transfersB a_criterion ch ta)
    (examples_of (a_examplesA a_criterion ch ta) eb) (a_lawsA ch mo) (a_lawsB ch) (a_attachedA a_criterion ta eb) a_attachedB a_attachedC
