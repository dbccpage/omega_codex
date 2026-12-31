import Gln.Results.Clauses.AutomorphicForms.Functoriality.IsobaricOperations
import Gln.Results.Clauses.AutomorphicForms.Functoriality.AlgebraicLifts
import Gln.Results.Clauses.AutomorphicForms.Functoriality.WeilDeligneOperations
import Gln.Results.Clauses.AutomorphicForms.Functoriality.ParameterModel
import Gln.Results.Clauses.AutomorphicForms.Functoriality.AlgebraicSemisimplicity
import Gln.Results.Clauses.AutomorphicForms.Functoriality.CharactersToWeilDeligne
import Gln.Results.Clauses.AutomorphicForms.Functoriality.CentralWeights
import Gln.Results.Clauses.AutomorphicForms.Functoriality.SymmetricExteriorAdjoint
import Gln.Results.Clauses.AutomorphicForms.Functoriality.HolomorphicRepresentations
import Gln.Results.Clauses.AutomorphicForms.Functoriality.GaloisCompatibility
import Gln.Results.Clauses.AutomorphicForms.Transfer.Main
import Gln.Results.Clauses.LFunctions.RankinSelberg.Main
import Gln.Results.Clauses.GaloisRepresentations.CompatibleSystems.OperationsMain
import Gln.Results.Clauses.GaloisRepresentations.CompatibleSystems.InductionMain
import Gln.Results.Clauses.AutomorphicForms.CuspFormCorrespondence.AdicRepresentations
import Gln.Results.Clauses.Statements.Definitions.ChosenObjects

set_option autoImplicit false

namespace MainClauses.ArithmeticGeometry
open FunctorialOperations

theorem exactOperations : Words ∧ ExactOperations :=
  have ex := existence isobaricReciprocity
  have P := products pairs.1
  have T := transfers_holds
  ⟨words, T.1, ex, P, T.2.1, T.2.2.1, T.2.2.2.1, tensor ex st_wd st_weights P operations.1, FunctorialOperations.contragredient ex st_wd st_weights Dict.isSemisimple_dual, twist ex P,
    restriction ex st_wd st_weights T.2.2.1 operations.2.1, FunctorialOperations.induction ex st_weights T.2.2.2.1 MainClauses.ArithmeticGeometry.induction.1⟩

theorem exactLifts : Words ∧ ExactLifts :=
  have ex := existence isobaricReciprocity
  have lo := st_local st_alg st_model
  have C := complexLifts st_blocks grand_riemann_langlands_lFunctions_holds grand_riemann_hypothesis_holds.2.2.2.1 transfers_holds.2.2.2.2.2.2.2.2.2.2.2.2.1
  ⟨words, words.1, ex, characters, examples, algebraicLifts st_alg lo C, C, agreement st_alg lo C, composite st_alg ex (algebraicLifts st_alg lo C)⟩

end MainClauses.ArithmeticGeometry
