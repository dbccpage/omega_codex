import Gln.Functoriality.SmallRank.Statements.SolubleTransfers.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.ModelStatement

namespace FontaineMazurTheory.Automorphy

class Transfers : Prop where
  baseChange : SolubleTowers.BaseChange
  tempered : CyclicBaseChange.T4S
  model : CyclicBaseChange.Model

end FontaineMazurTheory.Automorphy
