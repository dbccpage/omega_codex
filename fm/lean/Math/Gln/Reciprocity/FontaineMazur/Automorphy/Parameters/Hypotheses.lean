import Gln.Functoriality.SmallRank.Statements.Functoriality.MainTheorems
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.Statement02

namespace FontaineMazurTheory.Automorphy.Parameters

class Correspondence : Prop where
  supercuspidal : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists
  transfers : TotallyRealAndCMFunctoriality.FunctorialityTheorems

end FontaineMazurTheory.Automorphy.Parameters
