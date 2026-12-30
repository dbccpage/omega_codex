import Gln.Results.Clauses.EtaleCohomology.SmoothProper.Resolution
import Gln.Results.Clauses.EtaleCohomology.SmoothProper.ProjectiveModification
import Gln.Results.Clauses.EtaleCohomology.SmoothProper.DisjointUnion
import Gln.Results.Clauses.EtaleCohomology.SmoothProper.ModificationBaseExtension
import Gln.Results.Clauses.EtaleCohomology.SmoothProper.RetractionUniqueness
import Gln.Results.Clauses.EtaleCohomology.SmoothProper.FiniteLevelRetraction
import Gln.Results.Clauses.EtaleCohomology.SmoothProper.InverseLimitRetraction
import Gln.Results.Clauses.EtaleCohomology.SmoothProper.AdicRetraction
import Gln.Results.Clauses.EtaleCohomology.SmoothProper.MatrixSummand
import Gln.Results.Clauses.EtaleCohomology.SmoothProper.WeightMonodromySummands
import Gln.Results.Clauses.EtaleCohomology.SmoothProper.LocalWeightMonodromy
import Gln.Results.Clauses.EtaleCohomology.SmoothProper.DeRhamPure
import Gln.Results.Clauses.EtaleCohomology.SmoothProper.PadicSummands
import Gln.Results.Clauses.EtaleCohomology.Mixed.OpenClosedFunctors
import Gln.Results.Clauses.EtaleCohomology.Mixed.RelativeCohomologyFunctoriality
import Gln.Results.Clauses.EtaleCohomology.Mixed.Semipurity
import Gln.Results.Clauses.Schemes.Modifications.OpenInSmoothProjective
import Gln.Results.Clauses.EtaleCohomology.Mixed.Filtrations
import Gln.Results.Clauses.EtaleCohomology.Mixed.InverseLimits
import Gln.GaussianModel.RankTwo.SupplementaryTheorems

set_option autoImplicit false

open MainClauses.ArithmeticGeometry.Mixed

namespace MainClauses.ArithmeticGeometry.Proper

theorem modification : St_Modification := SchemeModifications.modification' BlowUps.chow resolution baseChange_laws

theorem retraction : St_Retract :=
  have t := towerLimitLaws_holds filt
  have h := hrs subs
  retract t (cover baseChange_laws modification union) extend (level (unique subs h baseChange_laws (semi baseChange_laws (semiAffine baseChange_laws)))) (limit t)

theorem weightMonodromy : WeightMonodromy :=
  have w := Collection.Top.weightMonodromy
  have s := summand retraction
  ⟨overPAdic s away w.1, jannsen s atP w.2.1 w.2.2.2.2.2, global s atP w.2.2.2.1, fun _ _ _ _ _ h => ⟨h.1, h.isProper⟩⟩

end MainClauses.ArithmeticGeometry.Proper
