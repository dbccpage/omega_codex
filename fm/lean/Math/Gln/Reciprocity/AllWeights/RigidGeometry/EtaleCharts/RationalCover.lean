import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodSheaf.SiteCoefficients
import Gln.Reciprocity.AllWeights.Schemes.IntegralModels.ProjectiveModel
import Gln.Reciprocity.AllWeights.Schemes.IntegralModels.FibrePowers
import Gln.Reciprocity.AllWeights.Schemes.IntegralModels.PatchLifting
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PerfectRings.SplitCovers
import Gln.Reciprocity.AllWeights.RigidGeometry.EtaleCharts.PatchPoints

set_option maxHeartbeats 200000

noncomputable section

open CategoryTheory AlgebraicGeometry PadicHodge PerfectRingCohomology

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {p : ℕ} [Fact p.Prime]

namespace Cover

theorem valuative (c : PerfectTestObject p) : Valuative p c.A where
  tf := c.tz.td.1
  td := c.tz.td.2
  jac a := by
    haveI := c.tz.cpl
    have h := IsAdicComplete.le_jacobson_bot (Ideal.span {(p : c.A)}) (Ideal.mem_span_singleton_self _)
    rw [add_comm]
    exact Ideal.mem_jacobson_bot.1 h a

theorem refines (c : PerfectTestObject p) : Refines c.A := fun X x ι U hU => c.genA.cov' X x ι U fun _ _ => hU _

end Cover

theorem IsModel.exists_cover {d N : ℕ} {X : Scheme.{0}} {f : X ⟶ Spec (.of ℤ_[p])} (h : IsModel d N f) :
    ∃ (Y : Pts p) (v : Y.Hom (padicSchemePoints f)), (∀ c, Function.Surjective (v.f.app c)) ∧
      ∀ a, ∃ (R : Type) (_ : CommRing R) (_ : Algebra ℤ_[p] R) (w : (padicAlgebraPoints p R).Hom (v.pow a)),
        Framed p d R ∧ ∀ c, Function.Bijective (w.f.app c) :=
  Cover.exists_cover h Cover.valuative Cover.refines

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
