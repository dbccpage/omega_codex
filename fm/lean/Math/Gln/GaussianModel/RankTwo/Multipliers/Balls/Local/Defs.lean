import Gln.GaussianModel.RankTwo.Multipliers.Balls.PointsWithModule.Defs
import Gln.GaussianModel.RankTwo.BaseChange.Classes

noncomputable section
namespace RankTwoForms.Surf
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub

variable {k L : Lin} [Tensor k] [Complete k] [Tensor L] (S : Surf k) (ξ : S.SystemClass₂) (K X : SubsystemClass (Fun k))

structure FixedSub : Prop where
  isOver : X.Over S.V.const S.V.field
  whole : S.Fixed X.whole

structure Ideal : Prop extends S.FixedSub X where
  share : X.share = 1

def div : S.SystemClass₂ := S.cls X.whole - X.share • S.cls X.sub

def localShare : S.SystemClass₂ := S.div K - S.div (K + X)

@[irreducible] def complete : SubsystemClass (Fun k) := Classical.epsilon fun Y => X ≤ Y ∧ S.Ideal Y ∧ S.div Y = S.div X

def IsExact (ψ : Spot S.V.const S.V.field L) : Prop := ∀ ⦃X⦄, S.FixedSub X → dot ξ (S.localShare K X) = ψ.share X * dot ξ (S.div K)

structure AnySpot where
  L : Lin
  [tensor : Tensor L]
  [complete : Complete L]
  [rich : IsRich L]
  spot : Spot S.V.const S.V.field L

attribute [instance] AnySpot.tensor AnySpot.complete AnySpot.rich

instance [IsRich k] : Nonempty S.AnySpot := ⟨Fun k, ∅, Set.countable_empty, (SitedFieldEmbedding.id _).toPartialFieldEmb _, (SitedFieldEmbedding.id (Fun k)).toSpec.toPSpec _, S.V.le, fun _ _ => rfl,
  fun _ _ => On.inl, fun _ _ _ => rfl, fun _ _ y z => (On.indep_compl y z).symm.rk_inf.le⟩

@[irreducible] def anyExact [IsRich k] : S.AnySpot := Classical.epsilon fun p => S.IsExact ξ K p.spot

abbrev exact [IsRich k] : Spot S.V.const S.V.field (S.anyExact ξ K).L := (S.anyExact ξ K).spot

end RankTwoForms.Surf
