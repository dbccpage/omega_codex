import Gln.GaussianModel.RankTwo.Heights.GaussPoints.Hypotheses
import Gln.GaussianModel.RankTwo.Points.Skew.Main
import Gln.GaussianModel.RankTwo.Points.Grid.Main
import Gln.GaussianModel.RankTwo.Points.Grid.Existence
import Gln.GaussianModel.RankTwo.Points.Cuts.ShortDirections.Main

namespace RankTwoForms.Heights.Gauss
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points Filter

variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] [IsRich L] [HasCopies L] [ValuedLimits] {W : AllFields τ L} [Tensor Ω] [Complete Ω]
  {S : GenericSurface Ω} {Y : Coordinate W} (R : S.Realises Y)

theorem typical_rules {Θ : Integers.Theta L} (Q : Square Θ) [Q.Crossings] [Q.Taylor] [Q.HasMembers Y] [Levels.Reciprocal Θ Y.toRules]
    [Levels.SmallExcess Y.toRules] (same : ∀ p, Θ.primes.div p = W.primes.div p) :
    ∀ᶠ F in typicalFar W, ∀ f, F.Embeds R f → (F.sample R f).IsGeneric F.w → Rules (F.sample R f) F.gauss := by
  have := Knives.Short.blocksFill R.unitDegree
  filter_upwards [typical_isSkew R Q same, typical_columns_plain R same, typical_sharpTurn_gauss R] with F skew col sharp f e h
  have g := e.isGeneric_gauss h F.carries
  refine .mk g (e.irreducible h fun s => ⟨_, col f e h s⟩) (Far.steady_gauss R f) (fun η p => ?_) (skew f e h).shares_gauss
  refine (sharp f η p).mono fun k w c q => (w c q).mono fun r w δ m t M x b b0 rank ⟨X, low, l⟩ => w δ m t b0 rank ?_
  exact (e.algebraic le_sup_right g.type low.over
    (Class.inf _ (Class.le_adjoin S.const.toClass _ low.over.source) low.alg.formula) (fun _ z => (low.alg.rat.tilt_le 0 z).trans low.deg) l).mono le_rfl
    (congrArg (· * b) ((l.mean_rank g).trans (rank_sysOver ..))).ge

end RankTwoForms.Heights.Gauss
