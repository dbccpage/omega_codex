import Gln.GaussianModel.RankTwo.GenericSurface.OverGroundField
import Gln.GaussianModel.RankTwo.Foundations.Weights.Constructions
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Defs
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Defs

noncomputable section
namespace RankTwoForms.Member
variable (m : Member) (t : LegTurn)

def turn : Member := m * .ofLegs (.exp (0, t)) 1

@[simp] theorem turn_g : (m.turn t).g = m.g := mul_one _
@[simp] theorem turn_leg_zero : (m.turn t).leg 0 = m.leg 0 * .exp (0, t) := rfl
@[simp] theorem turn_leg_one : (m.turn t).leg 1 = m.leg 1 := mul_one _
@[simp] theorem turn_scale : (m.turn t).scale = m.scale := funext (by simp [turn])
@[simp] theorem turn_zero : m.turn 0 = m := Member.ext (by simp) (funext (by simp [Prod.mk_zero_zero]))

end RankTwoForms.Member

namespace RankTwoForms.Points
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Equiv ValuedField

variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] (S : GenericSurface Ω) (f : SitedFieldEmbedding S.const.lin K) {ι : Type} [Finite ι]

abbrev fnOver (X : Ω.Sub ι) : (Fun K).Sub ι := Fun.map f (S.toSurf X)

def sysOver (X : Sys Ω) : Sys (Fun K) := sys (fnOver S f X.source) (fnOver S f X.kernel)

structure Sample (f : SitedFieldEmbedding S.const.lin K) where
  P : Type
  value : P → Member → K.Sub Unit
  on_value (z m) : On S.sites (value z m)
  rk_value (z m) : rk (value z m) = 1 / 2

namespace Sample
variable {S f} (Q : Sample S f) (w : Weight Q.P)

abbrev joint {n} (z : Fin n → Q.P) (x : Fin n × Member) : K.Sub Unit := Q.value (z x.1) x.2

structure IsGeneric : Prop where
  isMean : w.IsMean
  type : TendsToType w.ae (fun _ => (Fun.const K).invOn) Q.value fun m => fnOver S f (S.member m)
  losses {α : Type} [Finite α] {n} (p : α → Perm Site) (x : α → Fin n × Member) (C) :
    Tendsto (fun θ => w.pow n fun z => exc (blockOf (Q.joint z) p x) C - excMod θ (blockOf (Q.joint z) p x) C) atTop (𝓝 0)

abbrev Values (X : (Fun K).Sub ι) (A : Q.P → K.Sub ι) : Prop :=
  Tracks w.ae (fun _ => (Fun.const K).invOn) Q.value (fun m => fnOver S f (S.member m)) A X

def Evaluates (X : Sys (Fun K)) (Y : Samp K Q.P) : Prop :=
  ∃ (N A B : _) (_ : HasLim B), Q.Values w A B ∧ sys (Fun.const K N) A = X ∧ sampledSystem₂ N B = Y

def IsLattice (X : Sys (Fun K)) (M : Samp K Q.P) : Prop := ∃ Y, Q.Evaluates w X Y ∧ Y.Iso M

def member (m : Member) : Samp K Q.P := sampledSystem₂ ⊤ (Q.value · m)

def plain (s : Multiset Member) : Samp K Q.P := (s.map Q.member).prod

end Sample
end RankTwoForms.Points
