import Gln.GaussianModel.RankTwo.SecondReduction.Series.CountableCopies.BoundOperators
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Units.Defs
import Gln.GaussianModel.RankTwo.SecondReduction.Series.ValuedEmbeddings.Defs

noncomputable section
namespace RankTwoForms.Integers.Series
open GaussianFoundations GaussianFoundations.Galois Maass Planes ValuedField

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} {W : AllFields τ L}
  (Φ : HugePrime Q W) (D : Shape W)

def Shape.Lifts (a : Fld) (U : Φ.Star.Res.Map Unit Unit) : Prop := ∀ p : RayPrime, p.abv a ≤ 1 → ∃ (Ψ V d : Φ.Star.Map Unit Unit) (S : Set Site),
  d.graph = Φ.named (fun q => (D.scaling q.gen).graph) ∧ V * d = d * Ψ ∧ ValuedField.red V.graph = U.graph ∧
    finitary Ψ.graph ∧ On (D.Y.sites ∪ D.sources)ᶜ Ψ.graph ∧ S.Countable ∧ Φ.IntegralOn S p Ψ

structure Plain where
  U : Fld → (Φ.Star.Res.Map Unit Unit)ˣ
  lifts (a) : D.Lifts Φ a (U a).1 ∧ D.Lifts Φ a (U a)⁻¹.1
  image_step (a) : (U a).1.image (ValuedField.red (Φ.named fun _ => D.step a)) = ValuedField.red (Φ.named fun _ => D.step a)
  image_polys (a) {s} : 0 ≤ s →
    (U a).1.image (ValuedField.red (Φ.named fun _ => D.C.polys Unit s)) = ValuedField.red (Φ.named fun _ => D.C.polys Unit s)
  bound (s : Finset Fld) {J : Fld → Φ.Star.Res.Sub Unit} {v w : ℝ} : (∀ a ∈ s, On (D.C.sites ∪ D.sources) (J a)) → 0 ≤ v → v + D.m < w → w ≤ 1 / 2 →
    exc (ValuedField.red (Φ.named fun _ => D.P.polys Unit v)) (s.inf fun a => (U a).1.preimage (ValuedField.red (Φ.named fun _ => D.step a) ⊔ J a)) ≤
      D.cost (fun A => ValuedField.red (Φ.named A)) s J w

end RankTwoForms.Integers.Series
