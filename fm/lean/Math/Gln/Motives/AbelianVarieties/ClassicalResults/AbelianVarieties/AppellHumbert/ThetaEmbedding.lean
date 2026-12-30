import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.FrameValues
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.ComplexFibresDefs
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.WeilPairingComparison

noncomputable section
namespace AbelianMotives.ClassicalResults₂.AppellHumbert₂
open ShtukaTheory.Abelian CategoryTheory AlgebraicGeometry

theorem thetaLift (H1 : AppellHumbert) (H2 : WeilRiemann) (h1 : StLine) (h2 : StPull) (h4 : StUnif) (h7 : StFunctor)
    (h9 : StSections) (ap : StPositive) : ThetaLift := by
  intro ℓ _ g d U ζ ε C φ hε t
  obtain ⟨u, hΩ, hp, hP, χ, τ, hu⟩ := isAppellHumbert_of_normal H1 H2 h4 h7 h9 ap t (Lift.pos U φ) (C.unif φ) hε (C.normal φ)
  obtain ⟨ϑ, a, b, c⟩ := Lift.core h1 h2 h7 h9 U.𝒜 (X := abelianVarietyOf (C.fc φ).B t.dim) (C.fc φ).pr (C.fc φ).isBase.isPullback
    (u := u) (τ := τ) hu
  refine ⟨hP, χ, ϑ, hu.norm, fun i => hΩ ▸ a i, b, fun w => ?_⟩
  have e : u.e w = ((C.unif φ).e (.ofAdd w)).left := congrArg Subtype.val (hp w)
  have := c w
  rw [e] at this
  exact this

end AbelianMotives.ClassicalResults₂.AppellHumbert₂
