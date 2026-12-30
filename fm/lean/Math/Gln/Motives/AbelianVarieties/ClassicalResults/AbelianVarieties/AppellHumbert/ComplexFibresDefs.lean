import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.AnalyticStatements
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.Defs

noncomputable section
namespace AbelianMotives.ClassicalResults₂.AppellHumbert₂
open CategoryTheory ShtukaTheory.Abelian

def ThetaLift : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] (g d : ℕ) (U : VersalFamily.Univ g d) (ζ : ℕ → Qbar) (ε : ℤ) (C : VersalFamily.Choice ℓ U ζ ε)
    (φ : U.R →+* ℂ), ε * ε = 1 → VersalFamily.OfType (C.fc φ).B ((C.fc φ).pull U.𝒜.pol) g d →
  Principal (C.unif φ).period ∧ ∃ (χ : (HomologyBasisIndex g → ℤ) → ℂ) (ϑ : Fin (U.N + 1) → E g → ℂ), (∀ a, ‖χ a‖ = 1) ∧
    (∀ i, Theta (C.unif φ).period ((d : ℂ) • 1) χ (ϑ i)) ∧ LinearIndependent ℂ ϑ ∧
    ∀ w, VersalFamily.IsCoords (C.up φ w ≫ U.𝒜.frame.toProj) (ϑ · w)

end AbelianMotives.ClassicalResults₂.AppellHumbert₂
