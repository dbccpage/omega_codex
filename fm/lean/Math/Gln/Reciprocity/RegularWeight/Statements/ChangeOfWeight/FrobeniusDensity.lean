import Gln.Reciprocity.RegularWeight.Statements.WeightChange.FullComponents
import Gln.Reciprocity.RegularWeight.AutomorphicForms.AutomorphyLifting.CMFieldStatements

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation NumberField

noncomputable section
namespace ChangeOfWeight.GaloisSetting

def WDenOf : Prop := ∀ (l m c : ℕ) [Fact l.Prime] (L E₀ L₁ : Fld) [NumberField L] [IsCMField L] (E : Cf l)
  (D : FramedDeformation.GlobalLiftingData l E m) {q : ℕ} (Q : ℕ → FramedDeformation.TaylorWilesPrimes q) (Ix : ℕ → Type) (ix : ∀ n, Ix n → AdelicSymplecticBasics.Pl L × ℕ × Bool),
  NormFunctor.IsCyclotomicCongruenceField l m c L E₀ L₁ → D.L = L → (∀ n i, (Q n).φ i ∈ Gal L) →
  (∀ n, ∃ Z : Set (AdelicSymplecticBasics.Pl L), Z.Finite ∧ ∀ w ∈ NormFunctor.heckeComparisonPlaces₂ l c E₀ L, w ∉ Z → ∃ a, (ix n a).1 = w) →
  ChangeOfWeight.FrobeniusSetsDense D L₁ fun n => {γ | (∃ i, γ = ((Q n).φ i)⁻¹) ∨ ∃ a, ∃ P, TameTaylorWilesSystems.Ov (ix n a).1 P ∧ IsFrob L P γ⁻¹}

end ChangeOfWeight.GaloisSetting
