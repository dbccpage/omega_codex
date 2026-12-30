import Gln.GaussianModel.MaassForms.AdicConstants.OneNumberField.Defs
import Gln.GaussianModel.MaassForms.HardSubspace.CompatibleFlags

namespace Maass.HardSubspace₂
open GaussianFoundations Filter

def ExistsAdmissibleModel (K : Type) [Field K] [NumberField K] (p : ∀ (L : Lin) [World L], Prop) : Prop :=
  ∃ (L : Lin) (_ : World L) (𝓦 : Wide .factorial K L), 𝓦.unit = 1 ∧ (Neutral : Class L).HasSwaps ∧ p L

def ExistsModelWithFlag (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] (T : Letters ι) (D : ℝ) : Prop :=
  ExistsAdmissibleModel K fun L _ => ∃ y : GaussianFoundations.Flag (L.Sub ι), (∀ t, Neutral (y t)) ∧ IsFar T D y

class HasFlags : Prop where
  out : ∃ c > (0 : ℝ), ∀ Z : ℕ, ∀ᶠ j : ℕ in atTop, ∀ (K ι : Type) [Field K] [NumberField K] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (T : Letters (Bits (2 ^ j) × ι)), T.mass ≤ Z → T.Spans → ExistsModelWithFlag K T (c * 2 ^ j)

end Maass.HardSubspace₂
