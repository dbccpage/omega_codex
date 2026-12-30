import Gln.GaussianModel.SteinbergForms.Statement
import Gln.GaussianModel.LanglandsGroup.PrimeLabels.Defs
import Gln.GaussianModel.LanglandsGroup.Models.Defs

namespace SteinbergForms.Statement
open NumberField IsDedekindDomain Filter GaussianFoundations LanglandsGroupTheory

def IsVirtual {L : Lin} [World L] (Θ : Integers.Theta L) {F : Type} [Field F] [NumberField F] (α : HeightOneSpectrum (𝓞 F) → Multiset ℂ) : Prop :=
  ∃ (k : ℕ) (c : Fin k → ℝ) (β : Fin k → HeightOneSpectrum (𝓞 F) → Multiset ℂ), (∀ i, Represents Θ (β i)) ∧
    ∀ᶠ v in cofinite, ∀ z, (α v).count z = ∑ i, c i * (β i v).count z

def VirtualCovers : Prop := ∀ (L : Lin) [World L] [Integers.Large L] (Θ : Integers.Theta L), Equipped L →
  ∀ (F : Type) [Field F] [NumberField F] (α : HeightOneSpectrum (𝓞 F) → Multiset ℂ), IsTensor α → IsVirtual Θ α

end SteinbergForms.Statement
