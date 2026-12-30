import Gln.GaussianModel.SteinbergForms.TrueCovers.Statement
import Gln.GaussianModel.LanglandsGroup.PrimeLabels.Defs
import Gln.GaussianModel.LanglandsGroup.Models.Defs

namespace SteinbergForms.Statement
open NumberField IsDedekindDomain Filter GaussianFoundations LanglandsGroupTheory

def IsIrreducibleCover {F : Type} [Field F] [NumberField F] (α : HeightOneSpectrum (𝓞 F) → Multiset ℂ) : Prop :=
  ∀ (L : Lin) [World L] [Integers.Large L] (Θ : Integers.Theta L) (Z : Flow) (N : Integers.Cover Θ Z), Equipped L → IsAbsolute N →
    Nonempty (Labels N F) ∧ ∀ Λ : Labels N F, ∃ (n : ℕ) (ρ : Λ.group →ₜ* Matrix.unitaryGroup (Fin n) ℂ),
      (∀ᶠ v in cofinite, (∃ u, Λ.IsFrob v u) ∧ ∀ u, Λ.IsFrob v u → (ρ u).1.charpoly.roots = α v) ∧
      ∀ k : ℕ, 0 < k → ∀ M, (∀ g, Commute M (ρ (g ^ k)).1) → ∃ c : ℂ, M = c • 1

def TrueCovers : Prop := ∀ (F : Type) [Field F] [NumberField F] (α : HeightOneSpectrum (𝓞 F) → Multiset ℂ), OnAlgebra α → IsIrreducibleCover α

def TrueRationalCovers : Prop := Transfer → ∀ α, OnMatrices α → IsIrreducibleCover α

end SteinbergForms.Statement
