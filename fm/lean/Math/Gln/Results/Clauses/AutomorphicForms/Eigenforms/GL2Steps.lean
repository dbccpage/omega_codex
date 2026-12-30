import Gln.Results.Clauses.AutomorphicForms.Eigenforms.Statement
import Gln.GaussianModel.FiniteCovers.Statement.UnramifiedPrimes

set_option autoImplicit false

open NumberField

namespace MainClauses.ArithmeticGeometry.Eigen
open CharactersWithLocalConditions (Fld)
open RamanujanSelberg (G GK Pl IsAdelicModelComparison IsCuspForm Sat)
open GeneralLinearForms.MainStatements₂ (FiniteLevel)
open GeneralLinearForms.MainStatements₂.Spectrum (IsSmooth)

def St_level : Prop := ∀ (k : Type) [Field k] [NumberField k], (∀ f : RankTwoForms.Statement.Eigenform k, FiniteLevel (n := 2) f.φ) ∧
  ∀ (φ : G k 2 → ℂ) (S : Finset (Pl k)) (a : Pl k → Multiset ℂ), IsCuspForm φ → FiniteLevel φ → (∀ v ∉ S, Sat v φ (a v)) →
    ∃ f : RankTwoForms.Statement.Eigenform k, f.φ = φ ∧ (∀ v : Pl k, v.asIdeal ∣ f.level ↔ v ∈ S) ∧ ∀ v ∉ S, FiniteCoverTheory.Statement.satake f v = a v
def St_exponents : Prop := ∀ (k : Type) [Field k] [NumberField k] (φ : G k 2 → ℂ) (τ : k →+* ℂ) (s t : ℂ), IsSmooth φ →
  (FiniteCoverTheory.Statement.HasExponents φ τ s t ↔ RamanujanSelberg.HasInfinitesimalCharacter τ φ {s, t})
def St_smooth : Prop := GeneralLinearForms.MainStatements₂.Spectrum.Free → ∀ (k : Fld) [NumberField k] (n : ℕ) (σ : AutomorphicRepresentationsGL.Cusp k (Fin n)) (e : G k n ≃ₜ* GK k n), GeneralLinearForms.MainStatements₂.Foundations k → 0 < n → σ.Unitary → IsAdelicModelComparison e →
  ∀ ψ ∈ σ.fin, IsSmooth fun g => ψ (e g)

end MainClauses.ArithmeticGeometry.Eigen
