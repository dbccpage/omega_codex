import Gln.GaussianModel.SteinbergRankThree.Statement
import Gln.GaussianModel.RankTwo.Statement
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Statement.Main

namespace SteinbergRankThree.Full.Statement

open NumberField Filter ComplexConjugate AutomorphicGLn.Statement SteinbergRankThree.Statement

variable {K : Type} [Field K] [NumberField K]

def IsCharacter (χ : Place K → ℂ) : Prop := ∃ ξ : IdeleClassGroup (𝓞 K) K →ₜ* Circle, ∀ᶠ v : Place K in cofinite,
  ∀ ϖ : (v.adicCompletion K)ˣ, Valued.v ϖ.1 = WithZero.exp (-1 : ℤ) → χ v = ξ (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v ϖ)

structure RankThreeCuspFormHypotheses (Q : RationalCuspForms) (π : Q.Form) : Prop where
  twist (χ : Place ℚ → ℂ) : IsCharacter χ → ∃ π', ∀ᶠ p in cofinite, Q.α π' (ResidueFieldSize p) = (Q.α π (ResidueFieldSize p)).map (χ p * ·)
  bound : ∀ᶠ p : Place ℚ in cofinite, ∀ z ∈ Q.α π (ResidueFieldSize p), ‖z‖ ≤ (ResidueFieldSize p : ℝ) ^ (1 / 2 - 1 / (3 ^ 2 + 1) : ℝ)
  induced (χ : Place ℚ → ℂ) : IsCharacter χ → (∃ᶠ p in cofinite, χ p ≠ 1) →
    (∀ᶠ p in cofinite, χ p ^ 3 = 1 ∧ (Q.α π (ResidueFieldSize p)).map (χ p * ·) = Q.α π (ResidueFieldSize p)) →
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (ψ : Place K → ℂ), IsCharacter ψ ∧ ∀ᶠ p : Place ℚ in cofinite, ∀ s : ℂ,
      ((Q.α π (ResidueFieldSize p)).map fun z => 1 - z * (ResidueFieldSize p : ℂ) ^ (-s)).prod = ∏ᶠ (v : Place K) (_ : below v = ResidueFieldSize p), (1 - ψ v * (ResidueFieldSize v : ℂ) ^ (-s))
  adjoint : (∀ᶠ p : Place ℚ in cofinite, (Q.α π (ResidueFieldSize p)).map conj = Q.α π (ResidueFieldSize p)) →
    ∃ (g : RankTwoForms.Statement.Eigenform ℚ) (ν : Place ℚ → ℂ), IsCharacter ν ∧
      ∀ᶠ p in cofinite, Q.α π (ResidueFieldSize p) = ({g.α p / g.β p, 1, g.β p / g.α p} : Multiset ℂ).map (ν p * ·)

def IsBaseChange (α : ℕ → Multiset ℂ) (β : Place K → Fin 3 → ℂ) : Prop :=
  ∀ᶠ v in cofinite, ∀ p n : ℕ, p.Prime → ResidueFieldSize v = p ^ n → (α p).map (· ^ n) = {β v 0, β v 1, β v 2}

def Riemann (Q : RationalCuspForms) (π : Q.Form) : Prop := ∀ s, 0 < meromorphicOrderAt (Q.Λ π) s → s.re = 1 / 2

def Ramanujan (Q : RationalCuspForms) (π : Q.Form) : Prop := ∀ p : ℕ, p.Prime → ∀ z ∈ Q.α π p, ‖z‖ ≤ 1

def Claims : Prop := ∀ (Q : RationalCuspForms) (F : AllForms), AllSatisfyClassicalTheorems Q F → (∀ π, Q.rank π = 3 → RankThreeCuspFormHypotheses Q π) →
  ∀ (E D : Type) [Field E] [NumberField E] [IsTotallyReal E] [IsGalois ℚ E] [DivisionRing D] [Algebra E D] [Algebra.IsCentral E D],
    Module.finrank ℚ E = 3 → Module.finrank E D = 9 → ∀ (f : Eigenform E D) (v), IsRational v → f.Steinberg v →
      ∀ π (χ : ℕ → ℂ), IsCharacter (fun p : Place ℚ => χ (ResidueFieldSize p)) → IsBaseChange (fun p => (Q.α π p).map (χ p * ·)) f.α →
        Riemann Q π ∧ Ramanujan Q π

end SteinbergRankThree.Full.Statement
