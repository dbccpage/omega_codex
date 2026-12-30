import Gln.GaussianModel.SteinbergForms.Statement.Algebra
import Gln.GaussianModel.RankTwo.Automorphic.Covers.LocalFactors.HeckeCharacter
import Gln.GaussianModel.Foundations.Zeros.EulerProduct.OrderOne

noncomputable section
namespace SteinbergForms.Analysis
open Filter ComplexConjugate GaussianFoundations.HeckeCharacters₂
open GaussianFoundations.Ideles (Place pnorm)
open GaussianFoundations.Statement (Hecke)
open GaussianFoundations.Zeros.LFun (IsEntireOfOrderOne)
open Automorphic.Local (values)
open SteinbergRankThree.Statement (charAt)

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

def IsMirrored (b : Power F → ℂ) : Prop := ∃ Z Z' : ℂ → ℂ, IsEntireOfOrderOne Z ∧ IsEntireOfOrderOne Z' ∧ Z' ≠ 0 ∧
  (∃ σ : ℝ, ∀ s : ℂ, σ < s.re → Z s = Z' s * Complex.exp (∑' x, b x / (x.2 : ℕ) / (size x : ℂ) ^ s)) ∧
  ∃ ε κ : ℂ, ∀ s, Z s * conj (Z' (1 - conj s)) = Complex.exp (ε + κ * s) * Z' s * conj (Z (1 - conj s))

open Classical in
structure IsStandard (α : Place F → Fin n → ℂ) (S : Finset (Place F)) : Prop where
  entire (χ) : ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ ∃ σ : ℝ, ∀ s : ℂ, σ < s.re →
    HasProd (fun v : {v // v ∉ S} => ∏ i, (1 - charAt v.1 χ * α v i * (pnorm v.1 : ℂ) ^ (-s))⁻¹) (L s)
  pair (θ : Hecke F) : θ.𝔪 = ⊤ → ∀ᶠ p : ℕ in atTop, p.Prime → ∀ j > 0, ∃ ψ ψ' : Hecke F, ψ.Primitive ∧ ψ'.Primitive ∧
    (∃ c ≠ 0, ∀ x ∈ powers F (p ^ j), values ψ x - values ψ' x = c * values θ x) ∧
    IsMirrored fun x => if x.1 ∈ S then 0 else (∑ i, α x.1 i ^ (x.2 : ℕ)) * (values ψ x - values ψ' x)

class HasStandard : Prop where
  out {n : ℕ} {F D : Type} [Field F] [NumberField F] [DivisionRing D] [Algebra F D] (f : Statement.Eigenform n F D) {S} :
    Statement.Admissible n F D → f.IsSteinberg → f.S ⊆ S → (∀ v ∉ S, ∀ i, ‖f.α v i‖ = 1) → IsStandard f.α S

end SteinbergForms.Analysis
