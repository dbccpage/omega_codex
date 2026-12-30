import Gln.GaussianModel.RankTwo.Automorphic.Defs
import Gln.GaussianModel.Foundations.Motives.Conductors.HeckeDedekindZeros

noncomputable section
namespace Automorphic
open NumberField Filter Topology Finset ComplexConjugate MeasureTheory GaussianFoundations.Zeros.LFun GaussianFoundations.Motives.Conductors
open Complex (I exp)
variable {F : Type} [Field F] [NumberField F]

def IsChar {G : Type} [Group G] [TopologicalSpace G] (d : ℕ) (f : G → ℂ) : Prop :=
  ∃ ρ : G →* Matrix (Fin d) (Fin d) ℂ, Continuous ρ ∧ (∀ g, ρ g ∈ Matrix.unitaryGroup (Fin d) ℂ) ∧ ∀ g, (ρ g).trace = f g

structure Completed (a : ℝ → ℂ) (c : ℝ) (poles : Multiset ℝ) (Λ : ℂ → ℂ) : Prop where
  measurable : Measurable a
  entire : Differentiable ℂ Λ
  growth : ∀ δ > (0 : ℝ), ∃ C : ℝ, ∀ s, ‖Λ s‖ ≤ C * Real.exp (‖s‖ ^ (1 + δ))
  riemann (s) : Λ s = 0 → s.re = 1 / 2
  symm : ∃ ε, ‖ε‖ = 1 ∧ ∀ s, Λ s = ε * conj (Λ (1 - conj s))
  eq (s : ℂ) : 1 < s.re → Λ s = (poles.map fun τ : ℝ => (s - τ * I) * (s - τ * I - 1)).prod * exp (logLocalFactorProduct a s + c * s)

def localSum (g : Place F → ℕ → ℂ) (n : ℕ) : ℂ := ∑ v ∈ primes F n, ∑ k ∈ Icc 1 n with pnorm v ^ k = n, Real.log (pnorm v) * g v k

structure LGroup (G : Type) [Group G] [TopologicalSpace G] [MeasurableSpace G] (n : ℕ) where
  pos : G → ℝ
  pos_mul (g h) : pos (g * h) = pos g + pos h
  continuous_pos : Continuous pos
  μ : ℝ → Measure G
  mass (ξ) : μ ξ .univ ≤ n
  scale : (G → ℂ) → ℝ
  poles : (G → ℂ) → Multiset ℝ
  completed {d f} : IsChar d f → ∃ Λ, Completed (fun ξ => ∫ g, f g ∂μ ξ) (scale f) (poles f) Λ
  pole {d f τ} : IsChar (d + 1) f → τ ∈ poles f → IsChar d fun g => f g - exp (τ * pos g * I)
  maximum : ∃ C : ℝ, ∀ (ι : Type) [Fintype ι] (d : ι → ℕ) (f : ι → G → ℂ) (r : ι → ℝ), (∀ i, IsChar (d i) (f i)) → ∑ i, r i * d i = 0 →
    ∀ y ≥ (4 : ℝ), ∑ i, ∑ j, r i * r j * (scale (f i * star (f j)) + (arch k1 (fun ξ => ∫ g, (f i * star (f j)) g ∂μ ξ) y).re) ≤
      C * (∑ i, |r i| * d i) ^ 2 / y

variable (F) in
structure Weil (G : Type) [Group G] [TopologicalSpace G] [MeasurableSpace G] extends LGroup G (Module.finrank ℚ F) where
  Fr : Place F → G
  pos_Fr (v) : pos (Fr v) = Real.log (pnorm v)
  large {d f} : IsChar d f → ∀ᶠ p : ℕ in atTop, p.Prime → ∀ j > 0,
    Real.log p * ∫ g, f g ∂μ (Real.log (p ^ j : ℕ)) = localSum (fun v k => f (Fr v ^ k)) (p ^ j)
  hecke (ψ : Hecke F) : ∃ χ, IsChar 1 χ ∧ ∀ᶠ v in cofinite, χ (Fr v) = ψ.χ v.asIdeal

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] {n : ℕ}

def LGroup.terms (W : LGroup G n) (f : G → ℂ) (ξ : ℝ) : ℂ := ∫ g, f g ∂W.μ ξ

def LGroup.conductor (W : LGroup G n) (f : G → ℂ) (s : ℂ) : ℝ := W.scale f + (arch k1 (W.terms f) s).re

namespace Weil
variable (W : Weil F G)

def Matches (χ : G → ℂ) (ψ : Hecke F) : Prop := IsChar 1 χ ∧ ∀ᶠ v in cofinite, χ (W.Fr v) = ψ.χ v.asIdeal

def Coefficients (f : G → ℂ) (a : Ideal (𝓞 F) → ℂ) : Prop := ∀ᶠ 𝔮 : Place F in cofinite, ∀ χ ψ, W.Matches χ ψ → ψ.Primitive → ψ.𝔪 = 𝔮.asIdeal →
  ∀ s : ℂ, 1 < s.re → HasSum (fun 𝔫 => a 𝔫 * ψ.χ 𝔫 / (𝔫.absNorm : ℂ) ^ s) (exp (LSeries (logCoeff (W.terms (f * χ))) s))

class HasLocal : Prop where
  terms_eq {χ ψ} : W.Matches χ ψ → ∀ᵐ ξ : ℝ ∂volume.restrict (Set.Ioi 0), W.terms χ ξ = (ψ.shifts.map fun κ => exp (-κ * ξ)).sum
  conductor_eq {χ ψ} {s : ℂ} : W.Matches χ ψ → ψ.Primitive → 0 < s.re → W.conductor χ s = Real.log ψ.level / 2 + (logDeriv ψ.gamma s).re
  coefficients {f} {α β : Place F → ℂ} : IsChar 2 f → (∀ v, ∀ k : ℕ, f (W.Fr v ^ k) = α v ^ k + β v ^ k) → ∃ c : Place F → ℕ → ℂ,
    (∀ v, c v 0 = 1) ∧ (∀ v, ∀ k : ℕ, ‖c v k‖ ≤ k + 1) ∧ (∀ᶠ v in cofinite, c v = sym (α v) (β v)) ∧ W.Coefficients f (euler c)

class HasConductors : Prop where
  out {f} {c : Place F → ℕ → ℂ} : IsChar 2 f → (∀ v, c v 0 = 1) → (∀ v, ∀ k : ℕ, ‖c v k‖ ≤ k + 1) → W.Coefficients f (euler c) → RoughTwists (euler c)

end Weil
end Automorphic
