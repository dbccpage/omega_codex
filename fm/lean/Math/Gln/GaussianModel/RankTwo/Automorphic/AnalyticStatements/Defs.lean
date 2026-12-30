import Gln.GaussianModel.RankTwo.Automorphic.Defs

noncomputable section
namespace Automorphic
open NumberField Filter Finset ComplexConjugate
open Complex (I)
variable {F : Type} [Field F] [NumberField F]

open Classical in
def adjoint (f : Eigenform F) (S : Finset (Place F)) : Ideal (𝓞 F) → ℂ :=
  euler fun v => if v ∈ S then sym 0 0 else fun k => ∑ j ∈ range (k + 1), sym (f.α v / f.β v) (f.β v / f.α v) j

def twisted (a : Ideal (𝓞 F) → ℂ) (ψ : Hecke F) (s : ℂ) : ℂ := ∑' 𝔫, a 𝔫 * ψ.χ 𝔫 / (𝔫.absNorm : ℂ) ^ s

def drift (ψ : Hecke F) : ℝ := (∑ v, ψ.t v) / Module.finrank ℚ F

open Classical in
def archSize (ψ : Hecke F) (t : ℝ) : ℝ := ∏ v : InfinitePlace F, (2 + |t - ψ.t v / v.mult| + if v.IsReal then 0 else |(ψ.n v : ℝ)|) ^ v.mult

structure Cubic (a : Ideal (𝓞 F) → ℂ) where
  Λ : Hecke F → ℂ → ℂ
  holomorphic {ψ} : Known.IsPrimitive ψ → DifferentiableOn ℂ (Λ ψ) {s | 0 < s.re}
  eq {ψ} {s : ℂ} : Known.IsPrimitive ψ → 1 < s.re → Λ ψ s = (s - drift ψ * I - 1) * (s - drift ψ * I - 1 / 2) ^ 2 * twisted a ψ s
  quadratic {ψ} : Known.IsPrimitive ψ → Λ ψ (1 + drift ψ * I) ≠ 0 → ∀ 𝔫, ψ.χ 𝔫 ≠ 0 → ψ.χ 𝔫 ^ 2 = (𝔫.absNorm : ℂ) ^ (2 * drift ψ * I)
  convexity : ∀ ε > (0 : ℝ), ∃ C, ∀ ψ, Known.IsPrimitive ψ → ∀ s : ℂ, s.re ∈ Set.Icc ε 2 →
    ‖Λ ψ s‖ ≤ C * (1 + |s.im - drift ψ|) ^ 3 * (ψ.𝔪.absNorm * archSize ψ s.im) ^ (3 / 2 * max (1 - s.re) 0 + ε)
  second : ∀ ε > (0 : ℝ), ∃ (C : ℝ) (N : ℕ), ∀ ψ, Known.IsPrimitive ψ → ∀ Z ≥ (ψ.𝔪.absNorm : ℝ) ^ (3 / 2 + ε),
    ∫ t : ℝ in -1..1, ‖Λ ψ (1 / 2 + t * I)‖ ^ 2 ≤ C * archSize ψ 0 ^ N *
      (1 + ∫ t : ℝ, ‖∑ 𝔫 ∈ ideals F Z, a 𝔫 * ψ.χ 𝔫 / (𝔫.absNorm : ℂ) ^ (1 / 2 + t * I)‖ ^ 2 * Real.exp (-t ^ 2))

class HasUnitarity : Prop where
  out {F : Type} [Field F] [NumberField F] (f : Eigenform F) (v : Place F) : ¬v.asIdeal ∣ f.level → conj (f.α v + f.β v) = (f.α v)⁻¹ + (f.β v)⁻¹

class HasStandard : Prop where
  entire {F : Type} [Field F] [NumberField F] (f : Eigenform F) : ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ ∀ s : ℂ, 1 < s.re → f.HasProduct 1 s (L s)
  pure {F : Type} [Field F] [NumberField F] (f : Eigenform F) : ∃ ψ : Hecke F, (∀ v : Place F, v.asIdeal ∣ f.level → ψ.χ v.asIdeal = 0) ∧
    SmoothTwists (euler fun v => sym (f.α v * ψ.χ v.asIdeal) (f.β v * ψ.χ v.asIdeal))

class HasSaving : Prop where
  second {F : Type} [Field F] [NumberField F] (f : Eigenform F) {S} : (∀ v ∉ S, ¬v.asIdeal ∣ f.level) → Moment (coeff f S) 2
  generic {F : Type} [Field F] [NumberField F] (f : Eigenform F) : ∃ θ < (1 / 2 : ℝ), ∀ v : Place F, ¬v.asIdeal ∣ f.level →
    ‖f.α v‖ ≤ (pnorm v : ℝ) ^ θ ∧ ‖f.β v‖ ≤ (pnorm v : ℝ) ^ θ

class HasNoPoles : Prop where
  out {F : Type} [Field F] [NumberField F] (f : Eigenform F) : ∀ᶠ S in atTop, ∀ (ψ : Hecke F) (L : ℂ → ℂ), MeromorphicOn L .univ →
    (∀ s : ℂ, 3 < s.re → L s = twisted (adjoint f S) ψ s) → ∀ s : ℂ, s.re = 1 / 2 → 0 ≤ meromorphicOrderAt (fun s => (s - drift ψ * I - 1 / 2) ^ 2 * L s) s

class HasCubic : Prop where
  out {F : Type} [Field F] [NumberField F] (f : Eigenform F) : ∀ᶠ S in atTop, Nonempty (Cubic (adjoint f S))

class HasFourth : Prop where
  moment {F : Type} [Field F] [NumberField F] (f : Eigenform F) : ∀ᶠ S in atTop, Moment (coeff f S) 4
  primes {F : Type} [Field F] [NumberField F] (f : Eigenform F) : ∃ C, ∀ s ∈ Set.Ioc (1 : ℝ) 2, ∀ P : Finset (Place F),
    ∑ v ∈ P, ‖f.α v + f.β v‖ ^ 4 / (pnorm v : ℝ) ^ s ≤ C * (1 - Real.log (s - 1))

end Automorphic
