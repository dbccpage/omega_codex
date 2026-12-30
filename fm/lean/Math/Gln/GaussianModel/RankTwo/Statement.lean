import Mathlib

noncomputable section
namespace RankTwoForms.Statement
open NumberField IsDedekindDomain MeasureTheory Matrix.GeneralLinearGroup
open scoped AdeleRing
variable {F : Type} [Field F] [NumberField F]

open Classical in
def adeleAt (v : HeightOneSpectrum (𝓞 F)) (x : v.adicCompletion F) : 𝔸[F] :=
  (0, RestrictedProduct.single (fun w : HeightOneSpectrum (𝓞 F) => w.adicCompletionIntegers F) v x)

def InCompletion (𝔫 : Ideal (𝓞 F)) (x : 𝔸[F]) : Prop := x.1 = 0 ∧ ∀ v, ∃ a ∈ 𝔫, Valued.v (x.2 v) ≤ v.intValuation a

def diagonalGL {R : Type} [CommRing R] (a d : Rˣ) : GL (Fin 2) R :=
  ⟨!![a.1, 0; 0, d.1], !![a⁻¹.1, 0; 0, d⁻¹.1], by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩

variable (F) in
structure Eigenform where
  φ : GL (Fin 2) 𝔸[F] → ℂ
  ne_zero : φ ≠ 0
  continuous : Continuous φ
  bounded : ∃ C, ∀ g, ‖φ g‖ ≤ C
  left (γ : GL (Fin 2) F) (g) : φ (map (algebraMap F 𝔸[F]) γ * g) = φ g
  ω : 𝔸[F]ˣ →ₜ* Circle
  central (z g) : φ (diagonalGL z z * g) = ω z * φ g
  level : Ideal (𝓞 F)
  level_ne_bot : level ≠ ⊥
  right (g k : GL (Fin 2) 𝔸[F]) : (∀ i j, InCompletion level ((k.1 - 1) i j) ∧ InCompletion level ((k⁻¹.1 - 1) i j)) → φ (g * k) = φ g
  cuspidal [MeasurableSpace (𝔸[F] ⧸ AdeleRing.principalSubgroup (𝓞 F) F)] [BorelSpace (𝔸[F] ⧸ AdeleRing.principalSubgroup (𝓞 F) F)]
    (μ : Measure (𝔸[F] ⧸ AdeleRing.principalSubgroup (𝓞 F) F)) [μ.IsAddHaarMeasure] (g) : ∫ x, φ (upperRightHom x.out * g) ∂μ = 0
  (α β : HeightOneSpectrum (𝓞 F) → ℂ)
  hecke (v : HeightOneSpectrum (𝓞 F)) (ϖ : (v.adicCompletion F)ˣ) : ¬v.asIdeal ∣ level → Valued.v ϖ.1 = WithZero.exp (-1 : ℤ) → ∀ g,
    ∑ᶠ b : 𝓞 F ⧸ v.asIdeal, φ (g * upperRightHom (adeleAt v (algebraMap (𝓞 F) _ b.out)) * diagonalGL (IdeleGroup.ofAdicCompletion (𝓞 F) F v ϖ) 1) +
      φ (g * diagonalGL 1 (IdeleGroup.ofAdicCompletion (𝓞 F) F v ϖ)) = √(v.asIdeal.absNorm : ℝ) * (α v + β v) * φ g
  det (v : HeightOneSpectrum (𝓞 F)) (ϖ : (v.adicCompletion F)ˣ) : ¬v.asIdeal ∣ level → Valued.v ϖ.1 = WithZero.exp (-1 : ℤ) →
    α v * β v = ω (IdeleGroup.ofAdicCompletion (𝓞 F) F v ϖ)

def eulerFactor (m : ℕ) (v : HeightOneSpectrum (𝓞 F)) (α β s : ℂ) : ℂ :=
  ∏ i ∈ Finset.range (m + 1), (1 - α ^ i * β ^ (m - i) * (v.asIdeal.absNorm : ℂ) ^ (-s))⁻¹

namespace Eigenform
variable (f : Eigenform F)

def HasProduct (m : ℕ) (s z : ℂ) : Prop :=
  HasProd (fun v : {v : HeightOneSpectrum (𝓞 F) // ¬v.asIdeal ∣ f.level} => eulerFactor m v.1 (f.α v) (f.β v) s) z

def Riemann : Prop := ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ (∀ s : ℂ, 1 < s.re → f.HasProduct 1 s (L s)) ∧
  ∀ s : ℂ, 0 < s.re → L s = 0 → s.re = 1 / 2

def Ramanujan : Prop := ∀ v : HeightOneSpectrum (𝓞 F), ¬v.asIdeal ∣ f.level → ‖f.α v‖ = 1 ∧ ‖f.β v‖ = 1

def Powers : Prop := ∀ m, ∃ (L : ℂ → ℂ) (poles : Multiset ℝ), DifferentiableOn ℂ L {s | 0 < s.re} ∧
  (∀ s : ℂ, 1 < s.re → f.HasProduct m s (L s / (poles.map fun τ : ℝ => s - (1 + τ * Complex.I)).prod)) ∧
    ∀ s : ℂ, 0 < s.re → L s = 0 → s.re = 1 / 2

end Eigenform

def Claims : Prop := ∀ (F : Type) [Field F] [NumberField F] (f : Eigenform F), f.Riemann ∧ f.Ramanujan ∧ f.Powers

end RankTwoForms.Statement
