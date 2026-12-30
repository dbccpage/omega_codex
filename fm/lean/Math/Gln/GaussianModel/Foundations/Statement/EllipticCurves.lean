import Mathlib

noncomputable section
namespace GaussianFoundations.EllipticCurves
open NumberField IsDedekindDomain WeierstrassCurve Polynomial Filter Topology Real MeasureTheory ComplexConjugate
open Complex (I)

section
variable {K : Type*} [Field K] [NumberField K] (E : WeierstrassCurve K) (𝔭 : HeightOneSpectrum (𝓞 K))

abbrev minimalAt := (E⁄(𝔭.adicCompletion K)).minimal (𝔭.adicCompletionIntegers K)

def IsGood : Prop := (minimalAt E 𝔭).HasGoodReduction (𝔭.adicCompletionIntegers K)

def trace : ℤ := 𝔭.asIdeal.absNorm + 1 - Nat.card ((minimalAt E 𝔭).reduction (𝔭.adicCompletionIntegers K)).toAffine.Point

def angle : ℝ := arccos (trace E 𝔭 / (2 * √𝔭.asIdeal.absNorm))

def IsModel (W : WeierstrassCurve (𝓞 K)) : Prop := W.Δ ∉ 𝔭.asIdeal ∧ ∃ c : VariableChange K, W⁄K = c • E

def factorAtInfinity (a : ℝ → ℂ) (s : ℂ) : ℂ :=
  .exp (∫ ξ in Set.Ioi (0 : ℝ), a ξ * ((s - 1) * Complex.exp (-ξ) + (Complex.exp (-s * ξ) - Complex.exp (-ξ)) / ξ) / (1 - Complex.exp (-2 * ξ)))

def factorAt (a : ℝ → ℂ) (p : ℕ) (s : ℂ) : ℂ := .exp (∑' j : ℕ+, a ((j : ℕ) * Real.log p) / (j : ℕ) * (p : ℂ) ^ (-((j : ℕ) : ℂ) * s))

def factorsOver (f : HeightOneSpectrum (𝓞 K) → ℂ → ℂ) (p : ℕ) (s : ℂ) : ℂ := ∏ᶠ (𝔭 : HeightOneSpectrum (𝓞 K)) (_ : (p : 𝓞 K) ∈ 𝔭.asIdeal), f 𝔭 s

structure IsLFunction (f : HeightOneSpectrum (𝓞 K) → ℂ → ℂ) (d r : ℕ) (F : ℂ → ℂ) : Prop where
  hasProd (s : ℂ) : 1 < s.re → HasProd (f · s) (F s / (s - 1) ^ r)
  holomorphic : DifferentiableOn ℂ F {s | 0 < s.re}
  riemann (s : ℂ) : 0 < s.re → F s = 0 → s.re = 1 / 2
  count : ∃ C, ∀ (t : ℝ) (s : Finset ℝ), (∀ γ ∈ s, |γ - t| ≤ 1) → ∑ γ ∈ s, (analyticOrderNatAt F (1 / 2 + γ * I) : ℝ) ≤ C * log (2 + |t|)
  completed : ∃ (a : ℝ → ℂ) (N : ℕ) (Q : ℝ) (ε : ℂ) (Λ : ℂ → ℂ), Measurable a ∧ (∀ ξ, ‖a ξ‖ ≤ Module.finrank ℚ K * d) ∧ 0 < Q ∧ ‖ε‖ = 1 ∧
    (∀ s : ℂ, 0 < s.re → (∀ p ≥ N, p.Prime → factorAt a p s = factorsOver f p s) ∧
      Λ s = s ^ r * Q ^ s * factorAtInfinity a s * (∏ p ∈ N.primesBelow, factorAt a p s / factorsOver f p s) * F s) ∧
    Differentiable ℂ Λ ∧ (∀ δ > (0 : ℝ), ∃ C : ℝ, ∀ s, ‖Λ s‖ ≤ C * exp (‖s‖ ^ (1 + δ))) ∧ ∀ s, Λ s = ε * conj (Λ (1 - conj s))

abbrev factor : ℤ[X] := (E⁄(𝔭.adicCompletion K)).localPolynomial (𝔭.adicCompletionIntegers K)

open Classical in
def symmetricFactor (n : ℕ) (s : ℂ) : ℂ :=
  if IsGood E 𝔭 then (∏ j ∈ .range (n + 1), (1 - Complex.exp ((n - 2 * j) * angle E 𝔭 * I) * (𝔭.asIdeal.absNorm : ℂ) ^ (-s)))⁻¹ else 1

structure HasLaw (μ : Measure ℝ) : Prop where
  functions (f : ℝ → ℝ) : Continuous f → Tendsto (fun x : ℕ => (∑ᶠ 𝔭 ∈ {𝔭 | 𝔭.asIdeal.absNorm ≤ x ∧ IsGood E 𝔭}, f (angle E 𝔭)) /
    {𝔭 | 𝔭.asIdeal.absNorm ≤ x ∧ IsGood E 𝔭}.ncard) atTop (𝓝 (∫ θ, f θ ∂μ))
  sets (s : Set ℝ) : μ (frontier s) = 0 → Tendsto (fun x : ℕ => ({𝔭 | 𝔭.asIdeal.absNorm ≤ x ∧ IsGood E 𝔭 ∧ angle E 𝔭 ∈ s}.ncard /
    {𝔭 | 𝔭.asIdeal.absNorm ≤ x ∧ IsGood E 𝔭}.ncard : ℝ)) atTop (𝓝 (μ.real s))

end

def uniform : Measure ℝ := ENNReal.ofReal π⁻¹ • volume.restrict (.Icc 0 π)

def semicircle : Measure ℝ := uniform.withDensity fun θ => .ofReal (2 * sin θ ^ 2)

def mixed : Measure ℝ := (2⁻¹ : ENNReal) • (uniform + .dirac (π / 2))

variable {K : Type*} [Field K] [NumberField K] (E : WeierstrassCurve K)

structure HasType (μ : Measure ℝ) (d : ℕ) : Prop where
  law : HasLaw E μ
  powers (n : ℕ) : ∃ F, IsLFunction (symmetricFactor E · n) (n + 1) (if d ∣ n then 1 else 0) F

def HasTwoFields : Prop := ∃ 𝔭 𝔮, IsGood E 𝔭 ∧ IsGood E 𝔮 ∧ trace E 𝔭 ≠ 0 ∧ trace E 𝔮 ≠ 0 ∧
  ¬IsSquare ((trace E 𝔭 ^ 2 - 4 * 𝔭.asIdeal.absNorm) * (trace E 𝔮 ^ 2 - 4 * 𝔮.asIdeal.absNorm))

structure Holds : Prop where
  good : ∀ᶠ 𝔭 in cofinite, IsGood E 𝔭
  good_iff {𝔭} : IsGood E 𝔭 ↔ ∃ W, IsModel E 𝔭 W
  solutions {𝔭 W} : IsModel E 𝔭 W →
    Nat.card {P : _ × _ // (W⁄(𝓞 K ⧸ 𝔭.asIdeal)).toAffine.Equation P.1 P.2} = 𝔭.asIdeal.absNorm - trace E 𝔭
  factor_eq {𝔭} : IsGood E 𝔭 → factor E 𝔭 = 1 - C (trace E 𝔭) * X + C (𝔭.asIdeal.absNorm : ℤ) * X ^ 2
  hasse {𝔭} : IsGood E 𝔭 → trace E 𝔭 ^ 2 ≤ 4 * 𝔭.asIdeal.absNorm ∧ trace E 𝔭 = 2 * √𝔭.asIdeal.absNorm * cos (angle E 𝔭)
  riemann : ∃ L : ℂ → ℂ, (∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable ((↑) ∘ E.LFunction) s ∧ L s = E.LSeries s) ∧
    DifferentiableOn ℂ L {s | 1 / 2 < s.re} ∧ (∀ s : ℂ, 1 / 2 < s.re → L s = 0 → s.re = 1) ∧
    IsLFunction (fun 𝔭 s => (aeval ((𝔭.asIdeal.absNorm : ℂ) ^ (-(s + 1 / 2))) (factor E 𝔭))⁻¹) 2 0 fun s => L (s + 1 / 2)
  satoTate : HasType E semicircle 0 ∨ HasType E uniform 2 ∨ HasType E mixed 4
  generic : HasTwoFields E → HasType E semicircle 0

def Theorems.{u} : Prop := ∀ (K : Type u) [Field K] [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic], Holds E

structure FirstExample : Prop where
  curve : let E : WeierstrassCurve ℚ := ⟨0, 0, 0, 1, 1⟩; E.IsElliptic ∧ HasTwoFields E
  angles : ∃ α : ℕ → ℝ, (∀ p : ℕ, p.Prime → α p ∈ Set.Icc 0 π ∧
      Nat.card {P : ZMod p × ZMod p // P.2 ^ 2 = P.1 ^ 3 + P.1 + 1} = p - 2 * √p * cos (α p)) ∧
    ∀ a b, 0 ≤ a → a ≤ b → b ≤ π → Tendsto (fun x : ℕ => ({p | p ≤ x ∧ p.Prime ∧ α p ∈ Set.Icc a b}.ncard / {p | p ≤ x ∧ p.Prime}.ncard : ℝ))
      atTop (𝓝 (2 / π * ∫ θ in a..b, sin θ ^ 2))
  haar [MeasurableSpace (Matrix.specialUnitaryGroup (Fin 2) ℂ)] [BorelSpace (Matrix.specialUnitaryGroup (Fin 2) ℂ)] :
    ∃ ν : Measure (Matrix.specialUnitaryGroup (Fin 2) ℂ), ν.IsHaarMeasure ∧ ν.map (fun g => arccos (g.1.trace.re / 2)) = semicircle

end GaussianFoundations.EllipticCurves
