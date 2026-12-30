import Gln.GaussianModel.RankTwo.Automorphic.RankinSelbergStatement
import Gln.GaussianModel.Foundations.Ideles.Defs

noncomputable section
namespace Automorphic
open NumberField Filter Topology Finset ComplexConjugate RankTwoForms.Statement
open Complex (I)
export GaussianFoundations.Ideles (Place pnorm)
export GaussianFoundations.Statement (Hecke)
export RankTwoForms.Statement (Eigenform)
variable (F : Type) [Field F] [NumberField F]

def ideals (X : ℝ) : Finset (Ideal (𝓞 F)) := {𝔫 ∈ (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 F) ⌊X⌋₊).toFinset | 𝔫.absNorm ≠ 0}

def primes (X : ℝ) : Finset (Place F) := (ideals F X).preimage (·.asIdeal) IsDedekindDomain.HeightOneSpectrum.asIdeal_injective.injOn

def moduli (Q : ℝ) : Finset (Place F) := {v ∈ primes F (2 * Q) | (pnorm v).Prime ∧ Q ≤ pnorm v}

variable {F}

theorem mem_ideals {X : ℝ} {𝔫} : 𝔫 ∈ ideals F X ↔ 𝔫 ≠ ⊥ ∧ (𝔫.absNorm : ℝ) ≤ X := by
  simp only [ideals, mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, ne_eq, ← Ideal.absNorm_eq_zero_iff]
  rw [and_comm]; exact and_congr_right Nat.le_floor_iff'

theorem mem_primes {X : ℝ} {v} : v ∈ primes F X ↔ (pnorm v : ℝ) ≤ X := by simp [primes, mem_ideals, v.ne_bot]

theorem mem_moduli {Q : ℝ} {v} : v ∈ moduli F Q ↔ (pnorm v).Prime ∧ Q ≤ pnorm v ∧ pnorm v ≤ 2 * Q := by
  simp only [moduli, mem_filter, mem_primes]; tauto

def euler (c : Place F → ℕ → ℂ) (𝔫 : Ideal (𝓞 F)) : ℂ := ∏ᶠ v, c v (multiplicity v.asIdeal 𝔫)

def sym (α β : ℂ) (k : ℕ) : ℂ := ∑ i ∈ range (k + 1), α ^ i * β ^ (k - i)

open Classical in
def coeff (f : Eigenform F) (S : Finset (Place F)) : Ideal (𝓞 F) → ℂ := euler fun v => if v ∈ S then sym 0 0 else sym (f.α v) (f.β v)

open Classical ContDiff in
def WiltonBound (b : Ideal (𝓞 F) → ℂ) : Prop := ∀ 𝔞 : Ideal (𝓞 F), 𝔞 ≠ ⊥ → ∀ W : mixedEmbedding.mixedSpace F → ℂ, ContDiff ℝ ∞ W →
  HasCompactSupport W → (∀ x ∈ tsupport W, mixedEmbedding.norm x ≠ 0) → ∃ C, ∀ y ≥ (1 : ℝ), ∀ θ : AddChar (𝓞 F) Circle,
    ‖∑ᶠ (μ : 𝓞 F) (𝔪 : Ideal (𝓞 F)) (_ : 𝔞 * 𝔪 = .span {μ}), b 𝔪 / √(𝔪.absNorm : ℝ) * W (y⁻¹ • mixedEmbedding F μ) * θ μ‖ ≤ C

structure Admissible (𝔮 : Place F) (B : ℝ) (ψ : Hecke F) : Prop where
  modulus : ψ.𝔪 = 𝔮.asIdeal
  odd : ψ.n Units.dirichletUnitTheorem.w₀ = 1
  even (v) : v ≠ Units.dirichletUnitTheorem.w₀ → ψ.n v = 0
  le (v) : |ψ.t v| ≤ B

structure Family (𝔮 : Place F) (B : ℝ) where
  ι : Type
  [fintype : Fintype ι]
  ψ : ι → Hecke F
  w : ι → ℝ
  nonneg (i) : 0 ≤ w i
  admissible (i) : Admissible 𝔮 B (ψ i)
  sieve {Z : ℝ} (c : Ideal (𝓞 F) → ℂ) : Z ^ 2 ≤ pnorm 𝔮 →
    ∑ i, w i * ‖∑ 𝔫 ∈ ideals F Z, c 𝔫 * (ψ i).χ 𝔫‖ ^ 2 ≤ 2 * ∑ 𝔫 ∈ ideals F Z, ‖c 𝔫‖ ^ 2
  orthogonal {Z : ℝ} {𝔪 𝔫} : Z ^ 2 ≤ pnorm 𝔮 → 𝔪 ∈ ideals F Z → 𝔫 ∈ ideals F Z → 𝔪 ≠ 𝔫 →
    ‖∑ i, w i * ((ψ i).χ 𝔪 * conj ((ψ i).χ 𝔫))‖ ≤ (pnorm 𝔮 : ℝ)⁻¹

attribute [instance] Family.fintype

def bump (x : ℝ) : ℝ := expNegInvGlue (1 - x ^ 2)

def term (a : Ideal (𝓞 F) → ℂ) (B T x : ℝ) (𝔫 : Ideal (𝓞 F)) : ℂ :=
  a 𝔫 / √(𝔫.absNorm : ℝ) * Complex.exp ((-T * Real.log 𝔫.absNorm : ℝ) * I) * bump (B * (x - Real.log 𝔫.absNorm))

def twistedIdealSum (a : Ideal (𝓞 F) → ℂ) (B T : ℝ) (ψ : Hecke F) (x : ℝ) : ℂ := ∑ 𝔫 ∈ ideals F (Real.exp (x + 1)), term a B T x 𝔫 * ψ.χ 𝔫

def Reflects (a : Ideal (𝓞 F) → ℂ) (𝔮 : Place F) (B T : ℝ) (k : ℕ) : Prop := ∃ κ, |κ - 2 * Real.log (pnorm 𝔮)| ≤ k ^ 2 * Real.log B ∧
  ∀ X : Family 𝔮 B, ∃ ε : X.ι → ℂ, (∀ i, ‖ε i‖ ≤ 1) ∧ ∀ x, |x - 2 * Real.log (pnorm 𝔮)| ≤ 4 * k ^ 2 * Real.log B →
    ∑ i, X.w i * ‖twistedIdealSum a B T (X.ψ i) x - ε i * conj (twistedIdealSum a B T (X.ψ i) (κ - x))‖ ^ 2 ≤ (B ^ 8)⁻¹

def RoughTwists (a : Ideal (𝓞 F) → ℂ) : Prop := ∀ᶠ k : ℕ in atTop, ∀ᶠ l : ℕ in atTop, ∀ᶠ B : ℝ in atTop, ∃ T ∈ Set.Icc (B ^ k) (2 * B ^ k),
  ∃ bad : Finset (Place F), #bad ≤ B ^ k ∧ ∀ 𝔮 ∈ moduli F (B ^ l), 𝔮 ∉ bad → Reflects a 𝔮 B T k

def SmoothTwists (b : Ideal (𝓞 F) → ℂ) : Prop := ∀ᶠ k : ℕ in atTop, ∀ᶠ l : ℕ in atTop, ∀ᶠ B : ℝ in atTop, ∀ T ∈ Set.Icc (B ^ k) (2 * B ^ k),
  ∀ 𝔮 ∈ moduli F (B ^ l), Reflects b 𝔮 B T k

def Diagonal (b : Ideal (𝓞 F) → ℂ) : Prop := ∀ᶠ k : ℕ in atTop, ∀ᶠ l : ℕ in atTop, ∀ R : ℝ, ∀ᶠ B : ℝ in atTop, ∃ X : ∀ 𝔮 : Place F, Family 𝔮 B,
  ∀ T ∈ Set.Icc (B ^ k) (2 * B ^ k), ∀ x ∈ Set.Icc (l * Real.log B) ((2 * l - k ^ 2) * Real.log B), ∀ 𝔯 ∈ ideals F R, ∀ c : Ideal (𝓞 F) → ℂ,
    ∑ 𝔮 ∈ moduli F (B ^ l), ‖∑ i, (X 𝔮).w i * (∑ 𝔫 ∈ ideals F (𝔯.absNorm * Real.exp (x + 1)), term c B T (x + Real.log 𝔯.absNorm) 𝔫 *
      ((X 𝔮).ψ i).χ 𝔫) * conj (((X 𝔮).ψ i).χ 𝔯 * twistedIdealSum b B T ((X 𝔮).ψ i) x) -
        ∑ 𝔪 ∈ ideals F (Real.exp (x + 1)), term c B T (x + Real.log 𝔯.absNorm) (𝔯 * 𝔪) * conj (term b B T x 𝔪)‖ ≤
      B ^ l / B ^ 8 * ⨆ 𝔫 : ideals F (𝔯.absNorm * Real.exp (x + 1)), ‖c 𝔫‖

def Moment (b : Ideal (𝓞 F) → ℂ) (j : ℕ) : Prop := ∀ ε > (0 : ℝ), ∃ C, ∀ X ≥ 1, ∑ 𝔫 ∈ ideals F X, ‖b 𝔫‖ ^ j / 𝔫.absNorm ≤ C * X ^ ε

def Powers (S : Finset (Place F)) (α β : Place F → ℂ) (m : ℕ) : Prop := ∃ (L : ℂ → ℂ) (poles : Multiset ℝ), DifferentiableOn ℂ L {s | 0 < s.re} ∧
  (∀ s : ℂ, 1 < s.re → HasProd (fun v : {v // v ∉ S} => eulerFactor m v.1 (α v) (β v) s) (L s / (poles.map fun τ : ℝ => s - (1 + τ * I)).prod)) ∧
    ∀ s : ℂ, 0 < s.re → L s = 0 → s.re = 1 / 2

variable (F) in
structure Tempered where
  c : Place F → ℕ → ℂ
  one (v) : c v 0 = 1
  le (v) (k : ℕ) : ‖c v k‖ ≤ k + 1
  (α β : Place F → ℂ)
  unit (v) : ‖α v‖ = 1 ∧ ‖β v‖ = 1
  roots : ∀ᶠ v in cofinite, c v = sym (α v) (β v)
  twists : RoughTwists (euler c)
  powers (m) : ∃ S, Powers S α β m

def Continues (D : ℂ → ℂ) : Prop := ∃ σ < (1 : ℝ), ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {s | σ < s.re} ∧ ∀ s : ℂ, 1 < s.re → G s = D s

def convolution (a b : Ideal (𝓞 F) → ℂ) (s : ℂ) : ℂ := ∑' 𝔫, a 𝔫 * conj (b 𝔫) / (𝔫.absNorm : ℂ) ^ s

def RankinSelbergContinues (A : Tempered F) (f : Eigenform F) : Prop := ∀ᶠ v in cofinite, ∀ᶠ S in atTop,
  Continues (fun s => (A.α v + A.β v - (f.α v + f.β v) * (pnorm v : ℂ) ^ (s - 1)) * convolution (euler A.c) (coeff f S) s) ∧
  Continues fun s => (A.α v * A.β v - f.α v * f.β v * ((pnorm v : ℂ) ^ (s - 1)) ^ 2) * convolution (euler A.c) (coeff f S) s

variable (F) in
def degOne : Filter (Place F) := cofinite ⊓ 𝓟 {v | (pnorm v).Prime}

def primeSum {E : Type} [AddCommGroup E] [Module ℝ E] (ℓ P : ℝ) (g : Place F → E) : E :=
  ∑ v ∈ primes F (Real.exp (P + ℓ)) with (pnorm v).Prime ∧ Real.log (pnorm v) ∈ Set.Ico P (P + ℓ), (Real.log (pnorm v) / pnorm v) • g v

def MeanSquare (t : Place F → ℂ) (m : ℝ) : Prop := ∀ ℓ > 0, Tendsto (fun P => primeSum ℓ P (‖t ·‖ ^ 2)) atTop (𝓝 (ℓ * m))

def Tight (b : Place F → ℂ) : Prop := (∃ C, ∀ᶠ P in atTop, primeSum 1 P (‖b ·‖ ^ 2) ≤ C) ∧
  ∃ Λ m, 4 / 9 < m ∧ ∃ᶠ P in atTop, m ≤ primeSum 1 P fun v => if ‖b v‖ ≤ Λ then ‖b v‖ ^ 2 else 0

variable (F) in
def below {E : Type} [Field E] [NumberField E] [Algebra F E] (w : Place E) : Place F :=
  ⟨w.asIdeal.under (𝓞 F), inferInstance, Ideal.under_ne_bot _ w.ne_bot⟩

variable (F) in
structure Traces where
  Rep (d : ℕ) (t : Place F → ℂ) : Prop
  congr {d t t'} : Rep d t → t =ᶠ[degOne F] t' → Rep d t'
  add {t} (ψ : Hecke F) : Rep 1 t → Rep 2 (t + fun v => ψ.χ v.asIdeal)
  mul {d t} (ψ : Hecke F) : Rep d t → Rep d (t * fun v => ψ.χ v.asIdeal)
  hecke (ψ : Hecke F) : Rep 1 fun v => ψ.χ v.asIdeal
  unit {t} : Rep 1 t → ∃ ψ : Hecke F, ∀ᶠ v in degOne F, t v = ψ.χ v.asIdeal
  tempered {t} : Rep 2 t → ∃ A : Tempered F, t =ᶠ[degOne F] A.α + A.β

def Traces.CorrelatesWithTrace (T : Traces F) (b : Place F → ℂ) : Prop := ∃ d ≤ 2, ∃ t, T.Rep d t ∧ 0 < d ∧ MeanSquare t 1 ∧
  (∃ ℓ > 0, ∃ c > 0, ∃ᶠ P in atTop, c ≤ ‖primeSum ℓ P fun v => t v * conj (b v)‖) ∧
    (d = 2 → ∀ τ : ℝ, ¬MeanSquare (b + t * fun v => (pnorm v : ℂ) ^ (τ * I)) 0)

class HasWiltonBound : Prop where
  out {F : Type} [Field F] [NumberField F] (f : Eigenform F) : ∀ᶠ S in atTop, WiltonBound (coeff f S)

class HasFamilies : Prop where
  out {F : Type} [Field F] [NumberField F] {b : Ideal (𝓞 F) → ℂ} : WiltonBound b → Moment b 2 → Diagonal b

end Automorphic
