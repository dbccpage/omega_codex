import Gln.GaussianModel.SteinbergRankThree.Automorphic.Defs
import Gln.GaussianModel.RankTwo.Automorphic.FourthMoment.Defs

noncomputable section

namespace SteinbergRankThree.Analysis.Sieve

open NumberField Finset ComplexConjugate MeasureTheory
open Complex (I)
open FractionalIdeal (spanSingleton)
open scoped nonZeroDivisors ContDiff Classical ComplexOrder

export Automorphic.Fourth (totient triples mem_triples)

variable {F : Type} [Field F] [NumberField F]

structure Normal (ψ : Hecke F) : Prop where
  first : ψ.t Units.dirichletUnitTheorem.w₀ = 0
  parity (w) : ψ.n w = 0 ∨ ψ.n w = 1

def twistedChar (ψ : Hecke F) (t : ℝ) (𝔫 : Ideal (𝓞 F)) : ℂ := ψ.χ 𝔫 / (𝔫.absNorm : ℂ) ^ (t * I)

def evens (𝔮 : Ideal (𝓞 F)) : Set (Hecke F) := {ψ | ψ.𝔪 = 𝔮 ∧ ψ.n = 0 ∧ ψ.t Units.dirichletUnitTheorem.w₀ = 0}

def signed (e : InfinitePlace F → ℤ) (𝔮 : Ideal (𝓞 F)) : Set (Hecke F) := {ψ | ψ.𝔪 = 𝔮 ∧ ψ.n = e ∧ ψ.t Units.dirichletUnitTheorem.w₀ = 0}

def sign (e : InfinitePlace F → ℤ) (γ : F) : ℂ := ∏ w : InfinitePlace F, (w.embedding γ / w γ) ^ e w

def condAt (ψ : Hecke F) (t : ℝ) : ℝ := ψ.𝔪.absNorm * archSize ψ t

variable (F) in
def below (Y : ℝ) : Finset (Hecke F) :=
  if h : {ψ : Hecke F | ψ.Primitive ∧ Normal ψ ∧ ∃ t, condAt ψ t ≤ Y}.Finite then h.toFinset else ∅

def total (Y : ℝ) (f : Hecke F → ℝ → ℝ) : ℝ := ∑ ψ ∈ below F Y, ∫ t in {t | condAt ψ t ≤ Y}, f ψ t

structure IsTest {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (k : E → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ k
  compact : HasCompactSupport k

section

variable (k : (InfinitePlace F → ℝ) → ℂ)

def hat (ψ : Hecke F) (t : ℝ) : ℂ := ∫ x, k x * Complex.exp ((∑ w, (t - ψ.t w) * x w : ℝ) * I)

def Links (𝔮 𝔪 𝔫 : Ideal (𝓞 F)) (γ : F) : Prop := spanSingleton (𝓞 F)⁰ γ * 𝔫 = 𝔪 ∧ spanSingleton (𝓞 F)⁰ (γ - 1) * 𝔫 ≤ 𝔮

def link (𝔮 𝔪 𝔫 : Ideal (𝓞 F)) : ℂ := ∑' γ : F, if Links 𝔮 𝔪 𝔫 γ then k fun w => Real.log (w γ) else 0

def pair (X : ℝ) (a b : Ideal (𝓞 F) → ℂ) (𝔮 : Ideal (𝓞 F)) : ℂ :=
  ∑ 𝔪 ∈ ideals F X, ∑ 𝔫 ∈ ideals F X, a 𝔪 / √𝔪.absNorm * conj (b 𝔫 / √𝔫.absNorm) * link k 𝔮 𝔪 𝔫

def coprimeRestrict (𝔵 : Ideal (𝓞 F)) (a : Ideal (𝓞 F) → ℂ) (𝔫 : Ideal (𝓞 F)) : ℂ := if IsCoprime 𝔫 𝔵 then a 𝔫 else 0

def part (X : ℝ) (a : Ideal (𝓞 F) → ℂ) (𝔡 𝔵 : Ideal (𝓞 F)) : Hecke F → ℝ → ℂ := poly (X / 𝔡.absNorm) (coprimeRestrict 𝔵 fun 𝔫 => a (𝔡 * 𝔫))

variable (F) in
def density : ℝ := Classical.epsilon fun c : ℝ => 0 < c ∧ ∀ k, IsTest k → ∀ 𝔮 𝔪 𝔫 : Ideal (𝓞 F), 𝔮 ≠ ⊥ → 𝔪 ≠ ⊥ → 𝔫 ≠ ⊥ → IsCoprime 𝔫 𝔮 →
  (c / totient 𝔮 : ℝ) * ∑' ψ : evens 𝔮, ∫ t, hat k ψ t * (twistedChar ψ t 𝔪 * conj (twistedChar ψ t 𝔫)) = link k 𝔮 𝔪 𝔫

def mean (𝔮 : Ideal (𝓞 F)) (f : Hecke F → ℝ → ℂ) : ℂ := (density F / totient 𝔮 : ℝ) * ∑' ψ : evens 𝔮, ∫ t, hat k ψ t * f ψ t

end

variable (F)

class HasHybrid : Prop where
  boxes : ∃ C : ℝ, ∀ Q ≥ (1 : ℝ), ∀ s : Finset (Hecke F), (∀ ψ ∈ s, ψ.Primitive ∧ Normal ψ ∧ ψ.𝔪.absNorm ≤ Q) →
    ∀ T : InfinitePlace F → ℝ, (∀ w, 1 ≤ T w) → ∀ Z ≥ (0 : ℝ), ∀ c,
      ∑ ψ ∈ s, ψ.𝔪.absNorm / totient ψ.𝔪 * ∫ t in {t | ∀ w, |t - ψ.t w| ≤ T w}, ‖poly Z c ψ t‖ ^ 2 ≤ C * (Z + Q ^ 2 * ∏ w, T w) * mass Z c
  weighted : ∃ C : ℝ, ∀ Q ≥ (1 : ℝ), ∀ s : Finset (Hecke F), (∀ ψ ∈ s, ψ.Primitive ∧ Normal ψ ∧ ψ.𝔪.absNorm ≤ Q) → ∀ Z ≥ (0 : ℝ), ∀ c,
    ∑ ψ ∈ s, ψ.𝔪.absNorm / totient ψ.𝔪 * ∫ t, ‖poly Z c ψ t‖ ^ 2 / archSize ψ t ^ 2 ≤ C * (Z + Q ^ 2) * mass Z c
  pointwise : ∃ (C : ℝ) (N : ℕ), ∀ Q ≥ (1 : ℝ), ∀ s : Finset (Hecke F), (∀ ψ ∈ s, ψ.Primitive ∧ Normal ψ ∧ ψ.𝔪.absNorm ≤ Q) → ∀ c t,
    ∑ ψ ∈ s, ψ.𝔪.absNorm / totient ψ.𝔪 * (‖poly (Q ^ 2) c ψ t‖ ^ 2 / archSize ψ 0 ^ N) ≤ C * Q ^ 2 * mass (Q ^ 2) c
  mem_below {Y : ℝ} {ψ : Hecke F} : ψ ∈ below F Y ↔ ψ.Primitive ∧ Normal ψ ∧ ∃ t, condAt ψ t ≤ Y
  total_le : ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ Y ≥ (1 : ℝ), ∀ Z ≥ (0 : ℝ), ∀ c : Ideal (𝓞 F) → ℂ,
    total Y (fun ψ t => ‖poly Z c ψ t‖ ^ 2) ≤ C * Y ^ ε * (Z + Y ^ 2) * mass Z c
  count : ∃ C : ℝ, ∀ (𝔮 : Ideal (𝓞 F)) (s : Finset (Hecke F)), (∀ ψ ∈ s, Normal ψ ∧ ψ.𝔪 = 𝔮) →
    ∑ ψ ∈ s, ∫ t, (archSize ψ t ^ 2)⁻¹ ≤ C * totient 𝔮
  count_zero : ∃ C : ℝ, ∀ (𝔮 : Ideal (𝓞 F)) (s : Finset (Hecke F)), (∀ ψ ∈ s, Normal ψ ∧ ψ.𝔪 = 𝔮) → ∑ ψ ∈ s, (archSize ψ 0 ^ 2)⁻¹ ≤ C * totient 𝔮

class HasExpansion : Prop where
  density_pos : 0 < density F
  hat_le {k} (N : ℕ) : IsTest k → ∃ C : ℝ, ∀ (ψ : Hecke F) t, ‖hat k ψ t‖ ≤ C / archSize ψ t ^ N
  continuous_hat {k} (ψ : Hecke F) : IsTest k → Continuous (hat k ψ)
  integrable_hat {k} (ψ : Hecke F) : IsTest k → Integrable (hat k ψ)
  summable_hat {k} (𝔮 : Ideal (𝓞 F)) : IsTest k → Summable fun ψ : evens 𝔮 => ∫ t, ‖hat k ψ.1 t‖
  exists_kernel (B : ℝ) : ∃ k, IsTest k ∧ 0 < k 0 ∧ ∀ (ψ : Hecke F) t, 0 ≤ hat k ψ t ∧ ((∀ w, |t - ψ.t w| ≤ B) → 1 ≤ hat k ψ t)
  mean_twistedChar {k} {𝔮 𝔪 𝔫 : Ideal (𝓞 F)} : IsTest k → 𝔮 ≠ ⊥ → 𝔪 ≠ ⊥ → 𝔫 ≠ ⊥ → IsCoprime 𝔫 𝔮 →
    mean k 𝔮 (fun ψ t => twistedChar ψ t 𝔪 * conj (twistedChar ψ t 𝔫)) = link k 𝔮 𝔪 𝔫
  hasSum_signed {k} {𝔮 𝔪 𝔫 : Ideal (𝓞 F)} (e) : IsTest k → 𝔮 ≠ ⊥ → 𝔪 ≠ ⊥ → 𝔫 ≠ ⊥ → IsCoprime 𝔫 𝔮 →
    HasSum (fun ψ : signed e 𝔮 => (density F / totient 𝔮 : ℝ) * ∫ t, hat k ψ t * (twistedChar ψ t 𝔪 * conj (twistedChar ψ t 𝔫)))
      (∑' γ : F, if Links 𝔮 𝔪 𝔫 γ then sign e γ * k fun w => Real.log (w γ) else 0)
  link_short {k} : IsTest k → ∃ C : ℝ, ∀ 𝔮 𝔪 𝔫 : Ideal (𝓞 F), 𝔪 ≠ ⊥ → C * 𝔫.absNorm < 𝔮.absNorm → link k 𝔮 𝔪 𝔫 = if 𝔪 = 𝔫 then k 0 else 0
  mean_poly {k} {𝔮 : Ideal (𝓞 F)} (X a b) : IsTest k → 𝔮 ≠ ⊥ →
    mean k 𝔮 (fun ψ t => poly X a ψ t * conj (poly X b ψ t)) = pair k X a (coprimeRestrict 𝔮 b) 𝔮
  pair_bot (k X) (a b : Ideal (𝓞 F) → ℂ) : pair k X a b ⊥ = k 0 * ∑ 𝔫 ∈ ideals F X, a 𝔫 * conj (b 𝔫) / 𝔫.absNorm
  pair_eq {k} {𝔮 : Ideal (𝓞 F)} (X a b) : IsTest k → 𝔮 ≠ ⊥ → pair k X a b 𝔮 = ∑ x ∈ triples 𝔮,
    (density F / (x.1.1.absNorm * totient (x.1.2 * x.2)) : ℝ) *
      ∑' ψ : {ψ ∈ evens x.2 | ψ.Primitive}, ∫ t, hat k ψ t * (part X a x.1.1 x.1.2 ψ t * conj (part X b x.1.1 x.1.2 ψ t))

class HasSwitch : Prop where
  out {k} {w : ℝ → ℂ} (S : Finset (Place F)) (N : ℕ) : IsTest k → IsTest w → ∀ ε > (0 : ℝ), ∃ C > (0 : ℝ),
    ∀ Q ≥ (1 : ℝ), ∀ X ≥ (1 : ℝ), ∀ (a b : Ideal (𝓞 F) → ℂ) (M : Ideal (𝓞 F) → Ideal (𝓞 F) → ℝ),
      (∀ 𝔡 ∈ ideals F (C * X / Q), ∀ 𝔵 ∈ ideals F (C * X / Q / 𝔡.absNorm), ∀ Y ≥ (1 : ℝ), ∀ u : ℝ,
        total Y (fun ψ t => ‖part X a 𝔡 𝔵 ψ t‖ * ‖part X b 𝔡 𝔵 ψ (t + u)‖) ≤
          M 𝔡 𝔵 * Y * ((1 + |u|) * (1 + 𝔡.absNorm * 𝔵.absNorm * Y * Q / X)) ^ N) →
      ∀ 𝔢 : Ideal (𝓞 F), ‖∑' 𝔮 : Ideal (𝓞 F), if 𝔮 ≠ ⊥ ∧ ∀ v ∈ S, ¬v.asIdeal ∣ 𝔮 then
          w (Real.log (𝔮.absNorm / Q)) * (pair k X a b (𝔢 * 𝔮) - pair k X a b ⊥) else 0‖ ≤
        C * X ^ ε * ∑ 𝔡 ∈ ideals F (C * X / Q), ∑ 𝔵 ∈ ideals F (C * X / Q / 𝔡.absNorm), M 𝔡 𝔵 / (𝔡.absNorm * 𝔵.absNorm)

class HasHeckeFamilyEstimates : Prop extends HasHybrid F, HasExpansion F, HasSwitch F

end SteinbergRankThree.Analysis.Sieve
