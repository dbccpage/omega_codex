import Gln.GaussianModel.Foundations.Motives.GaloisMarks.Asymptotics
import Gln.GaussianModel.Foundations.Motives.Averages.Defs
import Gln.GaussianModel.Foundations.Motives.Reductions.Defs
import Gln.GaussianModel.Foundations.Motives.ClassicalTheorems.IntervalWeights

noncomputable section
namespace GaussianFoundations.Motives
open GaussianFoundations.Flag MeasureTheory Set Filter Real
open Integers (PrimePlace placesOver window primesIn)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes}

open Classical in
def windowLoads (ι ξ : ℝ) : Nat.Primes →₀ ℝ := .indicator (primesIn ι ξ) fun p _ => log p / p / ∑ q ∈ primesIn ι ξ, log q / q

def _root_.GaussianFoundations.PrimeDivisors.thick (D : PrimeDivisors L Nat.Primes) (h ξ : ℝ) (ω : PrimePlace L) : ℝ := h * log ω.1 * exp ξ * D.ord ω.1 ω.2

variable (L) in
structure Marking where
  field : IntermediateField ℚ Qbar
  [numberField : NumberField field]
  [isGalois : IsGalois ℚ field]
  act : GalQ →* Aut L
  act_eq_one : ∀ σ ∈ field.fixingSubgroup, act σ = 1
  flag : L.SubspaceFlag
  neutral : flag.In (Neutral ·)
  mean_eq : flag.mean = 0

attribute [instance] Marking.numberField Marking.isGalois

def _root_.GaussianFoundations.Flag.MomentLE (y : L.SubspaceFlag) (M : ℝ) : Prop := ∫⁻ x, .ofReal (x ^ 4) ∂y.law ≤ .ofReal M

namespace Marking
variable (m : Marking L) (F : Frobenii D)

def Good (p : Nat.Primes) : Prop := inertia p ≤ m.field.fixingSubgroup

structure Bounded (M : ℝ) : Prop where
  genus : genus m.field ≤ M
  moment : m.flag.MomentLE M
  good (p : Nat.Primes) : M < p → m.Good p

def avg (ι t ξ : ℝ) : L.SubspaceFlag := average D (windowLoads ι ξ) (exp (ξ - t)) fun ω => (m.act (F ω))⁻¹ • m.flag

def upper (ι t ξ : ℝ) (ω : PrimePlace L) (k : ℕ) : L.SubspaceFlag := m.act (F ω) ^ k • m.avg F ι t (ξ + k * log ω.1)

def midMean (ι t h ξ P : ℝ) (z : L.SubspaceFlag) : ℝ :=
  ∫ ω, midRampPairing ω.2 (D.thick h (ξ - t) ω) (m.avg F ι t ξ) (m.upper F ι t ξ ω 1) z ∂window D 1 P

end Marking

def WithError (D : PrimeDivisors L Nat.Primes) (p : Nat.Primes) (ε : ℝ) (Q : L.Place → ℝ → Prop) : Prop :=
  ∃ η : L.Place → ℝ, Integrable η (placesOver D p) ∧ ∫ v, η v ∂placesOver D p ≤ ε ∧ ∀ᵐ v ∂placesOver D p, Q v (η v)

class GaloisMarks (F : Frobenii D) (ok : ℕ → Prop) : Prop where
  crossing {ι : ℝ} {M : ℕ → ℝ} : ι ∈ Ioc 0 (1 / 2) → Moderate M → ∀ᶠ j in atTop, ∀ m : Marking L, m.Bounded (M j) → ∀ t h ε : ℝ,
    0 < h → h ≤ M j → h⁻¹ ≤ M j → 0 < ε → ε⁻¹ ≤ M j →
    (∀ ξ, Far j ξ → ∃ᶠ P in atTop, ∫ ω, flagDist ω.2 (D.thick (4 * h) (ξ - t) ω) (m.avg F ι t ξ) (m.upper F ι t ξ ω 1) ∂window D 1 P ≤ ε) →
    ∀ p, m.Good p ∧ ok p → ∀ ξ, Far j ξ → WithError D p (5 * ε) fun v η =>
      ∀ k, flagDist v (D.thick h (ξ - t) (p, v)) (m.avg F ι t ξ) (m.upper F ι t ξ (p, v) k) ≤ η
  thin {ι : ℝ} {M : ℕ → ℝ} : ι ∈ Ioc 0 (1 / 2) → Moderate M → ∀ A : ℕ, ∃ C : ℕ, ∀ᶠ j in atTop, ∀ m : Marking L, m.Bounded (M j) → ∀ t ξ P : ℝ,
    Far j ξ → Far j P → ∀ h > 0, h ≤ ((j : ℝ) ^ C)⁻¹ →
      ∫ ω, flagDist ω.2 (D.thick h (ξ - t) ω) (m.avg F ι t ξ) (m.upper F ι t ξ ω 1) ∂window D 1 P ≤ ((j : ℝ) ^ A)⁻¹
  ramps {ι : ℝ} {M : ℕ → ℝ} : ι ∈ Ioc 0 (1 / 2) → Moderate M → ∀ A : ℕ, ∃ C : ℕ, ∀ᶠ j in atTop, ∀ m : Marking L, m.Bounded (M j) → ∀ t : ℝ,
    ∀ p, m.Good p ∧ ok p → ∀ ξ, Far j ξ → WithError D p ((j : ℝ) ^ A)⁻¹ fun v η =>
      ∀ k, ∀ a > 0, a ≤ D.thick ((j : ℝ) ^ C)⁻¹ (ξ - t) (p, v) → rampDist v a (m.avg F ι t ξ) (m.upper F ι t ξ (p, v) k) ≤ η
  ramp_bound_small {ι : ℝ} {M : ℕ → ℝ} : ι ∈ Ioc 0 (1 / 2) → Moderate M → ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, ∀ m : Marking L, m.Bounded (M j) → ∀ t : ℝ,
    ∀ p, m.Good p ∧ ok p → ∀ ξ, Far j ξ → WithError D p (ε j) fun v η =>
      ∀ k, ∀ a > 0, a ≤ exp (ξ / 2 - t) * D.ord p v → rampDist v a (m.avg F ι t ξ) (m.upper F ι t ξ (p, v) k) ≤ η
  alike {ι : ℝ} {M : ℕ → ℝ} : ι ∈ Ioc 0 (1 / 2) → Moderate M → ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, ∀ m : Marking L, m.Bounded (M j) → ∀ t h : ℝ,
    0 < h → h ≤ M j → h⁻¹ ≤ M j → ∀ z : L.SubspaceFlag, z.In (Neutral ·) → z.mean = 0 → z.MomentLE (M j) → ∃ c, ∀ ξ P, Far j ξ → Far j P →
      ∀ A : Finset GalQ, (∀ g ∈ A, ∀ g' ∈ A, g⁻¹ * g' ∈ m.field.fixingSubgroup → g = g') →
        ∑ g ∈ A, |m.midMean F ι t h ξ P (m.act g • z) - c| ≤ ε j * m.field.fixingSubgroup.index
  alike_of_fixed {ι : ℝ} {M : ℕ → ℝ} : ι ∈ Ioc 0 (1 / 2) → Moderate M → ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, ∀ m : Marking L, m.Bounded (M j) → ∀ t h : ℝ,
    0 < h → h ≤ M j → h⁻¹ ≤ M j → ∀ z : L.SubspaceFlag, z.In (Neutral ·) → z.mean = 0 → z.MomentLE (M j) →
      ∀ H : Subgroup GalQ, H.index ≠ 0 → H.index ≤ M j → (∀ g ∈ H, m.act g • z = z) →
        ∃ c, ∀ ξ P, Far j ξ → Far j P → ∀ g, |m.midMean F ι t h ξ P (m.act g • z) - c| ≤ ε j
  responds {ι : ℝ} {M : ℕ → ℝ} : ι ∈ Ioc 0 (1 / 2) → Moderate M → ∃ C : ℕ, ∀ᶠ j in atTop, ∀ m : Marking L, m.Bounded (M j) → ‖m.flag‖ ≤ 1 →
    ∀ t c : ℝ, 0 < c → c⁻¹ ≤ M j → (∀ ξ, Far j ξ → 2 * c ≤ ‖m.avg F ι t ξ‖ ^ 2) → ∃ ζ ∈ Icc (ι * c / 100) (ι - ι * c / 100),
      ∃ A : Nat.Primes → Set L.Place, (∀ p, MeasurableSet (A p)) ∧ ∑' p, placesOver D p (A p) ≤ .ofReal ((j : ℝ) ^ C) ∧
        ∀ p, ∀ᵐ v ∂placesOver D p, v ∉ A p → ∀ (ξ : ℝ) (k : ℕ), Far j ξ → |k * log p - ξ - ζ| ≤ ι * c / 100 →
          c ≤ response v (D.thick ((j : ℝ) ^ C)⁻¹ (-t) (p, v)) ((m.act (F (p, v)) ^ k)⁻¹ • m.flag) (m.avg F ι t ξ)

end GaussianFoundations.Motives
