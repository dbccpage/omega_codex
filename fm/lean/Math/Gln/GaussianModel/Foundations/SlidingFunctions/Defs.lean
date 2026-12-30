import Gln.GaussianModel.Foundations.Statement.Coherence
import Gln.GaussianModel.Foundations.Motives.GaloisMarks.Defs

noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Matrix Polynomial
open Integers (PrimePlace placesOver HoldsForMostPlaces)
variable {ℓ : ℕ} [Fact ℓ.Prime]

def Tame (j : ℝ) (H : Subgroup GalQ) : Prop := ∃ (E : IntermediateField ℚ Qbar) (_ : NumberField E), IsGalois ℚ E ∧ E.fixingSubgroup = H ∧
  genus E ≤ j ∧ ∀ p : Nat.Primes, j < p → inertia p ≤ H

variable (ℓ) in
structure Coefs where
  s : ℕ
  act : GalQ →ₜ* Matrix (Fin s) (Fin s) ℤ_[ℓ]
  unramified : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ σ ∈ inertia p, act σ = 1
  f : Fin s → ℤ_[ℓ]
  span_f : Submodule.span ℤ_[ℓ] (range fun σ => act σ *ᵥ f) = ⊤
  t : ℕ
  type : Fin (t + 1) → Fin s → ℤ_[ℓ]
  independent : LinearIndependent ℤ_[ℓ] type
  faithful (x) : (∀ σ, type 0 ᵥ* act σ ⬝ᵥ x = 0) → x = 0

namespace Coefs
variable (M : Coefs ℓ)

abbrev TypeIndex := Fin (M.t + 1)

def form (i : M.TypeIndex) (σ : GalQ) : Fin M.s → ℤ_[ℓ] := M.type i ᵥ* M.act σ

def IsModuleOfSystem {k : IntermediateField ℚ Qbar} [NumberField k] (S : System k ℓ) : Prop := ∀ σ, ((M.form 0 σ ⬝ᵥ M.f : ℤ_[ℓ]) : ℚ_[ℓ]) = S.f σ

def level (n : ℕ) : Subgroup GalQ := ((PadicInt.toZModPow n).mapMatrix.toMonoidHom.comp M.act.toMonoidHom).ker

structure Good (p : ℕ) : Prop where
  prime : p.Prime
  ne : p ≠ ℓ
  unramified : ∀ σ ∈ inertia p, M.act σ = 1

open Classical in
def int (x : Fin M.s → ℤ_[ℓ]) (i : M.TypeIndex) (σ : GalQ) : ℤ := if h : ∃ a : ℤ, M.form i σ ⬝ᵥ x = a then h.choose else 0

def Small (x : Fin M.s → ℤ_[ℓ]) (σ : GalQ) (B : ℝ) : Prop := ∀ i, M.form i σ ⬝ᵥ x = M.int x i σ ∧ |(M.int x i σ : ℝ)| ≤ B

def IsIntegral (x : Fin M.s → ℤ_[ℓ]) : Prop := ∃ C : ℕ, ∀ p σ, M.Good p → IsFrobenius p σ → M.Small x σ (p ^ C)

structure Integral : Prop where
  trace : M.IsIntegral M.f
  poly : ∃ C : ℕ, ∀ p, M.Good p → ∃ Q : ℤ[X], Q.natDegree ≤ C ∧ (∀ i, |Q.coeff i| ≤ p ^ C) ∧ ¬(ℓ : ℤ) ∣ Q.coeff 0 ∧
    ∀ σ, IsFrobenius p σ → aeval (M.act σ) Q = 0

structure Pure (r : ℕ) (β : ℝ) (Q : ℕ → ℤ[X]) : Prop where
  monic {p} : M.Good p → (Q p).Monic
  natDegree {p} : M.Good p → (Q p).natDegree = r
  not_dvd {p} : M.Good p → ¬(ℓ : ℤ) ∣ (Q p).coeff 0
  norm_root {p} : M.Good p → ∀ z ∈ (Q p).aroots ℂ, ‖z‖ = (p : ℝ) ^ β
  kills {p σ} : M.Good p → IsFrobenius p σ → aeval (M.act σ) (Q p) = 0

end Coefs

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {R : Digits L ℓ} {M : Coefs ℓ} {Z : Flow}

structure IsPairing (C : ℝ) (Λ : L.SubspaceFlag → ℝ) : Prop where
  zero : Λ 0 = 0
  lipschitz {y z : L.SubspaceFlag} : y.In (Neutral ·) → z.In (Neutral ·) → Λ y - Λ z ≤ C * d2 y z
  le_add {y z : L.SubspaceFlag} : y.In (Neutral ·) → z.In (Neutral ·) → Λ y + Λ z ≤ Λ (y + z)

structure IsMarking (B ξ : ℝ) (m : Z → L.SubspaceFlag) : Prop where
  measurable : StronglyMeasurable fun ζ => Sq.mk (m ζ)
  neutral (ζ) : (m ζ).In (Neutral ·)
  mean_eq (ζ) : (m ζ).mean = 0
  moment (ζ) : (m ζ).MomentLE B
  support {ζ} : m ζ ≠ 0 → |Z.pos ζ| ≤ ξ

variable (M Z) in
structure Style where
  strength : Z → ℝ
  type : Z → M.TypeIndex
  shift : Z → Controls ℓ → UnitAddCircle
  narrow : IsNarrow strength shift
  measurable_type : Measurable type

namespace Style
variable (A : Style M Z)

structure Fits (B : ℝ) (n : ℕ) : Prop where
  le (ζ) : A.strength ζ ≤ B
  near {ζ} : A.strength ζ ≠ 0 → |Z.pos ζ| ≤ (n : ℝ) ^ (1 / 20 : ℝ)
  few : ∃ I : Finset ℝ, I.card ≤ B ∧ ∀ ζ, A.strength ζ ≠ 0 → ∃ ξ ∈ I, ζ ∈ unitBand Z ξ

def marks (c : Lead R) (N n : ℕ) (γ : Z → GalQ) (ζ : Z) : L.SubspaceFlag := A.strength ζ • c.mark N n (M.form (A.type ζ) (γ ζ)) (A.shift ζ)

structure Shifted (A' : Style M Z) (δ : M.TypeIndex → Z → Controls ℓ → ℝ) : Prop where
  strength : A'.strength = A.strength
  type : A'.type = A.type
  shift (ζ x) : A'.shift ζ x = A.shift ζ x + ↑(δ (A.type ζ) ζ x)

end Style

def High (n : ℕ) (ξ : ℝ) : Prop := (n : ℝ) ^ (1 / 4 : ℝ) ≤ ξ

variable (D) in
def weights : Measure (PrimePlace L) := .sum fun p : Nat.Primes => ENNReal.ofReal (Real.log p / p) • (placesOver D p).map (Prod.mk p)

variable (D Z) in
structure Tower extends Frobenius D Z where
  isPart (p) {U} : MeasurableSet U → IsPart D p {v | θ (p, v) ∈ U}
  equidistributed : Equidistributed D θ
  inertia : Nat.Primes → Subgroup Z
  normal (p) : (inertia p).Normal
  pos_inertia (p) : ∀ u ∈ inertia p, Z.pos u = 0
  galois_inertia (p : Nat.Primes) : ∀ u ∈ inertia p, galois u ∈ Motives.inertia p
  eventually_good {n : ℕ} (π : Z →ₜ* Matrix (Fin n) (Fin n) ℂ) : ∀ᶠ p in cofinite, ∀ u ∈ inertia p, π u = 1
  cls : Nat.Primes → Z
  pos_cls (p) : Z.pos (cls p) = Real.log p
  law (p) {U} : MeasurableSet U → (∀ z ∈ U, ∀ u ∈ inertia p, z * u ∈ U) →
    placesOver D p {v | θ (p, v) ∈ U} = volume {g ∈ unitBand Z 0 | g * cls p * g⁻¹ ∈ U}
  isClosed_inertia (p) : IsClosed (inertia p : Set Z)

namespace Tower
variable (T : Tower D Z) (c : Lead R)

abbrev narrow (N n : ℕ) (A : Style M Z) (t : ℝ) (z : Z) : L.SubspaceFlag := T.avg (A.marks c N n T.galois) t z

def load (A : Style M Z) (z : Z) : ℝ := ∫ ω, A.strength (T.θ ω * z⁻¹) ∂weights D

abbrev coh (N : ℕ) (A : Style M Z) : ℝ := T.coherence c (fun ζ => M.form (A.type ζ) (T.galois ζ)) N A.strength A.shift

structure Slide (M : Coefs ℓ) (φ : M.TypeIndex → Z → ℝ) : Prop where
  measurable (i) : Measurable (φ i)
  bounded (i) : IsLocallyBounded (φ i)
  coh_eq {N} {A A' : Style M Z} {u : Controls ℓ → ℝ} : 0 < N → Finitary u → A.Shifted A' (fun i ζ x => u x * φ i ζ) → T.coh c N A' = T.coh c N A

def MostlyIntegral (M : Coefs ℓ) : Prop := ∃ C : ℕ, HoldsForMostPlaces D fun ω => M.Small M.f (T.galois (T.θ ω)) (ω.1 ^ C)

structure HasMean (ξ : ℕ → ℝ) (ψ : ℕ → Z → ℝ) (φ : Z → ℝ) : Prop where
  recedes : Tendsto ξ atTop atTop
  measurable (i) : Measurable (ψ i)
  uniform (B) : ∃ C, ∀ᶠ i in atTop, ∀ᵐ ω ∂weights D, |Real.log ω.1 - ξ i| ≤ B → |ψ i (T.θ ω)| ≤ C
  measurable_mean : Measurable φ
  bounded : IsLocallyBounded φ
  tendsto (g : Z → ℝ) : Continuous g → HasCompactSupport g →
    Tendsto (fun i => ∫ ω, ψ i (T.θ ω) * g (T.θ ω * (Z.real (ξ i))⁻¹) ∂weights D) atTop (𝓝 (∫ ζ, φ ζ * g ζ))

end GaussianFoundations.SlidingFunctions.Tower
