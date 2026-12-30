import Gln.GaussianModel.Foundations.SlidingFunctions.Defs

noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open Integers (PrimePlace placesOver window)
variable {L : Lin} [World L] {ℓ : ℕ} [Fact ℓ.Prime] {R : Digits L ℓ} [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow}
  (T : Tower D Z) (c : Lead R) (M : Coefs ℓ)

structure Frame where
  σ : Fin M.s → GalQ
  a : ℕ
  independent : LinearIndependent ℤ_[ℓ] fun i => M.form 0 (σ i)
  near (i) : ∀ g ∈ M.level a, ∃ e : Fin M.s → ℤ_[ℓ], M.form 0 (σ i * g) = M.form 0 (σ i) + ∑ j, (ℓ * e j) • M.form 0 (σ j)

def Tower.natural (N n : ℕ) (δ : Z → Controls ℓ → ℝ) (i : M.TypeIndex) (ζ : Z) : L.SubspaceFlag := c.mark N n (M.form i (T.galois ζ)) fun x => ↑(δ ζ x)

structure Tower.IsShift (δ : Z → Controls ℓ → ℝ) : Prop where
  finitary : ∃ K : Finset ℕ, ∀ ζ, DependsOn (δ ζ) K
  continuous (x) : Continuous (δ · x)
  slides (x) : T.Slide c M fun _ ζ => δ ζ x

def IsPlain (n : ℕ) (δ : Z → Controls ℓ → ℝ) : Prop :=
  ∀ ζ ζ' x, |Z.pos ζ| ≤ √n → |Z.pos ζ'| ≤ √n → |δ ζ x - δ ζ' x| ≤ exp (n ^ 2) * |Z.pos ζ - Z.pos ζ'|

variable {M}

open Classical in
def Frame.strength (B : Frame M) (γ : Z → GalQ) (ζ : Z) : ℝ :=
  if Z.pos ζ ∈ Ioo 0 (1 / 2) ∧ ∃ i, (B.σ i)⁻¹ * γ ζ ∈ M.level B.a then 2 * (M.level B.a).index else 0

def Tower.main (B : Frame M) (N n : ℕ) (δ : Z → Controls ℓ → ℝ) (ζ : Z) : L.SubspaceFlag := B.strength T.galois ζ • T.natural c M N n δ 0 ζ

abbrev Tower.box (B : Frame M) (N n : ℕ) (δ : Z → Controls ℓ → ℝ) (t : ℝ) (z : Z) : L.SubspaceFlag := T.avg (T.main c B N n δ) t z

variable (B : Frame M)

class WeakBox : Prop where
  out (K : ℝ) : ∀ ε > 0, ∀ᶠ N : ℕ in atTop, ∀ n ≥ 10 * N, n ≤ K * N →
    ∫ z in unitBand Z (log n ^ 4), max (1 - pair (T.box c B N n 0 0 z) (T.natural c M N n 0 0 z⁻¹)) 0 ≤ ε

class Box : Prop where
  coh : ∃ C, ∀ᶠ N : ℕ in atTop, ∀ δ, T.IsShift c M δ → ∀ A : Style M Z, A.strength = B.strength T.galois → A.type = 0 →
    (∀ ζ x, A.shift ζ x = ↑(δ ζ x)) → |T.coh c N A - M.s| ≤ C / √N
  responds : ∀ h > 0, ∀ ε > 0, ∀ᶠ N : ℕ in atTop, ∀ n ≥ 10 * N, ∀ δ, T.IsShift c M δ → ∀ t, ∀ᶠ P in atTop, ∫ z in unitBand Z (-2),
    ∫ ω, max (1 - response ω.2 (D.thick h (Z.pos z - t) ω) (T.natural c M N n δ 0 z⁻¹) (T.box c B N n δ t (z * T.θ ω))) 0 ∂window D 1 P ≤ ε
  prime (K : ℝ) (p : Nat.Primes) (k : ℕ) (i : M.TypeIndex) : M.Good p → ∀ h > 0, ∀ ε > 0, ∀ᶠ N : ℕ in atTop, ∀ n ≥ 10 * N, n ≤ K * N →
    ∀ δ, T.IsShift c M δ → IsPlain n δ → let Y := T.box c B N n δ 0
      ∫⁻ z in unitBand Z (log n ^ 4), (Y z).height / .ofReal (Z.exp z) + .ofReal |‖Y z‖ ^ 2 - M.s| + ∫⁻ v,
        .ofReal (1 - response v (h * Z.exp z * D.ord p v) (T.natural c M N n δ i (T.θ (p, v) ^ k * z⁻¹)) (Y z)) ∂placesOver D p ≤ .ofReal ε
  defect : ∀ h > 0, ∀ ε > 0, ∀ᶠ N : ℕ in atTop, ∀ n ≥ 10 * N, ∀ t z P, High n (Z.pos z) → High n P →
    ∫ ω, rampDist ω.2 (D.thick h (Z.pos z - t) ω) (T.box c B N n 0 t z) (T.box c B N n 0 t (z * T.θ ω)) ∂window D 1 P ≤ ε

end GaussianFoundations.SlidingFunctions
