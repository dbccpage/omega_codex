import Gln.GaussianModel.Foundations.Statement.Representations
import Gln.GaussianModel.Foundations.Statement.GaloisExtensions
import Gln.GaussianModel.Foundations.Statement.MatrixCoefficients
import Gln.GaussianModel.Foundations.Motives.Averages.Definition
import Gln.GaussianModel.Foundations.Motives.Digit.Flags

noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag GaussianFoundations.Motives Filter MeasureTheory ProbabilityTheory Set
open Integers (PrimePlace placesOver Cover)
variable {L : Lin} [World L] {ℓ s : ℕ}

abbrev Digit := (ℕ × ℕ × ℕ) ⊕ ℕ

abbrev State (ℓ : ℕ) := Digit → Fin ℓ

abbrev Controls (ℓ : ℕ) := ℕ → Fin ℓ

variable (L ℓ) in
structure Digits extends SitedCharts L ℓ Digit where
  entropic : toCharts.Entropic

structure VariesOn {α : Type} (N : ℕ) (k : State ℓ → α) (x : State ℓ → UnitAddCircle) : Prop where
  pos : 0 < N
  finitary : Finitary x
  gate : ∃ γ : Gate Digit (Fin ℓ), ∀ ω, k (γ.1 ω) = k ω ∧ x (γ.1 ω) = x ω + ↑((ℓ : ℝ) ^ N)⁻¹

abbrev IsVariable (N : ℕ) (x : State ℓ → UnitAddCircle) : Prop := VariesOn N (fun _ => ()) x

structure Lead (R : Digits L ℓ) where
  flag : ℕ → (State ℓ → UnitAddCircle) → L.SubspaceFlag
  neutral (N x) : (flag N x).In (Neutral ·)
  mean_eq (N x) : (flag N x).mean = 0
  on (N) {x S} : DependsOn x S → (flag N x).In (On (R.site '' S) ·)
  gate (N γ x) : R.gate γ • flag N x = flag N (x ∘ γ⁻¹.1)
  C : ℝ
  C_pos : 0 < C
  near {N x} : IsVariable N x → d2 (flag N x) ((√N)⁻¹ • R.flag fun ω => Motives.Digit.lead (ℓ ^ N) (x ω)) ≤ C / √N
  moment (N x) {φ} : IsYoung φ → ∫⁻ t, .ofReal (φ t) ∂(flag N x).law ≤ ∫⁻ t, .ofReal (φ t) ∂gaussianReal 0 1
  d2_le {N x x'} {ε : ℝ} : IsVariable N x → IsVariable N x' → (∀ ω, dist (x ω) (x' ω) ≤ ε / ℓ ^ N) →
    d2 (flag N x) (flag N x') ≤ C * ε ^ (3⁻¹ : ℝ)
  pair_nonneg {α : Type} {k : _ → α} {N n x} : Reads k n → VariesOn N k x → 0 ≤ pair (flag N x) (R.flag k)
  carry {α : Type} {k : _ → α} {N n x S} {γ : Gate Digit (Fin ℓ)} (f : α → UnitAddCircle) {t : ℝ} : Reads k n → IsVariable N x →
    DependsOn x S → DependsOn k Sᶜ → (∀ ω, k (γ.1 ω) = k ω ∧ x (γ.1 ω) = x ω + f (k ω)) → (√N)⁻¹ ≤ t →
      R.gate γ • (flag N x + t • R.flag k) = flag N x + t • R.flag k

variable [Fact ℓ.Prime] {R : Digits L ℓ}

def coordinate (r n i : ℕ) (x : State ℓ) : ℚ_[ℓ] := ∑ a ∈ .range n, ((x (.inl (r, i, a)) : ℕ) : ℚ_[ℓ]) / ℓ ^ (a + 1)

def coefficient (r n : ℕ) (b : Fin s → ℤ_[ℓ]) (x : State ℓ) : UnitAddCircle := frac (∑ i : Fin s, coordinate r n i x * (b i : ℚ_[ℓ]))

def Lead.mark (c : Lead R) (N n : ℕ) (b : Fin s → ℤ_[ℓ]) (δ : Controls ℓ → UnitAddCircle) : L.SubspaceFlag :=
  c.flag N fun x => coefficient 0 n b x + δ (x ∘ .inr)

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow}

variable (D Z) in
structure Frobenius where
  θ : PrimePlace L → Z
  measurable_θ : Measurable θ
  pos_θ (ω) : Z.pos (θ ω) = Real.log ω.1
  galois : Z →ₜ* GalQ
  surjective : Function.Surjective galois
  isFrobenius (p : Nat.Primes) : ∀ᵐ v ∂placesOver D p, ∃ σ, IsFrobenius p σ ∧ σ⁻¹ * galois (θ (p, v)) ∈ inertia p

open Classical in
def markedLoads (m : PrimePlace L → L.SubspaceFlag) : Nat.Primes →₀ ℝ :=
  if h : {p | ∃ v, m (p, v) ≠ 0}.Finite then .indicator h.toFinset fun p _ => Real.log p / p else 0

variable (D) in
def weighted (s : ℝ) (m : PrimePlace L → L.SubspaceFlag) : L.SubspaceFlag := average D (markedLoads m) s m

def Frobenius.avg (T : Frobenius D Z) (m : Z → L.SubspaceFlag) (t : ℝ) (z : Z) : L.SubspaceFlag :=
  weighted D (Real.exp (Z.pos z - t)) fun ω => m (T.θ ω * z⁻¹)

variable (Z) in
def unitBand (ξ : ℝ) : Set Z := Z.pos ⁻¹' Ico ξ (ξ + 1)

structure IsNarrow (κ : Z → ℝ) (δ : Z → Controls ℓ → UnitAddCircle) : Prop where
  measurable_strength : Measurable κ
  nonneg (ζ) : 0 ≤ κ ζ
  bounded : ∃ B, ∀ ζ, κ ζ ≤ B ∧ (κ ζ ≠ 0 → |Z.pos ζ| ≤ B)
  measurable_shift (x) : Measurable (δ · x)
  finitary : ∃ K : Finset ℕ, ∀ ζ, DependsOn (δ ζ) K

def IsLocallyBounded {E : Type*} [Norm E] (φ : Z → E) : Prop := ∀ B, ∃ C, ∀ ζ, |Z.pos ζ| ≤ B → ‖φ ζ‖ ≤ C

namespace Frobenius
variable (T : Frobenius D Z) (c : Lead R) (b : Z → Fin s → ℤ_[ℓ])

def energy (N : ℕ) (κ : Z → ℝ) (δ : Z → Controls ℓ → UnitAddCircle) (n : ℕ) (z : Z) : ℝ :=
  ‖T.avg (fun ζ => κ ζ • c.mark N n (b ζ) (δ ζ)) 0 z‖ ^ 2

def coherence (N : ℕ) (κ : Z → ℝ) (δ : Z → Controls ℓ → UnitAddCircle) : ℝ :=
  limUnder atTop fun n => limUnder atTop fun ξ => ∫ z in unitBand Z ξ, T.energy c b N κ δ n z

structure Slides (φ : Z → ℝ) : Prop where
  measurable : Measurable φ
  bounded : IsLocallyBounded φ
  coherence_eq {N κ δ} {u : Controls ℓ → ℝ} : 0 < N → IsNarrow κ δ → Finitary u →
    T.coherence c b N κ (fun ζ x => δ ζ x + ↑(u x * φ ζ)) = T.coherence c b N κ δ

end GaussianFoundations.SlidingFunctions.Frobenius
