import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.NefWeights

noncomputable section
namespace SteinbergRankThree.Half
open scoped NNReal MatrixGroups Topology
open Function Set Filter

variable [Datum]

def slash (n : ℕ) (γ : GL (Fin 3) ℚ_[ℓ]) (f : Hs → Cl) (z : Hs) : Cl := (algebraMap _ Cl γ.1.det / z.factor γ ^ 3) ^ n * f (γ • z)

def logForm (γ : GL (Fin 3) ℚ_[ℓ]) (z : Hs) : Cl := algebraMap _ Cl γ.1.det * ∏ i, (z.form (γ i))⁻¹

def canon (z : Hs) : ℝ≥0 := ⨆ γ, ‖logForm γ z‖₊

def spread (y z : Hs) : ℝ≥0 := (⨆ a, ‖y.form a / z.form a‖₊) * ⨆ a, ‖z.form a / y.form a‖₊

def gap (y z : Hs) : ℝ≥0 :=
  (⨆ γ : GL (Fin 3) ℚ_[ℓ] × GL (Fin 3) ℚ_[ℓ], ‖logForm γ.1 y * logForm γ.2 z - logForm γ.2 y * logForm γ.1 z‖₊) / (canon y * canon z)

def chamber : Set Hs :=
  {z | (∀ a i, ‖a i • z.vec i‖₊ ≤ ‖z.form a‖₊) ∧ (ℓ : ℝ≥0)⁻¹ ≤ ‖z.vec 0‖₊ ∧ ‖z.vec 0‖₊ ≤ ‖z.vec 1‖₊ ∧ ‖z.vec 1‖₊ ≤ 1}

def Hs.IsVertex (z : Hs) : Prop := ∃ γ : GL (Fin 3) ℚ_[ℓ], γ • z ∈ region Hs 0

def peak : Hs → Cl := fun z => (z.vec 0 * z.vec 1 * (z.vec 0 + z.vec 1) * (z.vec 1 + 1) * (z.vec 0 + ℓ))⁻¹

def decayingWeightFunction : Hs → Cl := fun z => (z.vec 0 * z.vec 1 * (z.vec 0 + z.vec 1) * (z.vec 1 + 1) * (z.vec 0 + z.vec 1 + 1))⁻¹

end SteinbergRankThree.Half
