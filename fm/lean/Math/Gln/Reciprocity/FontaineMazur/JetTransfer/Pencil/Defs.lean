import Gln.Reciprocity.FontaineMazur.JetTransfer.Defs
import Gln.Reciprocity.FontaineMazur.Windows.Defs
import Gln.Reciprocity.FontaineMazur.GrowingRank.PolynomialLine.Defs

open Finset Filter Topology MetricLattice CompleteMetricLattice NumberField IsDedekindDomain Discrete CatZeroCone
open EuclideanCone ModP FontaineMazurTheory.Window
open Real (exp log)
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace FontaineMazurTheory.Transfer

variable {F T : Type} [Field F] [NumberField F] {X : FiltrationCone F} {Λ : DepthSpace} {G : Ground Λ}
  {P : PrimeDepths Λ} {V : FieldDepths P F}

namespace Plane

variable [Registers G] (W : ReceivesPaths X G V) (ℓ : ℕ) [Fact ℓ.Prime]

def seed : SampleSpace → Fin 2 → ZMod ℓ := uniformVariable _

theorem uniform_seed : Uniform (seed ℓ) := uniform_uniformVariable _

def form (c : OnePoint (𝓞 F)) (o : SampleSpace) (_ : Unit) : 𝓞 F :=
  c.elim (seed ℓ o 1).val fun c => (seed ℓ o 0).val + c * (seed ℓ o 1).val

def flat : DigitProfile := .window 1 1 ℓ

def steep : DigitProfile := .onLowDigits 1 ((Profile.ramp ℓ).indicator (Set.Ioc 1 ℓ) measurableSet_Ioc)

variable (X) in
def opposite : X := ((uniform_seed ℓ).exists_isOppositeInfo X).choose

variable (X) in
theorem isOppositeInfo_opposite : IsOppositeInfo (seed ℓ) (opposite X ℓ) :=
  ((uniform_seed ℓ).exists_isOppositeInfo X).choose_spec

def degree : ℝ := (ℓ - 1) / √(2 * Real.pi * log ℓ)

variable (κ : ℝ) (c : OnePoint (𝓞 F))

def w : RealFiltration G.Sub := κ.toNNReal • W.window (fun _ => dilate (log κ) (flat ℓ)) (form ℓ c)

def m : RealFiltration G.Sub := κ.toNNReal • W.window (fun _ => dilate (log κ) (steep ℓ)) (form ℓ c)

def w' : RealFiltration G.Sub := w W ℓ κ c ∔ κ.toNNReal • W.point fun _ => opposite X ℓ

def A : G.Sub := (w' W ℓ κ c).step 0

def B : G.Sub := (w W ℓ κ c).step 0

def HasFamily (𝔩 : HeightOneSpectrum (𝓞 F)) {n : ℝ} (L : Line G.toBundle V n) : Prop :=
  ∀ ⦃κ δ ε : ℝ⦄, 0 < κ → 0 < δ → 0 < ε → ∀ s : Finset (OnePoint (𝓞 F)), ∃ H : G.Sub, ∀ c ∈ s,
    Follows (n / 2) n⁻¹ ε (L.sub c) H (B W ℓ κ c) (w W ℓ κ c) ∧
    Follows (n / 2) n⁻¹ ε (L.sub c) H (B W ℓ κ c) (m W ℓ κ c) ∧
    cod (δ • V 𝔩) H (G.tensor.right (A W ℓ κ c)) ≤ n⁻¹ * (κ * degree ℓ + ε)

end Plane

end FontaineMazurTheory.Transfer
