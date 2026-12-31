import Gln.GaussianModel.AllRanks.Chain.Structure
import Gln.GaussianModel.AllRanks.Chain.Tube
import Gln.GaussianModel.AllRanks.Chain.Blocks.Graph

noncomputable section
namespace FormsAsCovers.Blur.Hodge
open Grand Chain 𝔸 MeasureTheory Set Real
variable {n : ℕ}

structure IsTheta (φ : Test (Fin n) ℝ) : Prop where
  even (x) : φ (-x) = φ x
  nonneg (x) : 0 ≤ φ x
  mirror_nonneg (ξ) : 0 ≤ Test.mirror φ ξ

variable (n) in
def bell : Test (Fin n) ℝ := .cell (Blocks.exists_gaussian (κ := Fin n) pi_pos).choose 0 1

def widen (R : ℝ) : Test (Fin n) ℝ →ₗ[ℝ] Test (Fin n) ℝ := if h : R = 0 then .id else Test.dilate (idele (.mk0 R h) 1)

def spread (R : ℝ) (φ : Test (Fin n) ℝ) : Test (Fin n) ℝ := (R ^ n)⁻¹ • widen R φ

variable (n) in
def factor (a : ℕ) : ℝ := (∑' j : ℕ, ((2 ^ j : ℝ) ^ a)⁻¹ * (((2 ^ j : ℝ) ^ n)⁻¹ + 1))⁻¹

variable (n) in
def term (a j : ℕ) : Test (Fin n) ℝ := (factor n a * ((2 ^ j : ℝ) ^ a)⁻¹) • (spread (2 ^ j) (bell n) + Test.mirror (spread (2 ^ j) (bell n)))

variable (c : Chain n)

structure IsProper : Prop where
  sharp : c.z = 0
  sharp' : c.mirror.z = 0
  outside : ¬c.InTube

structure IsGeneric [HasField n] : Prop where
  fixed : c.IsFixed
  anomaly (k) : c.anomaly k = 0
  anomaly' (k) : c.mirror.anomaly k = 0
  outside : ¬c.InTube

def edge : ℝ := sInf {s | ¬c.Atomic s}

def tail : Measure (Fin n → 𝔸) := (c.fwd.early (edge c)).restrict {x | real x ≠ 0}

def middle : Measure (Fin n → 𝔸) := c.fwd.green (edge c) (-edge c.mirror)

def divisor (φ : Test (Fin n) ℝ) : ℝ := (∫ x, φ x ∂tail c) + (∫ x, φ x ∂middle c) + ∫ x, Test.mirror φ x ∂tail c.mirror

def period (φ : Test (Fin n) ℝ) : ℝ := c.upto (edge c) φ - ∫ x, φ x ∂tail c

def omega : ℝ := period c (origin n)

def height (a : ℕ) (c : Chain n) : ℝ := ∑' j, divisor c (term n a j)

def shortTime (R : ℝ) : ℝ := volume.real {t | t ∈ c.times 1 ∧ ∃ x ∈ c.group 1 t, x ≠ 0 ∧ x ∈ box R 1}

end FormsAsCovers.Blur.Hodge
