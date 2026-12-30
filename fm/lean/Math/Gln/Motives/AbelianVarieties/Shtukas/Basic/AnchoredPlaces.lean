import Gln.Motives.AbelianVarieties.Shtukas.PrimesAndReadings.Defs

noncomputable section
namespace ShtukaTheory
open MeasureTheory

@[ext] structure Spot where
  p : ℕ
  g : GalQ

def Spot.pri (v : Spot) : AlgebraicPrime := v.g • AlgebraicPrime.base v.p

def Spot.frob (v : Spot) : GalQ := v.g * (AlgebraicPrime.base v.p).frob * v.g⁻¹

namespace Preworld
variable (W : Preworld)

def mover (v : Spot) (ω : W.Place) : GalQ := W.anchor ω * v.g⁻¹

def anchored (H : Subgroup GalQ) (v : Spot) : Measure W.Place :=
  (H.index : ENNReal) • (W.above v.p).restrict {ω | W.mover v ω ∈ H}

variable {W} {v : Spot} {ω : W.Place}

theorem prime_eq_mover_smul (h : W.char ω = v.p) : W.pri ω = W.mover v ω • v.pri := by
  rw [pri, mover, Spot.pri, ← mul_smul, inv_mul_cancel_right, h]

theorem frob_eq_mover (h : W.char ω = v.p) : W.frob ω = W.mover v ω * v.frob * (W.mover v ω)⁻¹ := by
  rw [frob, mover, Spot.frob, h]; group

end Preworld
end ShtukaTheory
