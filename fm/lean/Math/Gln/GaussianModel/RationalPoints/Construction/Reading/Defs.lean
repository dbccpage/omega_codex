import Gln.GaussianModel.RationalPoints.Construction.Reading.DivisiblePoints
import Gln.GaussianModel.RationalPoints.Construction.Reading.InvariantSubspaces
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Defs
import Gln.GaussianModel.RationalPoints.Isotropic.JointLaw

noncomputable section
namespace GaussianFoundations.Points.Construction
open Lin.Sub Zeros MeasureTheory Galois ComplexConjugate
open scoped ComplexOrder
variable {Z : Flow} {S : Spectrum Z} {k : Type} [Field k] [Ground k] {ι σ τ E U X : Type} [Finite ι] [Fintype σ] [Fintype τ] [Variety k X]
  [AddCommGroup E] [Module ℝ E] [ShiftRightModule S E] [AddCommGroup U] [Module ℝ U] [ShiftRightModule S U] {K : Lin} [Ranked K] [Module k K.M] [Linear k K]

structure FlatSheaf.Exact (W : FlatSheaf k U K) (x : U) (P : LPoint X K) : Prop where
  fin : P.In (W.Fin x)
  ht_eq {ι κ : Type} [Finite ι] [Finite κ] (f : Matrix κ ι k) {A : X → Submodule k (ι → k)} {B} : Subbundle A → Subbundle B →
    (∀ p, (A p).map (actₗ k f) = B p) → W.ht x (P A) = W.ht x (P A ⊓ scalarKer f) + W.ht x (P B)

structure FlatSheaf.IsStep (W : FlatSheaf k U K) (x : U) (A : K.Sub (_root_.Fin 2)) (s : ℝ) (G : K.Sub Unit) : Prop where
  h1_sub : W.h1 x ⊥ (A ⊓ G.pow _) s = 0
  h0_sub : W.h0 x (A ⊓ G.pow _) (G.pow _) (-s) = 0
  h0_quot : W.h0 x (A ⊓ G.pow _) A s = 0
  h1_quot : W.h1 x (A ⊔ G.pow _) ⊤ (-s) = 0

variable (σ) in
@[ext] structure FlatSheafReading (W : FlatSheaf k (Fin 2 → E) K) extends Divisible k (Fin 2 × σ) K where
  fin_line (H j x) : W.Fin x (div H fun p => line (p j))
  axis (H i j) {x} : x i = 0 → W.Neutral x (div H fun p => line (p (i, j)))
  diag (H j) {x} : x 0 = x 1 → W.Neutral x (div H fun p => line (p (0, j) - p (1, j)))

def rowHeight (a : σ → GaussianInt) (m : Matrix σ σ ℂ) : ℝ := (∑ j, ∑ l, conj (a j : ℂ) * (a l : ℂ) * m j l).re

namespace FlatSheafReading
variable {W : FlatSheaf k (Fin 2 → E) K}

def ofPair (y : Divisible k (Fin 2) K) (fin : ∀ H i x, W.Fin x (y.div H fun p => line (p i)))
    (axis : ∀ H i x, x i = 0 → W.Neutral x (y.div H fun p => line (p i)))
    (diag : ∀ H x, x 0 = x 1 → W.Neutral x (y.div H fun p => line (p 0 - p 1))) : FlatSheafReading Unit W where
  toDivisible := y.map fun p j => p j.1
  fin_line H j x := by rw [Divisible.map_div, LPoint.map_apply _ _ (Subbundle.line.comp _)]; exact fin H j.1 x
  axis H i j x h := by rw [Divisible.map_div, LPoint.map_apply _ _ (Subbundle.line.comp _)]; exact axis H i x h
  diag H j x h := by rw [Divisible.map_div, LPoint.map_apply _ _ (Subbundle.line.comp _)]; exact diag H x h

variable (y : FlatSheafReading σ W)

theorem fin (H x) : (y.div H).In (W.Fin x) := ⟨by simp, fun j => y.fin_line H j x⟩

def point (H : ℕ+) (i : Fin 2) (a : σ → GaussianInt) : Point k K := (y.div H).point fun p => M.row a fun j => p (i, j)

structure Invariant (G : K.Sub Unit) : Prop where
  neutral (x) : W.Neutral x G
  preserves (H) : (y.div H).Preserves G

structure Labelled (u : E) (g : Label K (Matrix σ σ ℂ)) : Prop where
  invariant (B) : y.Invariant (g B)
  posSemidef : ∀ᵐ m ∂g.law, m.PosSemidef
  step (H i a s) : W.IsStep (Pi.single i u) (y.point H i a pencil) s (g {m | rowHeight a m ≤ (H : ℝ) ^ 2 * s})

end FlatSheafReading
end GaussianFoundations.Points.Construction
