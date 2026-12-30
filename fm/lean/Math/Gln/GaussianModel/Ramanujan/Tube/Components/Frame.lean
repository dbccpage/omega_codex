import Mathlib

noncomputable section
namespace RamanujanBound.Tube
open Matrix
variable {ι S T : Type} [Fintype ι] [DecidableEq ι] [CommRing S] [CommRing T]

def Keeps (I : Finset ι) (M : Matrix ι ι S) : Prop := ∀ i ∉ I, ∀ j ∈ I, M i j = 0

namespace Keeps
variable {I : Finset ι} {M N : Matrix ι ι S} {A : GL ι S}

theorem iff : Keeps I M ↔ M.BlockTriangular fun i => decide (i ∉ I) := by simp only [Keeps, BlockTriangular, Bool.lt_iff]; grind
theorem one : Keeps I (1 : Matrix ι ι S) := iff.2 blockTriangular_one
theorem mul (h : Keeps I M) (h' : Keeps I N) : Keeps I (M * N) := iff.2 ((iff.1 h).mul (iff.1 h'))
theorem inv (h : Keeps I A.1) : Keeps I A⁻¹.1 :=
  have := A.invertible
  coe_units_inv A ▸ iff.2 (blockTriangular_inv_of_blockTriangular (iff.1 h))
theorem map (h : Keeps I M) {f : S → T} (z : f 0 = 0) : Keeps I (M.map f) := fun i a j b => by simp [h i a j b, z]
end Keeps

variable {m : ℕ} (r r' : ℕ) (I : Finset (Fin (m + 1)))

variable (S) in
@[ext] structure Frame where
  A : GL (Fin (m + 1)) S
  B : GL (Fin (m + 1)) S
  upper : Keeps (insert 0 I) (B⁻¹.1 * A.1.map (· ^ r))
  lower : Keeps I (A⁻¹.1 * B.1.map (· ^ r'))

namespace Frame
variable {r r' I} (w w' : Frame S r r' I)

@[simps] def map (f : S →+* T) : Frame T r r' I where
  A := .map f w.A
  B := .map f w.B
  upper := by convert w.upper.map f.map_zero; rw [← map_inv]; ext; simp [-map_inv, -coe_units_inv, mul_apply]
  lower := by convert w.lower.map f.map_zero; rw [← map_inv]; ext; simp [-map_inv, -coe_units_inv, mul_apply]

structure Same : Prop where
  A : Keeps I (w.A⁻¹ * w'.A).1
  A' : Keeps (insert 0 I) (w.A⁻¹ * w'.A).1
  B : Keeps I (w.B⁻¹ * w'.B).1
  B' : Keeps (insert 0 I) (w.B⁻¹ * w'.B).1

def factor {k : Type} [Field k] (w w' : Frame k r r' I) : k := (w.B⁻¹ * w'.B).1 0 0 / (w.A⁻¹ * w'.A).1 0 0

def Splits (t : Fin (m + 1)) : Prop := ∀ i ≠ t, (w.A.1 i t = 0 ∧ w.A.1 t i = 0) ∧ w.B.1 i t = 0 ∧ w.B.1 t i = 0

end Frame
end RamanujanBound.Tube
