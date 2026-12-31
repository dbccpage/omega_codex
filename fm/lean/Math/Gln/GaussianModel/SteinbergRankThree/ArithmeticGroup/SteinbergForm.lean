import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.Splitting

noncomputable section

namespace SteinbergRankThree

open GaussianFoundations.Ideles Filter Topology Matrix
open scoped MatrixGroups

section
variable (p : ℕ) [Fact p.Prime]

def maximalAt : Subgroup (GL (Fin 3) ℚ_[p]) := (GeneralLinearGroup.map PadicInt.Coe.ringHom).range

def iwahoriAt : Subgroup (GL (Fin 3) ℚ_[p]) := .closure {k | k ∈ maximalAt p ∧ ∀ i j, i < j → ‖k.1 i j‖ < 1}

def rotationAt : GL (Fin 3) ℚ_[p] := .mkOfDetNeZero !![0, 0, (p : ℚ_[p]); 1, 0, 0; 0, 1, 0] (by simp [det_fin_three, NeZero.ne p])

def adjacentAt (a : ℕ) : SL(3, ℚ_[p]) := ⟨!![0, 1, 0; -1, (a : ℚ_[p]), 0; 0, 0, 1], by simp [det_fin_three]⟩

def minusculeAt (i : ℕ) : GL (Fin 3) ℚ_[p] :=
  .mkOfDetNeZero (diagonal fun j : Fin 3 => if j.1 < i then (p : ℚ_[p]) else 1) <| by
    rw [det_diagonal]; exact Finset.prod_ne_zero_iff.2 fun j _ => by split <;> simp [NeZero.ne p]

variable {p} {V : Type*} [AddCommGroup V]

structure IsHarmonic (f : GL (Fin 3) ℚ_[p] → V) : Prop where
  iwahori (s) : ∀ k ∈ iwahoriAt p, f (s * k) = f s
  rotation (s) : f (s * rotationAt p) = f s
  sum (s) : f s + ∑ a ∈ Finset.range p, f (s * (adjacentAt p a).toGL) = 0

structure HasSatake [Module ℂ V] (f : GL (Fin 3) ℚ_[p] → V) (α : Fin 3 → ℂ) : Prop where
  unramified (s) : ∀ k ∈ maximalAt p, f (s * k) = f s
  sum (s) (i : Fin 4) : ∑ᶠ c ∈ MulAction.orbit (maximalAt p) (minusculeAt p i : _ ⧸ maximalAt p), f (s * c.out) =
    ![1, p * (α 0 + α 1 + α 2), p * (α 0 * α 1 + α 0 * α 2 + α 1 * α 2), α 0 * α 1 * α 2] i • f s

end

variable [Datum]

structure SteinbergForm where
  φ : Addrˣ → GL (Fin 3) ℚ_[ℓ] → ℂ
  ne_zero : φ 1 1 ≠ 0
  norm_le (h s) : ‖φ h s‖ ≤ 1
  uniform : ∀ ε > 0, ∀ᶠ k in 𝓝 1, ∀ h s, ‖φ (h * k) s - φ h s‖ ≤ ε
  left (δ h s) : φ (unitAddr δ * h) (unitMat δ * s) = φ h s
  harmonic (h) : IsHarmonic (φ h)
  ω : Scalˣ →ₜ* Circle
  centre (z h s) : φ (central z * h) s = ω z * φ h s
  N : ℕ
  N_ne_zero : N ≠ 0
  right (h s) : ∀ k ∈ level N, φ (h * k) s = φ h s
  α : Place E → Fin 3 → ℂ
  satake : ∀ᶠ v in cofinite, ∀ (p : ℕ) [Fact p.Prime] (e : Split ℚ_[p]), e.IsAt v → e.Integral → ∀ h s, HasSatake (fun m => φ (h * e.gl m) s) (α v)

end SteinbergRankThree
