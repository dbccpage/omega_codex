import Gln.Motives.AbelianVarieties.Shtukas.Galois.Frobenius

noncomputable section
namespace ShtukaTheory
open MeasureTheory Real

namespace Galois

def logSum (S : Finset ℕ) : ℝ := ∑ p ∈ S, log p

theorem logSum_nonneg (S : Finset ℕ) : 0 ≤ logSum S := Finset.sum_nonneg fun _ _ => log_natCast_nonneg _

def window (S : Finset ℕ) (x : ℝ) : Finset ℕ := {p ∈ Finset.Icc ⌈x⌉₊ ⌊exp (1 / 2) * x⌋₊ | p.Prime ∧ p ∉ S}

theorem mem_window {S : Finset ℕ} {x : ℝ} {p : ℕ} :
    p ∈ window S x ↔ p.Prime ∧ p ∉ S ∧ x ≤ p ∧ p ≤ exp (1 / 2) * x := by
  rw [window, Finset.mem_filter, and_comm, and_assoc, Finset.mem_Icc, Nat.ceil_le]
  exact and_congr_right fun h => by rw [Nat.le_floor_iff' h.ne_zero]

def frobShare (A : Set GalQ) (p : ℕ) : ℝ := volume.real {v : AlgebraicPrime | v.p = p ∧ v.frob ∈ A}

end Galois

open Galois in
class Chebotarev : Prop where
  window : ∃ C : ℝ, 1 ≤ C ∧ ∀ (H : Subgroup GalQ) (S : Finset ℕ) (A : Set GalQ) (ε x : ℝ),
    IsOpen (H : Set GalQ) → Unram S H → (∀ g ∈ A, ∀ k ∈ H, g * k ∈ A) → 0 < ε → ε ≤ 1 →
    (C * H.index * (1 + logSum S) / ε) ^ 12 ≤ x →
    |∑ p ∈ Galois.window S x, log p / p * frobShare A p - haar.real A / 2| ≤ ε

end ShtukaTheory
