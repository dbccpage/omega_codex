import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Weights
import Mathlib.Data.Fin.Tuple.NatAntidiagonal

noncomputable section
namespace SteinbergRankThree.Casimir
open scoped NNReal
open Half Finset

abbrev TernaryMonomialExponent (n : ℕ) := {e : Fin 3 → ℕ // ∑ a, e a = n}

instance (n) : Fintype (TernaryMonomialExponent n) := .subtype (Nat.antidiagonalTuple 3 n) fun _ => Nat.mem_antidiagonalTuple

abbrev Mono {ι : Type} (d : ι → ℕ) := ∀ j, TernaryMonomialExponent (d j)

variable [Datum] {ι : Type} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}

def mono (e : Mono d) (y : ι → Hs) : Cl := ∏ j, ∏ a, (y j).vec a ^ (e j).1 a

structure Echelon (α : Type) [DecidableEq α] where
  bad : Finset α
  row : Matrix α α ℚ_[ℓ]
  integral (i e) : ‖row i e‖₊ ≤ 1
  row_bad : ∀ i ∈ bad, row i = 0
  row_good (i) : ∀ e ∉ bad, row i e = if i = e then 1 else 0

def SlowRows (A : Echelon (Mono d)) (t : ℝ) : Prop := ∀ i (z : Hs) (y : ι → Hs),
  ‖∑ e, A.row i e • mono e y‖₊ ^ 3 * ∏ j, canon (y j) ^ d j ≤ height z ^ t * ∏ j, spread z (y j) ^ (3 * d j)

def SmallAt (P : Mono d → Cl) (z : Hs) (K : ℝ≥0) : Prop :=
  ∀ y : ι → Hs, (∀ j, spread z (y j) = 1) → ‖∑ e, P e * mono e y‖₊ ^ 3 * ∏ j, canon (y j) ^ d j ≤ K

def SlowDuals (A : Echelon (Mono d)) (t : ℝ) : Prop :=
  ∀ P z K, SmallAt P z K → ∀ i, ‖∑ e, A.row i e • P e‖₊ ^ 3 ≤ K * height z ^ t

def HasRows : Prop := ∀ h : ℝ, 0 < h → ∃ M, ∀ (ι : Type) [Fintype ι] [DecidableEq ι], M ≤ Fintype.card ι → ∀ (n : ℕ) (d : ι → ℕ), (∀ j, d j ≤ n) →
  ∃ A : Echelon (Mono d), #A.bad ≤ h * Fintype.card (Mono d) ∧ SlowRows A (h * Fintype.card ι * n)

def HasDuals : Prop := ∀ h : ℝ, 0 < h → ∃ M, ∀ (ι : Type) [Fintype ι] [DecidableEq ι], M ≤ Fintype.card ι → ∀ (n : ℕ) (d : ι → ℕ), (∀ j, d j ≤ n) →
  ∃ A : Echelon (Mono d), #A.bad ≤ h * Fintype.card (Mono d) ∧ SlowDuals A (h * Fintype.card ι * n)

end SteinbergRankThree.Casimir
