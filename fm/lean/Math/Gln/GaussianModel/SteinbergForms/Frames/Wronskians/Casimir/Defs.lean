import Gln.GaussianModel.SteinbergForms.HalfSpace.Building.Chamber
import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Casimir.IntegralBases
import Mathlib.Data.Fin.Tuple.NatAntidiagonal

noncomputable section
namespace SteinbergForms.Lam.Casimir
variable {𝔪 : ℕ}
open scoped NNReal
open SteinbergRankThree.Half Finset

abbrev MonomialExponent₂ (𝔪 n : ℕ) := {e : Fin (𝔪 + 1) → ℕ // ∑ a, e a = n}

instance (n) : Fintype (MonomialExponent₂ 𝔪 n) := .subtype (Nat.antidiagonalTuple _ n) fun _ => Nat.mem_antidiagonalTuple

abbrev Mono (𝔪 : ℕ) {ι : Type} (d : ι → ℕ) := ∀ j, MonomialExponent₂ 𝔪 (d j)

variable [SteinbergRankThree.Datum] {ι : Type} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}

def mono (e : Mono 𝔪 d) (y : ι → Hs 𝔪) : Cl := ∏ j, ∏ a, (y j).vec a ^ (e j).1 a

export SteinbergRankThree.Casimir (Echelon exists_echelon)

def SlowRows (A : Echelon (Mono 𝔪 d)) (t : ℝ) : Prop := ∀ i (z : Hs 𝔪) (y : ι → Hs 𝔪),
  ‖∑ e, A.row i e • mono e y‖₊ ^ (𝔪 + 1) * ∏ j, canon (y j) ^ d j ≤ height z ^ t * ∏ j, spread z (y j) ^ ((𝔪 + 1) * d j)

def SmallAt (P : Mono 𝔪 d → Cl) (z : Hs 𝔪) (K : ℝ≥0) : Prop :=
  ∀ y : ι → Hs 𝔪, (∀ j, spread z (y j) = 1) → ‖∑ e, P e * mono e y‖₊ ^ (𝔪 + 1) * ∏ j, canon (y j) ^ d j ≤ K

def SlowDuals (A : Echelon (Mono 𝔪 d)) (t : ℝ) : Prop :=
  ∀ P z K, SmallAt P z K → ∀ i, ‖∑ e, A.row i e • P e‖₊ ^ (𝔪 + 1) ≤ K * height z ^ t

def HasRows (𝔪 : ℕ) : Prop := ∀ h : ℝ, 0 < h → ∃ M, ∀ (ι : Type) [Fintype ι] [DecidableEq ι], M ≤ Fintype.card ι → ∀ (n : ℕ) (d : ι → ℕ), (∀ j, d j ≤ n) →
  ∃ A : Echelon (Mono 𝔪 d), #A.bad ≤ h * Fintype.card (Mono 𝔪 d) ∧ SlowRows A (h * Fintype.card ι * n)

def HasDuals (𝔪 : ℕ) : Prop := ∀ h : ℝ, 0 < h → ∃ M, ∀ (ι : Type) [Fintype ι] [DecidableEq ι], M ≤ Fintype.card ι → ∀ (n : ℕ) (d : ι → ℕ), (∀ j, d j ≤ n) →
  ∃ A : Echelon (Mono 𝔪 d), #A.bad ≤ h * Fintype.card (Mono 𝔪 d) ∧ SlowDuals A (h * Fintype.card ι * n)

end SteinbergForms.Lam.Casimir
