import Mathlib

namespace Maass.HardSubspace₂
open scoped ENNReal

abbrev Bits (n : ℕ) := Fin n → Bool

abbrev Letters (ι : Type) := Set (Matrix ι ι ℤ × ℕ)

namespace Letters
variable {ι : Type} [Fintype ι] [DecidableEq ι] (T : Letters ι)

inductive Word : Matrix ι ι ℤ → ℕ → Prop
  | one : Word 1 0
  | mul {g w l m} : (g, l) ∈ T → Word w m → Word (g * w) (l + m)

noncomputable def mass : ℝ≥0∞ := ∑' w : {w : Matrix ι ι ℤ × ℕ | T.Word w.1 w.2}, 2⁻¹ ^ w.1.2

def Spans : Prop := ∀ i j, ∃ l, T.Word (.single i j 1) l

def onSite {S : Type} [Fintype S] [DecidableEq S] (s : S) (g : Matrix ι ι ℤ) : Matrix (S → ι) (S → ι) ℤ :=
  .of fun x y => if ∀ t ≠ s, x t = y t then g (x s) (y s) else 0

def power (N : ℕ) : Letters (Fin N → ι) := {p | ∃ s g, (g, p.2) ∈ T ∧ p.1 = onSite s g}

end Letters
end Maass.HardSubspace₂
