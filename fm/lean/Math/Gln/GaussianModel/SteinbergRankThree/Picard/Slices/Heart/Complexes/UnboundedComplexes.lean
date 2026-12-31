import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.StabilityConditions.Defs

namespace SteinbergRankThree.Picard.Slices.Cubes
open Triangles

variable (C ι : Type) [Triangles C]

structure Betti where
  r : ℤ → C → ℝ
  r_zero (n) : r n zero = 0
  r_shift (n E) : r n (shift E) = r (n + 1) E
  long {A E Q} : Tri A E Q → ∃ δ : ℤ → ℝ, ∀ n, 0 ≤ δ n ∧ δ n ≤ r n Q ∧ r n E + δ n + δ (n - 1) = r n A + r n Q

variable [Fintype ι] [DecidableEq ι] [AddAction (ι → ℤ) C]

structure Loose extends Betti C where
  tri {A E Q : C} (a : ι → ℤ) : Tri A E Q → Tri (a +ᵥ A) (a +ᵥ E) (a +ᵥ Q)
  shift_vadd (a : ι → ℤ) (E : C) : shift (a +ᵥ E) = a +ᵥ shift E
  vadd_zero (a : ι → ℤ) : a +ᵥ (zero : C) = zero
  euler (k : ι) (E : C) : ∃ D, Tri E D E ∧ Tri ((-Pi.single k 1 : ι → ℤ) +ᵥ E) D ((Pi.single k 1 : ι → ℤ) +ᵥ E)
  cut (m : ℤ) (E : C) : ∃ A Q, Tri A E Q ∧ ∀ c n, (m < n → r n ((corner c : ι → ℤ) +ᵥ A) = 0) ∧ (n ≤ m → r n ((corner c : ι → ℤ) +ᵥ Q) = 0)
  halves (k : ι) (E : C) : ∃ A Q, Tri A E Q ∧ ∀ c n, (k ∉ c → r n ((corner c : ι → ℤ) +ᵥ A) = 0) ∧ (k ∈ c → r n ((corner c : ι → ℤ) +ᵥ Q) = 0)

variable {C ι}

structure Loose.IsModule (O : Loose C ι) (D : ι → ℕ) (Y : (ι → ℕ) → C) (r : (ι → ℕ) → ℝ) (η : ℝ) : Prop where
  r_eq (c) : O.r 0 ((corner c : ι → ℤ) +ᵥ Y 0) = r (corner c)
  pure (a c) {n} : n ≠ 0 → O.r n ((corner c : ι → ℤ) +ᵥ Y a) = 0
  step {a b k} : a + Pi.single k 1 = b → b + 1 ≤ D →
    ∃ N, Tri ((Pi.single k 1 : ι → ℤ) +ᵥ Y a) (Y b) N ∧ ∀ c s, ∑ n ∈ s, O.r n ((corner c : ι → ℤ) +ᵥ N) ≤ η

end SteinbergRankThree.Picard.Slices.Cubes
