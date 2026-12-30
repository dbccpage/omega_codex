import Mathlib

namespace RamanujanBound.HardFields

open Kronecker

variable (K : Type) [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]

variable (ι) in
def exchange (d : Type) [DecidableEq d] : Matrix (ι × ι × d) (ι × ι × d) K :=
  .of fun a b => if a = (b.2.1, b.1, b.2.2) then 1 else 0

def IsFar (ε : ℝ) (𝓛 : Finset (Matrix ι ι ℤ)) : Prop :=
  ∀ (d : Type) [Fintype d] [DecidableEq d] [Nonempty d], ∃ f : MvPolynomial ((ι × ι × d) × ι × ι × d) K,
    f.eval (fun a => exchange K ι d a.1 a.2) ≠ 0 ∧
    ∀ (α : Matrix ι ι ℤ → Matrix (ι × d) (ι × d) K) (E : Matrix (ι × ι × d) (ι × ι × d) K),
      (E.rank : ℝ) ≤ ε * Fintype.card (ι × ι × d) → f.eval (fun a => (∑ w ∈ 𝓛, w.map (Int.cast : ℤ → K) ⊗ₖ α w + E) a.1 a.2) = 0

def ShortWords : Prop :=
  ∃ c > (0 : ℝ), ∃ᶠ n : ℕ in Filter.atTop, ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (q : ℕ) (𝓛 : Finset (Matrix ι ι ℤ)),
    Fintype.card ι = 2 ^ q → n ≤ q → q ≤ 2 * n → (𝓛.card : ℝ) ≤ 2 ^ (c * √n) → IsFar K c 𝓛

end RamanujanBound.HardFields
