/-!
# Twenty-fifth seed: the deciding around-sums number `C(n - 1, 2)`

Pin: `dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
Sources: `paper/twentyfifth/paper.md` (the rank `C(n - 1, 2)`),
`research/twentyfifth/reading_the_seed.md`, `lean4/Twentyfifth` is absent from the pin;
the count is the paper's rank claim. `lean4` under the pin has no `Twentyfifth/` tree.
The integer-table blindness and cone claims of `lean4_core` are not restated here.

Task: decide whether an antisymmetric excess on `n` terms is an exact gradient,
using around-sums of triples that contain the basepoint `0`.
Comparison class: triples `(0, a, b)` with `0 < a < b < n`, one for each pair among the other `n - 1` terms.
Cost measure: the number of those triples. It equals `C(n - 1, 2)`.
A gradient has every around-sum equal to zero. The spike on the edge `(a, b)` has around-sum `1`
on `(0, a, b)` and `0` on every other basepoint triple, so deleting that triple leaves the spike
looking like a gradient. The full family is the least deciding set of this shape: its cost is the binomial count.
Core Lean only. No Mathlib, no proof placeholder, no declared postulate.
-/

set_option autoImplicit false

namespace WitnessedDifference.H3AccountTwentyfifth

def binom (n k : Nat) : Nat :=
  match k with
  | 0 => 1
  | k + 1 =>
    match n with
    | 0 => 0
    | n + 1 => binom n k + binom n (k + 1)

/-- Pairs `a < b` among `n` terms. -/
def pairCount : Nat → Nat
  | 0 => 0
  | n + 1 => pairCount n + n

theorem binom_one : ∀ n, binom n 1 = n
  | 0 => rfl
  | n + 1 => by
    have h : binom (n + 1) 1 = binom n 0 + binom n 1 := rfl
    rw [h, binom_one n]
    have h0 : binom n 0 = 1 := by simp [binom]
    omega

theorem pairCount_eq_binom : ∀ n, pairCount n = binom n 2
  | 0 => rfl
  | n + 1 => by
    rw [pairCount, pairCount_eq_binom n]
    have h : binom (n + 1) 2 = binom n 1 + binom n 2 := rfl
    rw [h, binom_one n]
    omega

def spike (a b i j : Nat) : Int :=
  if i = a ∧ j = b then 1 else 0

def grad (g : Nat → Int) (i j : Nat) : Int := g j - g i

def hol (e : Nat → Nat → Int) (x y z : Nat) : Int :=
  e x y + e y z - e x z

theorem gradient_hol_zero (g : Nat → Int) (x y z : Nat) :
    hol (grad g) x y z = 0 := by
  unfold hol grad
  omega

theorem hol_spike_self (a b : Nat) (ha : 0 < a) (_hab : a < b) :
    hol (spike a b) 0 a b = 1 := by
  unfold hol spike
  have n0a : ¬ (0 = a ∧ a = b) := fun h => Nat.ne_of_lt ha h.1
  have n0b : ¬ (0 = a ∧ b = b) := fun h => Nat.ne_of_lt ha h.1
  rw [if_neg n0a, if_pos ⟨rfl, rfl⟩, if_neg n0b]
  omega

theorem hol_spike_other (a b c d : Nat) (ha : 0 < a) (_hc : 0 < c) (_hd : c < d)
    (hne : (a, b) ≠ (c, d)) : hol (spike a b) 0 c d = 0 := by
  unfold hol spike
  have n0c : ¬ (0 = a ∧ c = b) := fun h => Nat.ne_of_lt ha h.1
  have n0d : ¬ (0 = a ∧ d = b) := fun h => Nat.ne_of_lt ha h.1
  have ncd : ¬ (c = a ∧ d = b) := fun h => hne (Prod.ext h.1.symm h.2.symm)
  rw [if_neg n0c, if_neg ncd, if_neg n0d]
  omega

theorem spike_not_gradient (a b : Nat) (ha : 0 < a) (hab : a < b) :
    ¬ ∃ g : Nat → Int, ∀ i j, spike a b i j = grad g i j := by
  intro ⟨g, hg⟩
  have h1 := hol_spike_self a b ha hab
  have h0 := gradient_hol_zero g 0 a b
  have he : hol (spike a b) 0 a b = hol (grad g) 0 a b := by
    unfold hol
    rw [hg 0 a, hg a b, hg 0 b]
  omega

theorem dropped_pair_misses_spike (a b c d : Nat) (ha : 0 < a) (hab : a < b)
    (hc : 0 < c) (hd : c < d) (hne : (a, b) ≠ (c, d)) :
    hol (spike a b) 0 c d = 0 ∧ hol (spike a b) 0 a b = 1 :=
  ⟨hol_spike_other a b c d ha hc hd hne, hol_spike_self a b ha hab⟩

/-- The cost of the basepoint deciding family on `n` terms. -/
theorem deciding_cost (n : Nat) : pairCount (n - 1) = binom (n - 1) 2 :=
  pairCount_eq_binom (n - 1)

theorem four_term_cost : pairCount 3 = 3 ∧ binom 3 2 = 3 := by
  decide

end WitnessedDifference.H3AccountTwentyfifth
