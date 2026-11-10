/-!
# Finite commutator trace obstruction, all dimensions

Source: 19L57G1 at revision 217130a61a1c591d42f746f7508ffa27b6f7b03b, path
`research/p208c_commutator_tomography/lean/CommutatorTomography.lean`
(`trace_matMul_comm`, `trace_commutator_zero`, `trace_scalar_identity`,
`commutator_trace_obstruction`, with its hand-rolled list-sum lemmas `sum_add`,
`sum_swap`, `sum_const`). This module is a Lean 4.33 core-only reconstruction, not a
copy: the sum is a two-argument `lsum` over any list, and the lemmas are restated.

Layer: structural obstruction over the comparison class of all `n x n` matrices with
`Int` entries. It is a trace identity over `Int`. It is not a statement about quantum
mechanics, about Heisenberg's relation as a physical law, or about infinite
dimensional carriers; it is not an operational specification or a performed
witnessing.

Content. `trace_mul_comm` states `Tr(AB) = Tr(BA)` for every `n`;
`trace_commutator` states `Tr(AB - BA) = 0`; `trace_scalar` states `Tr(c I_n) = n * c`.
Hence `no_ccr`: for every `n >= 1` and every `c != 0` there are no `Q`, `P` with
`QP - PQ = c I_n`.

Generalizes the existing 2 x 2 instance
`heisenberg_trace_obstruction` in
`atlas/finite_obstruction_calculus/pregenesis_to_minimal_symbol_systems/lean4/MssnFiniteAlgebra.lean`
(a structure `Mat2x2` and the conclusion `2 * c = 0`). That instance is not edited.
Omega's Python check `code/python/src/wdp/chapters/ch05_quantum_carriers.py`
(`commutator_trace_obstruction`) hardcodes `Tr[A,B] = 0` without building matrices;
this module is the computed version for every `n`.

Admissions, by name:
* `S0_lean_core_host`: Lean 4.33 core as host logic.
* Entries are `Int` only: no field, so no division and no `c` in a field of
  characteristic zero beyond `Int`; the statement is over `Int`.
* Sums run over `List.finRange n` through the module's own `lsum`; `lsum` is a chosen
  readout of "sum over the index set", not an unordered finite sum.

Restated. The source's `Matrix n`, `matMul`, `trace`, `commutator`, `identity` are
kept in meaning; `scalarId n c` is `c I_n` directly (the source multiplies `identity`
by `c`). The obstruction is stated as `¬ ∀ i j, ...` on entries, so no equality of
functions or decidable equality on matrices is needed.

Left out: the source file's microcausality and mutually unbiased basis content (other
slices); any infinite dimensional or operator-algebra statement (OPEN, outside this
module).

Negative fixtures. Both hypotheses of `no_ccr` are needed:
`ccr_dim_zero` (`n = 0`, `c = 1`: the equation holds with no entries) and
`ccr_c_zero` (`c = 0`: an explicit commuting pair satisfies it, with a decided
two-by-two instance `commuting_pair_two`). `commutator_nonzero_two` shows the
commutator itself is not zero in general (a decided 2 x 2 pair whose commutator is
`diag(1, -1)`, trace 0, not scalar). Sanity of the definitions as the usual matrix
product and trace is checked by `product_two` (with a non-symmetric second factor, so a transposed
product is refuted), `trace_product_two`, `trace_swap_two` and `scalarId_two` (the
off-diagonal entries of `c I_n`).

No minimum is claimed, so no task, comparison class or cost applies beyond the class
of `Int` matrices named above.
-/

namespace WitnessedDifference.FiniteCommutatorTrace

/-- Sum of `f` over a list, added from the left. -/
def lsum {α : Type} : List α → (α → Int) → Int
  | [], _ => 0
  | x :: xs, f => f x + lsum xs f

/-- Sum of `f` over the indices `0, ..., n - 1`, in `List.finRange n` order. -/
def fsum (n : Nat) (f : Fin n → Int) : Int := lsum (List.finRange n) f

/-- Square `Int` matrices of size `n`. -/
def Mat (n : Nat) : Type := Fin n → Fin n → Int

/-- Matrix product: `(A B) i j = sum_k A i k * B k j`. -/
def mul {n : Nat} (A B : Mat n) : Mat n := fun i j => fsum n (fun k => A i k * B k j)

/-- Trace: the sum of the diagonal. -/
def trace {n : Nat} (A : Mat n) : Int := fsum n (fun i => A i i)

/-- Commutator `A B - B A`, entrywise. -/
def comm {n : Nat} (A B : Mat n) : Mat n := fun i j => mul A B i j - mul B A i j

/-- The scalar matrix `c I_n`. -/
def scalarId (n : Nat) (c : Int) : Mat n := fun i j => if i = j then c else 0

/-- The equation `Q P - P Q = c I_n`, entrywise. -/
def IsCCR {n : Nat} (c : Int) (Q P : Mat n) : Prop :=
  ∀ i j, comm Q P i j = scalarId n c i j

/-- Pointwise equal summands give equal sums. -/
theorem lsum_congr {α : Type} (l : List α) (f g : α → Int) (h : ∀ x, f x = g x) :
    lsum l f = lsum l g := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [lsum, h x, ih]

/-- Sums add. -/
theorem lsum_add {α : Type} (l : List α) (f g : α → Int) :
    lsum l (fun x => f x + g x) = lsum l f + lsum l g := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [lsum, ih]; omega

/-- Sums subtract. -/
theorem lsum_sub {α : Type} (l : List α) (f g : α → Int) :
    lsum l (fun x => f x - g x) = lsum l f - lsum l g := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [lsum, ih]; omega

/-- A sum of constant `c` is `length * c`. -/
theorem lsum_const {α : Type} (l : List α) (c : Int) :
    lsum l (fun _ => c) = (l.length : Int) * c := by
  induction l with
  | nil => simp [lsum]
  | cons x xs ih =>
    simp only [lsum, ih, List.length_cons]
    rw [Int.natCast_succ, Int.add_mul, Int.one_mul]
    omega

/-- Swapping the order of a double sum. -/
theorem lsum_swap {α β : Type} (l₁ : List α) (l₂ : List β) (f : α → β → Int) :
    lsum l₁ (fun x => lsum l₂ (fun y => f x y)) =
      lsum l₂ (fun y => lsum l₁ (fun x => f x y)) := by
  induction l₁ with
  | nil =>
    have hz : ∀ (m : List β), lsum m (fun _ => (0 : Int)) = 0 := by
      intro m
      induction m with
      | nil => rfl
      | cons y ys ih => simp only [lsum, ih]; omega
    simp only [lsum]
    exact (hz l₂).symm
  | cons x xs ih =>
    simp only [lsum]
    rw [ih, lsum_add]

/-- `Tr(A B) = Tr(B A)` for every size `n` and all `Int` matrices. -/
theorem trace_mul_comm {n : Nat} (A B : Mat n) : trace (mul A B) = trace (mul B A) := by
  unfold trace mul fsum
  rw [lsum_swap]
  apply lsum_congr
  intro i
  apply lsum_congr
  intro k
  exact Int.mul_comm _ _

/-- `Tr(A B - B A) = 0` for every size `n`. -/
theorem trace_commutator {n : Nat} (A B : Mat n) : trace (comm A B) = 0 := by
  have h : trace (comm A B) = trace (mul A B) - trace (mul B A) := by
    unfold trace comm fsum
    exact lsum_sub _ _ _
  rw [h, trace_mul_comm A B]
  omega

/-- `Tr(c I_n) = n * c`. -/
theorem trace_scalar (n : Nat) (c : Int) : trace (scalarId n c) = (n : Int) * c := by
  unfold trace fsum scalarId
  have h : lsum (List.finRange n) (fun i => if i = i then c else 0) =
      lsum (List.finRange n) (fun _ => c) := lsum_congr _ _ _ (fun i => by simp)
  rw [h, lsum_const, List.length_finRange]

/-- For every `n >= 1` and `c != 0`, no `Int` matrices `Q`, `P` satisfy
`Q P - P Q = c I_n`. Both hypotheses are needed: see `ccr_dim_zero`, `ccr_c_zero`. -/
theorem no_ccr {n : Nat} (hn : 0 < n) {c : Int} (hc : c ≠ 0) (Q P : Mat n) :
    ¬ IsCCR c Q P := by
  intro h
  have h1 : trace (comm Q P) = trace (scalarId n c) := by
    unfold trace fsum
    exact lsum_congr _ _ _ (fun i => h i i)
  rw [trace_commutator, trace_scalar] at h1
  rcases Int.mul_eq_zero.mp h1.symm with h2 | h2
  · omega
  · exact hc h2

/-- Fixture, `n = 0`: the equation holds for `c = 1` (and every pair), so `n >= 1`
cannot be dropped. -/
theorem ccr_dim_zero (Q P : Mat 0) : IsCCR 1 Q P := by
  intro i
  exact i.elim0

/-- Fixture, `c = 0`: any matrix commutes with itself, so `c != 0` cannot be dropped,
for every `n`. -/
theorem ccr_c_zero (n : Nat) (Q : Mat n) : IsCCR 0 Q Q := by
  intro i j
  simp only [comm, scalarId]
  split <;> omega

/-- The explicit two-by-two matrix `[[1, 2], [3, 4]]`. -/
def mA : Mat 2 := fun i j => [[1, 2], [3, 4]][i.val]![j.val]!

/-- The explicit non-symmetric two-by-two matrix `[[0, 1], [2, 1]]`. -/
def mB : Mat 2 := fun i j => [[0, 1], [2, 1]][i.val]![j.val]!

/-- Decided check that `mul` is the usual product: `[[1,2],[3,4]] [[0,1],[2,1]] =
[[4,3],[8,7]]`. Since `mB` is not symmetric, a transposed product `A Bᵀ` would give
`2` at `(0, 0)` and is refuted here. -/
theorem product_two :
    mul mA mB 0 0 = 4 ∧ mul mA mB 0 1 = 3 ∧ mul mA mB 1 0 = 8 ∧ mul mA mB 1 1 = 7 := by
  decide

/-- Decided check that `trace` is the diagonal sum: `Tr([[4,3],[8,7]]) = 11`. -/
theorem trace_product_two : trace (mul mA mB) = 11 := by decide

/-- Decided instance of the main identity at `n = 2`: both traces are 11 (the products differ: `[[3,4],[5,8]]`). -/
theorem trace_swap_two : trace (mul mA mB) = trace (mul mB mA) := by decide

/-- Explicit commuting pair at `n = 2`, `c = 0`: `mA` with itself. -/
theorem commuting_pair_two : IsCCR 0 mA mA := ccr_c_zero 2 mA

/-- Decided: `scalarId 2 5` is `5` on the diagonal and `0` off it, so the off-diagonal
entries of `c I_n` are pinned. -/
theorem scalarId_two :
    scalarId 2 5 0 0 = 5 ∧ scalarId 2 5 1 1 = 5 ∧ scalarId 2 5 0 1 = 0 ∧
      scalarId 2 5 1 0 = 0 := by
  decide

/-- The commutator is not zero in general: `E = [[0,1],[0,0]]`, `F = [[0,0],[1,0]]`
have `E F - F E = diag(1, -1)`, which has trace 0 and is not scalar. -/
def mE : Mat 2 := fun i j => if i.val = 0 ∧ j.val = 1 then 1 else 0

/-- See `mE`. -/
def mF : Mat 2 := fun i j => if i.val = 1 ∧ j.val = 0 then 1 else 0

/-- Decided: the commutator of `mE`, `mF` is `diag(1, -1)`. -/
theorem commutator_nonzero_two :
    comm mE mF 0 0 = 1 ∧ comm mE mF 1 1 = -1 ∧ comm mE mF 0 1 = 0 ∧
      comm mE mF 1 0 = 0 := by
  decide

end WitnessedDifference.FiniteCommutatorTrace
