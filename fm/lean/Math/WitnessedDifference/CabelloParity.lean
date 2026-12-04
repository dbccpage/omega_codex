/-!
# Cabello 18-ray parity obstruction

Source: 19L57G1 at revision 217130a, path
`research/p208b_contextuality_nonlocality/lean/ContextualityNonlocality.lean`
(`all_contexts_orthogonal`, `all_rays_degree_two`, `total_eq_twice_ray_sum`,
`cabello_valuation_obstruction`). The source imports `Lean`, checks orthogonality and
degree on a `List Nat` table, and then states the parity theorem on nine separately
restated `List (Fin 18)` contexts, so nothing tied the parity step to the checked table.
This module is a Lean 4.33 core-only reconstruction with no import: one ray table
`ray`, one context table `context`, and every theorem below reads those two.

Layer: structural obstruction over a stated finite class. The class is all valuations
`v : Fin 18 → Nat`; the obstruction is that none of them gives every one of the nine
contexts the sum `1`. This is a finite combinatorial statement only. It is not a
Born-rule statement, not a Gleason-type statement, and says nothing about any
probability assignment beyond `Nat` valuations.

Content. Each context is four distinct, pairwise orthogonal rays under the integer dot
product (`all_contexts_orthogonal`, `contexts_distinct`), and each ray lies in exactly
two contexts (`all_rays_degree_two`). Double counting (`double_count`) states that the
sum over contexts of the context sums is the sum over rays of degree times value, for
any context table; with degree two everywhere this gives `total_eq_twice_ray_sum`.
Nine contexts each summing to `1` would make the even number `2 * raySum v` equal `9`
(`cabello_valuation_obstruction`).

Admissions, by name:
* `S0_lean_core_host`: Lean 4.33 core as host logic.
* `cabello_table_supplied`: the 18 ray coordinates in `{-1, 0, 1}^4` and the 9 contexts
  are supplied as data (Cabello, Estebaranz, Garcia-Alcaine 1996); they are checked
  here, not derived.
* `nat_valuations`: valuations are `Nat`-valued; no `{0,1}` restriction is needed for the
  parity step.

Negative fixtures, decided: `dropped_context_breaks_degree` removes context 8 and finds
ray 6 at degree 1; `dropped_context_valuation` gives an explicit valuation (value 1 on
rays 9, 10, 15, 16, 17) with every one of the remaining eight context sums equal to 1, so
the obstruction needs all nine contexts.

Reconciliation with atlas WDP `quantum.py:H020` (`CABELLO_RAYS`, `CABELLO_CONTEXTS`).
The coordinate map `(x, y, z, w) ↦ (w, y, x, z)` sends ray `i` here to plus or minus the
H020 ray `h020Index i` (`h020_reconciliation`, `h020Index_injective`, decided):

| here | ray here        | H020 | H020 ray        | sign |
|------|-----------------|------|-----------------|------|
| 0    | ( 1, 1, 1, 1)   | 10   | ( 1, 1, 1, 1)   | +    |
| 1    | ( 1, 1, 1,-1)   | 17   | ( 1,-1,-1,-1)   | -    |
| 2    | ( 1, 1,-1, 1)   | 16   | ( 1, 1, 1,-1)   | +    |
| 3    | ( 1, 1,-1,-1)   | 8    | ( 1,-1,-1, 1)   | -    |
| 4    | ( 1, 0, 1, 0)   | 9    | ( 0, 0, 1, 1)   | +    |
| 5    | ( 1, 0, 0, 1)   | 5    | ( 1, 0, 1, 0)   | +    |
| 6    | ( 1, 0, 0, 0)   | 1    | ( 0, 0, 1, 0)   | +    |
| 7    | ( 1, 0, 0,-1)   | 6    | ( 1, 0,-1, 0)   | -    |
| 8    | ( 1,-1, 0, 0)   | 14   | ( 0, 1,-1, 0)   | -    |
| 9    | ( 1,-1,-1, 1)   | 7    | ( 1,-1, 1,-1)   | +    |
| 10   | ( 1,-1,-1,-1)   | 15   | ( 1, 1,-1, 1)   | -    |
| 11   | ( 0, 1, 0, 1)   | 2    | ( 1, 1, 0, 0)   | +    |
| 12   | ( 0, 1, 0, 0)   | 4    | ( 0, 1, 0, 0)   | +    |
| 13   | ( 0, 1, 0,-1)   | 3    | ( 1,-1, 0, 0)   | -    |
| 14   | ( 0, 1,-1, 0)   | 11   | ( 0, 1, 0,-1)   | +    |
| 15   | ( 0, 0, 1, 1)   | 12   | ( 1, 0, 0, 1)   | +    |
| 16   | ( 0, 0, 1, 0)   | 0    | ( 0, 0, 0, 1)   | +    |
| 17   | ( 0, 0, 1,-1)   | 13   | ( 1, 0, 0,-1)   | -    |

Contexts here `0..8` go to H020 contexts `5, 3, 8, 7, 6, 2, 1, 0, 4` (as sets of
`h020Index` images).

No minimum is claimed, so no task, comparison class or cost applies.
-/

namespace WitnessedDifference.CabelloParity

/-- A vector in `Int^4`. -/
structure Vec4 where
  x : Int
  y : Int
  z : Int
  w : Int
deriving DecidableEq, Repr

/-- Integer dot product. -/
def dot (u v : Vec4) : Int := u.x * v.x + u.y * v.y + u.z * v.z + u.w * v.w

/-- The ray table: 18 rays in `{-1, 0, 1}^4`, in the source's order. -/
def rayList : List Vec4 :=
  [⟨1, 1, 1, 1⟩,
   ⟨1, 1, 1, -1⟩,
   ⟨1, 1, -1, 1⟩,
   ⟨1, 1, -1, -1⟩,
   ⟨1, 0, 1, 0⟩,
   ⟨1, 0, 0, 1⟩,
   ⟨1, 0, 0, 0⟩,
   ⟨1, 0, 0, -1⟩,
   ⟨1, -1, 0, 0⟩,
   ⟨1, -1, -1, 1⟩,
   ⟨1, -1, -1, -1⟩,
   ⟨0, 1, 0, 1⟩,
   ⟨0, 1, 0, 0⟩,
   ⟨0, 1, 0, -1⟩,
   ⟨0, 1, -1, 0⟩,
   ⟨0, 0, 1, 1⟩,
   ⟨0, 0, 1, 0⟩,
   ⟨0, 0, 1, -1⟩]

def ray (i : Fin 18) : Vec4 := rayList[i.val]'i.isLt

/-- Four ray indices. -/
structure Tetrad where
  a : Fin 18
  b : Fin 18
  c : Fin 18
  d : Fin 18
deriving DecidableEq, Repr

/-- The context table: the nine contexts, in the source's order. -/
def context : Fin 9 → Tetrad
  | 0 => ⟨0, 3, 8, 17⟩
  | 1 => ⟨0, 7, 9, 14⟩
  | 2 => ⟨1, 2, 8, 15⟩
  | 3 => ⟨1, 5, 10, 14⟩
  | 4 => ⟨2, 4, 10, 13⟩
  | 5 => ⟨3, 4, 9, 11⟩
  | 6 => ⟨5, 7, 12, 16⟩
  | 7 => ⟨6, 11, 13, 16⟩
  | 8 => ⟨6, 12, 15, 17⟩

/-- The four rays of a tetrad are pairwise orthogonal. -/
def Tetrad.Orthogonal (t : Tetrad) : Prop :=
  dot (ray t.a) (ray t.b) = 0 ∧ dot (ray t.a) (ray t.c) = 0 ∧ dot (ray t.a) (ray t.d) = 0 ∧
  dot (ray t.b) (ray t.c) = 0 ∧ dot (ray t.b) (ray t.d) = 0 ∧ dot (ray t.c) (ray t.d) = 0

instance (t : Tetrad) : Decidable t.Orthogonal := by
  unfold Tetrad.Orthogonal; exact inferInstance

/-- The four indices of a tetrad are distinct. -/
def Tetrad.Distinct (t : Tetrad) : Prop :=
  t.a ≠ t.b ∧ t.a ≠ t.c ∧ t.a ≠ t.d ∧ t.b ≠ t.c ∧ t.b ≠ t.d ∧ t.c ≠ t.d

instance (t : Tetrad) : Decidable t.Distinct := by
  unfold Tetrad.Distinct; exact inferInstance

/-- How many of the four slots of `t` hold ray `i`. -/
def Tetrad.hits (t : Tetrad) (i : Fin 18) : Nat :=
  (if t.a = i then 1 else 0) + (if t.b = i then 1 else 0) +
  (if t.c = i then 1 else 0) + (if t.d = i then 1 else 0)

/-- The sum of a valuation over the four slots of `t`. -/
def Tetrad.sum (t : Tetrad) (v : Fin 18 → Nat) : Nat := v t.a + v t.b + v t.c + v t.d

/-- Sum of `f` over `Fin n`. -/
def finSum : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => finSum n (fun i => f i.castSucc) + f (Fin.last n)

/-- Number of contexts of a table that contain ray `i`, counted by slot. -/
def degree {n : Nat} (ctx : Fin n → Tetrad) (i : Fin 18) : Nat :=
  finSum n (fun k => (ctx k).hits i)

/-- Sum over the contexts of a table of the context sums. -/
def totalSum {n : Nat} (ctx : Fin n → Tetrad) (v : Fin 18 → Nat) : Nat :=
  finSum n (fun k => (ctx k).sum v)

/-- Sum of a valuation over the 18 rays. -/
def raySum (v : Fin 18 → Nat) : Nat := finSum 18 v

/-- Every context is four distinct rays. -/
theorem contexts_distinct : ∀ k : Fin 9, (context k).Distinct := by decide

/-- Every context is four pairwise orthogonal rays (integer dot product). -/
theorem all_contexts_orthogonal : ∀ k : Fin 9, (context k).Orthogonal := by decide

/-- Every ray lies in exactly two contexts. -/
theorem all_rays_degree_two : ∀ i : Fin 18, degree context i = 2 := by decide

/-- Pointwise equal summands give equal sums (by induction, no function extensionality). -/
theorem finSum_congr (n : Nat) (f g : Fin n → Nat) (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [finSum.eq_2, finSum.eq_2, ih (fun i => f i.castSucc) (fun i => g i.castSucc)
      (fun i => h i.castSucc), h (Fin.last n)]

theorem finSum_add (n : Nat) (f g : Fin n → Nat) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show finSum n (fun i => f i.castSucc + g i.castSucc) + (f (Fin.last n) + g (Fin.last n)) =
      (finSum n (fun i => f i.castSucc) + f (Fin.last n)) +
      (finSum n (fun i => g i.castSucc) + g (Fin.last n))
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    exact Nat.add_add_add_comm _ _ _ _

theorem finSum_mul_left (n : Nat) (c : Nat) (f : Fin n → Nat) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero => show 0 = c * 0; rw [Nat.mul_zero]
  | succ n ih =>
    show finSum n (fun i => c * f i.castSucc) + c * f (Fin.last n) =
      c * (finSum n (fun i => f i.castSucc) + f (Fin.last n))
    rw [ih (fun i => f i.castSucc), Nat.mul_add]

theorem finSum_zero (n : Nat) : finSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => show finSum n (fun _ => 0) + 0 = 0; rw [ih]

/-- Summing an indicator against `f` picks out the indicated value. -/
theorem finSum_single (n : Nat) (j : Fin n) (f : Fin n → Nat) :
    finSum n (fun i => (if j = i then 1 else 0) * f i) = f j := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    rw [finSum.eq_2]
    by_cases hj : j.val < n
    · have hlast : j ≠ Fin.last n := by
        intro h; have e := congrArg Fin.val h; rw [Fin.val_last] at e; rw [e] at hj
        exact Nat.lt_irrefl n hj
      have hcs : ∀ i : Fin n, (if j = i.castSucc then 1 else 0) * f i.castSucc =
          (if (⟨j.val, hj⟩ : Fin n) = i then 1 else 0) * f i.castSucc := by
        intro i
        by_cases h : (⟨j.val, hj⟩ : Fin n) = i
        · have h' : j = i.castSucc := by
            apply Fin.ext; rw [Fin.val_castSucc, ← h]
          rw [if_pos h, if_pos h']
        · have h' : ¬ j = i.castSucc := by
            intro e; apply h; apply Fin.ext; show j.val = i.val
            rw [e, Fin.val_castSucc]
          rw [if_neg h, if_neg h']
      rw [finSum_congr n _ _ hcs, ih ⟨j.val, hj⟩ (fun i => f i.castSucc), if_neg hlast,
        Nat.zero_mul, Nat.add_zero]
      congr 1
    · have hj' : j = Fin.last n := by
        apply Fin.ext; rw [Fin.val_last]
        exact Nat.le_antisymm (Nat.le_of_lt_succ j.isLt) (Nat.not_lt.mp hj)
      subst hj'
      have hcs : ∀ i : Fin n, (if Fin.last n = i.castSucc then 1 else 0) * f i.castSucc = 0 := by
        intro i
        have h' : ¬ Fin.last n = i.castSucc := by
          intro e; have := congrArg Fin.val e
          rw [Fin.val_last, Fin.val_castSucc] at this; have hi := i.isLt; rw [← this] at hi
          exact Nat.lt_irrefl n hi
        rw [if_neg h', Nat.zero_mul]
      rw [finSum_congr n _ _ hcs, finSum_zero, if_pos rfl, Nat.one_mul, Nat.zero_add]

/-- A tetrad sum is the sum over rays of slot count times value. -/
theorem tetrad_sum_eq (t : Tetrad) (v : Fin 18 → Nat) :
    t.sum v = finSum 18 (fun i => t.hits i * v i) := by
  have h : ∀ i, t.hits i * v i =
      ((if t.a = i then 1 else 0) * v i + (if t.b = i then 1 else 0) * v i) +
      ((if t.c = i then 1 else 0) * v i + (if t.d = i then 1 else 0) * v i) := by
    intro i; simp only [Tetrad.hits, Nat.add_mul, Nat.add_assoc]
  rw [finSum_congr 18 _ _ h, finSum_add, finSum_add, finSum_add, finSum_single, finSum_single,
    finSum_single, finSum_single]
  show v t.a + v t.b + v t.c + v t.d = _
  exact Nat.add_assoc _ _ _

/-- Double counting for any context table: the total of the context sums is the sum
over rays of degree times value. -/
theorem double_count {n : Nat} (ctx : Fin n → Tetrad) (v : Fin 18 → Nat) :
    totalSum ctx v = finSum 18 (fun i => degree ctx i * v i) := by
  induction n with
  | zero =>
    show 0 = finSum 18 (fun i => 0 * v i)
    rw [finSum_congr 18 (fun i => 0 * v i) (fun _ => 0) (fun i => Nat.zero_mul (v i)),
      finSum_zero]
  | succ n ih =>
    show finSum n (fun k => (ctx k.castSucc).sum v) + (ctx (Fin.last n)).sum v =
      finSum 18 (fun i =>
        (finSum n (fun k => (ctx k.castSucc).hits i) + (ctx (Fin.last n)).hits i) * v i)
    rw [finSum_congr 18 _ _ (fun i => Nat.add_mul _ _ (v i)), finSum_add,
      ← tetrad_sum_eq]
    exact congrArg (· + _) (ih (fun k => ctx k.castSucc))

/-- On the shared table, the total of the nine context sums is twice the ray sum. -/
theorem total_eq_twice_ray_sum (v : Fin 18 → Nat) : totalSum context v = 2 * raySum v := by
  rw [double_count, finSum_congr 18 _ (fun i => 2 * v i)
    (fun i => by rw [all_rays_degree_two i]), finSum_mul_left]
  rfl

/-- No valuation `v : Fin 18 → Nat` gives every context of the shared table the sum `1`,
since that would make `9 = 2 * raySum v`. -/
theorem cabello_valuation_obstruction :
    ¬ ∃ v : Fin 18 → Nat, ∀ k : Fin 9, (context k).sum v = 1 := by
  intro ⟨v, hv⟩
  have h9 : totalSum context v = 9 := by
    show finSum 9 (fun k => (context k).sum v) = 9
    rw [finSum_congr 9 _ (fun _ => 1) hv]
    rfl
  have h2 : 2 * raySum v = 9 := by rw [← total_eq_twice_ray_sum v]; exact h9
  have h3 := Nat.mul_mod_right 2 (raySum v)
  rw [h2] at h3
  exact absurd h3 (by decide)

/-- The table with context 8 deleted. -/
def droppedContext (k : Fin 8) : Tetrad := context k.castSucc

/-- Negative fixture: deleting context 8 leaves ray 6 at degree one, so the degree-two
property fails. -/
theorem dropped_context_breaks_degree :
    degree droppedContext 6 = 1 ∧ ¬ ∀ i : Fin 18, degree droppedContext i = 2 := by decide

/-- Value 1 on rays 9, 10, 15, 16, 17 and 0 elsewhere. -/
def droppedWitness (i : Fin 18) : Nat :=
  if i = 9 ∨ i = 10 ∨ i = 15 ∨ i = 16 ∨ i = 17 then 1 else 0

/-- Negative fixture: on the eight remaining contexts some valuation sums to `1`
everywhere, so the obstruction needs all nine. -/
theorem dropped_context_valuation :
    ∀ k : Fin 8, (droppedContext k).sum droppedWitness = 1 := by decide

/-- The coordinate map `(x, y, z, w) ↦ (w, y, x, z)`. -/
def recoord (u : Vec4) : Vec4 := ⟨u.w, u.y, u.x, u.z⟩

/-- Negation. -/
def neg (u : Vec4) : Vec4 := ⟨-u.x, -u.y, -u.z, -u.w⟩

/-- The atlas WDP `quantum.py` `CABELLO_RAYS` table read by `H020`, in its order. -/
def h020RayList : List Vec4 :=
  [⟨0, 0, 0, 1⟩,
   ⟨0, 0, 1, 0⟩,
   ⟨1, 1, 0, 0⟩,
   ⟨1, -1, 0, 0⟩,
   ⟨0, 1, 0, 0⟩,
   ⟨1, 0, 1, 0⟩,
   ⟨1, 0, -1, 0⟩,
   ⟨1, -1, 1, -1⟩,
   ⟨1, -1, -1, 1⟩,
   ⟨0, 0, 1, 1⟩,
   ⟨1, 1, 1, 1⟩,
   ⟨0, 1, 0, -1⟩,
   ⟨1, 0, 0, 1⟩,
   ⟨1, 0, 0, -1⟩,
   ⟨0, 1, -1, 0⟩,
   ⟨1, 1, -1, 1⟩,
   ⟨1, 1, 1, -1⟩,
   ⟨1, -1, -1, -1⟩]

def h020Ray (i : Fin 18) : Vec4 := h020RayList[i.val]'i.isLt

/-- H020 index of each ray here. -/
def h020IndexList : List (Fin 18) :=
  [10, 17, 16, 8, 9, 5, 1, 6, 14, 7, 15, 2, 4, 3, 11, 12, 0, 13]

def h020Index (i : Fin 18) : Fin 18 := h020IndexList[i.val]'i.isLt

/-- Under `recoord`, each ray here is plus or minus its H020 ray. -/
theorem h020_reconciliation : ∀ i : Fin 18,
    recoord (ray i) = h020Ray (h020Index i) ∨ recoord (ray i) = neg (h020Ray (h020Index i)) := by
  decide

/-- The H020 index map is a bijection of `Fin 18` (injective on a finite set). -/
theorem h020Index_injective : ∀ i j : Fin 18, h020Index i = h020Index j → i = j := by
  decide

end WitnessedDifference.CabelloParity
