/-!
# Generic fixed-point-free diagonal (`diagFlip`)

Core-only reconstruction of the diagonal combinator of the legacy repository `19L57G1`
(revision `217130a61a1c591d42f746f7508ffa27b6f7b03b`):
`research/diagonal_identity/lean/DiagonalIdentity/Combinator.lean` (`diagFlip`, `diagFlip_ne_row`)
and `research/diagonal_identity/lean/DiagonalIdentity/Covering.lean` (`flipFin_ne`, `seq_uncountable`).

Layer: structural obstruction. It states that a square family `F : I -> I -> V` has a
diagonal-with-flip row that differs from every row whenever the flip `V -> V` has no fixed
point, hence no family `I -> (I -> V)` is onto the functions `I -> V`. It is not a statement
about cardinality in general, about computability, or physics.

Instances carried: `Bool` with `not`, and `Fin c` for `2 <= c` with an explicit flip
(`flipFin`), giving that no `Nat`-indexed family of `Fin c` sequences is onto `Nat -> Fin c`.
The generic definitions and lemmas are universe-polymorphic (`Sort u`, `Sort v`).
Existing Omega declarations that are instances of the generic lemma (the `Bool` case):
`OmegaCodex.InternalMetatheory.diagonal_non_exhaustion` (root library, `Bool` evaluator over
`Code : Type u`) and
`WitnessedDifference.GaussianIntQuantumReadout.self_hosting_diagonal_obstruction`
(`Nat -> Nat -> Bool`). What is checked here: the exact proposition of the first is restated
locally (`diagonal_non_exhaustion_instance`, for `Code : Type u`) and the shape of the second
is restated locally (`self_hosting_shape`), each derived from `diagFlip_ne_row`. What is not
checked: the two existing theorems are not rewritten to import this module, and no check ties
the local restatements to them beyond the copied statements. The module imports nothing.

Admissions: `S0_lean_core_host` only. The fixed-point-free flip is a hypothesis of the generic
lemma, supplied by `not` on `Bool` and by `flipFin` on `Fin c` with the chosen condition `2 <= c`.

Negative fixtures: `Unit` with the identity flip and the constant family is onto
(`unit_family_onto`), `Fin 1` likewise (`fin_one_family_onto`), and `Bool` with the identity
flip has a row equal to its diagonal (`identity_flip_row_eq_diagonal`); so the hypothesis
"flip has no fixed point" cannot be dropped from `diagFlip_ne_row` and `no_onto_family`.

Constructive restatement: `seq_uncountable` is carried both as non-surjectivity
(`fin_family_not_onto`) and in the legacy witness form `exists d, forall n, S n <> d`
(`seq_uncountable`); the legacy `diagBool_is_diagFlip` and `diagSeq_is_diagFlip` hold by
`rfl` (definitional unfolding) and are not carried as theorems; they are recorded here only as
definitional notes (`diagFlip not F n` unfolds to `not (F n n)`). The legacy `Thread c`
analogue (`thread_uncountable`) needs the sealed `Limits` file that Omega does not have and is
not carried.

OPEN, not carried: a single common lemma of which both `obstruction_under_irrefl` and
`seq_uncountable` are instances, and a share-bridge instantiating `diagFlip` at the `PrimDiff`
binders. The generic lemma here covers only the fixed-point-free flip case.
-/

namespace WitnessedDifference.DiagonalFlip

universe u v

/-- Square evaluation followed by a pointwise endomap: `diagFlip flip F i = flip (F i i)`.
Definitional note: `diagFlip not F n` unfolds to `not (F n n)`. -/
def diagFlip {I : Sort u} {V : Sort v} (flip : V -> V) (F : I -> I -> V) : I -> V :=
  fun i => flip (F i i)

/-- If `flip` has no fixed point, the diagonal differs from every row. -/
theorem diagFlip_ne_row {I : Sort u} {V : Sort v} (flip : V -> V) (hflip : ∀ a, flip a ≠ a)
    (F : I -> I -> V) (i : I) : F i ≠ diagFlip flip F := by
  intro h
  exact hflip (F i i) (congrFun h i).symm

/-- General non-surjectivity: if `V` has a fixed-point-free self-map, no family
`F : I -> (I -> V)` is onto the functions `I -> V`. -/
theorem no_onto_family {I : Sort u} {V : Sort v} (flip : V -> V) (hflip : ∀ a, flip a ≠ a)
    (F : I -> I -> V) : ¬ ∀ g : I -> V, ∃ i, F i = g := by
  intro h
  obtain ⟨i, hi⟩ := h (diagFlip flip F)
  exact diagFlip_ne_row flip hflip F i hi

/-- `Bool` has the fixed-point-free flip `not`. -/
theorem not_fixed_point_free : ∀ b : Bool, (!b) ≠ b := by decide

/-- Bool instance: no family `I -> I -> Bool` is onto `I -> Bool`. -/
theorem bool_family_not_onto {I : Sort u} (F : I -> I -> Bool) :
    ¬ ∀ g : I -> Bool, ∃ i, F i = g :=
  no_onto_family (fun b => !b) not_fixed_point_free F

/-- Bool instance in the shape of
`GaussianIntQuantumReadout.self_hosting_diagonal_obstruction`: no code evaluates as its own
negated diagonal. -/
theorem self_hosting_shape (eval : Nat -> Nat -> Bool) :
    ¬ ∃ code : Nat, ∀ n : Nat, eval code n = !(eval n n) := by
  rintro ⟨code, hcode⟩
  exact diagFlip_ne_row (fun b => !b) not_fixed_point_free eval code (funext hcode)

/-- Local restatement of the exact proposition of
`OmegaCodex.InternalMetatheory.diagonal_non_exhaustion` (there `diagNeg eval x = !(eval x x)`),
for `Code : Type u`, derived from the generic lemma. -/
theorem diagonal_non_exhaustion_instance {Code : Type u} (eval : Code -> Code -> Bool) :
    ¬ ∃ c0 : Code, ∀ x : Code, eval c0 x = !(eval x x) := by
  rintro ⟨c0, hc0⟩
  exact diagFlip_ne_row (fun b => !b) not_fixed_point_free eval c0 (funext hc0)

/-- Explicit flip on `Fin c` for `2 <= c`: send `0` to `1` and everything else to `0`. -/
def flipFin (c : Nat) (hc : 2 ≤ c) (x : Fin c) : Fin c :=
  if x.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩

/-- `flipFin c` has no fixed point when `2 <= c`. -/
theorem flipFin_ne (c : Nat) (hc : 2 ≤ c) (x : Fin c) : flipFin c hc x ≠ x := by
  intro h
  have hv := congrArg Fin.val h
  unfold flipFin at hv
  split at hv <;> simp_all

/-- No `Nat`-indexed family of `Fin c` sequences is onto `Nat -> Fin c`, for `2 <= c`. -/
theorem fin_family_not_onto (c : Nat) (hc : 2 ≤ c) (S : Nat -> Nat -> Fin c) :
    ¬ ∀ g : Nat -> Fin c, ∃ n, S n = g :=
  no_onto_family (flipFin c hc) (flipFin_ne c hc) S

/-- Legacy witness form of `seq_uncountable`: the explicit diagonal is a sequence that is
none of the rows. -/
theorem seq_uncountable (c : Nat) (hc : 2 ≤ c) (S : Nat -> Nat -> Fin c) :
    ∃ d : Nat -> Fin c, ∀ n, S n ≠ d :=
  ⟨diagFlip (flipFin c hc) S, fun n => diagFlip_ne_row (flipFin c hc) (flipFin_ne c hc) S n⟩

/-- Negative fixture: with the one-point value type (whose only self-map, the identity, has a
fixed point) the constant family is onto `Nat -> Unit`. -/
theorem unit_family_onto :
    ∀ g : Nat -> Unit, ∃ n, (fun (_ _ : Nat) => ()) n = g :=
  fun _ => ⟨0, funext fun _ => rfl⟩

/-- Negative fixture: `Fin 1` (the case `c = 1`, excluded by `2 <= c`): the constant family is
onto `Nat -> Fin 1`. -/
theorem fin_one_family_onto :
    ∀ g : Nat -> Fin 1, ∃ n, (fun (_ _ : Nat) => (0 : Fin 1)) n = g := by
  intro g
  refine ⟨0, funext fun m => ?_⟩
  apply Fin.ext
  have := (g m).isLt
  simp only
  omega

/-- Negative fixture: with the identity flip on `Bool` (every point fixed) the diagonal of the
constant-`true` family equals a row, so `diagFlip_ne_row` fails without the hypothesis. -/
theorem identity_flip_row_eq_diagonal :
    ∃ i : Nat, (fun (_ _ : Nat) => true) i = diagFlip (fun b : Bool => b) (fun (_ _ : Nat) => true) :=
  ⟨0, rfl⟩

end WitnessedDifference.DiagonalFlip
