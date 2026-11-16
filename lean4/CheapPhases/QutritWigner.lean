import WitnessedDifference.QuadraticPathSum

/-!
# M5: qutrits, where "cheap" reads as "the table glues with no negative mass"

Attack-plan milestone M5. One register with three values, over the Eisenstein integers
`Z[ω]` (DER-347's `QuadraticPathSum.eisenstein`, pairs `(p, q) = p + q ω`, `ω^2 = -1 - ω`).

The cheap gates are the Fourier step `F` (unnormalised, `F_{jk} = ω^{jk}`) and the phase step
`S = diag(1, 1, ω)`. The discrete Wigner table of a vector `ψ` is
`W(a, b) = ⟨ψ, A(a, b) ψ⟩ / (3 ⟨ψ, ψ⟩)` with the phase-point operators
`A(a, b) |j⟩ = ω^{b (j - a)} |2a - j⟩` (the parity `|j⟩ ↦ |-j⟩` displaced by `X^a Z^b`). Every
numerator `⟨ψ, A(a, b) ψ⟩` is a real Eisenstein integer (`wig_real`), so its sign is that of its
integer part.

* `qutrit_states_card`: the states reached from `|0⟩` by `F` and `S`, up to `Q(ω)` scalars,
  number exactly 12. `qutrit_closed`, `qutrit_distinct`, `wig_real`.
* `qutrit_tables_glue`: each of the 12 tables is nonnegative, sums to 1, and is uniform on
  exactly 3 of the 9 points. So each is an ordinary probability table: it glues.
* `strange_negative`: `(0, 1, -1)` has `W(0, 0) = -1/3`.
* `sign_step_negative`: the sign step `R = diag(1, 1, -1)` (a sixth root of one, not a cube
  root, so not one of the booked qutrit phases) sends `|+⟩ = (1, 1, 1)` to `(1, 1, -1)`, whose
  table has the entries `-1/9` twice; `sign_step_not_cheap`: `R X R^H` is not proportional to any of the
  nine `X^a Z^b`, so `R` leaves the cheap set.
* `negative_mass_values`: the total negative mass of the two non-stabilizer tables, `1/3` and
  `2/9` (numerators over `3 ⟨ψ, ψ⟩`), the quantity DER-164 and DER-9159 price.

Admissions: `S0_lean_core_host`; the Eisenstein carrier; unnormalised vectors with weights
compared cross-multiplied; the Wootters–Gross phase-point convention above (one choice of
quantisation; other choices permute the points). Not claimed: Gross's theorem (nonnegative
pure-state tables are exactly the stabilizer states) in either direction beyond these
fixtures, any cost bound, any statement for two or more qutrits.
-/

open WitnessedDifference.QuadraticPathSum (eisenstein)

namespace CheapPhases.M5

abbrev E := Int × Int
def emul (x y : E) : E := (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)
def eadd (x y : E) : E := (x.1 + y.1, x.2 + y.2)
def econj (x : E) : E := (x.1 - x.2, -x.2)
def e0 : E := (0, 0)
def e1 : E := (1, 0)
def ew : E := (0, 1)

theorem emul_is_der347 : emul = eisenstein.mul := rfl

def epow (x : E) : Nat → E
  | 0 => e1
  | n + 1 => emul (epow x n) x

abbrev V3 := List E
def ve (v : V3) (i : Nat) : E := v.getD i e0
def esum (l : List E) : E := l.foldl eadd e0

/-- Unnormalised Fourier step and phase step, applied to a vector. -/
def fourier (v : V3) : V3 :=
  (List.range 3).map fun j => esum ((List.range 3).map fun k => emul (epow ew (j * k)) (ve v k))
def phaseS (v : V3) : V3 := [ve v 0, ve v 1, emul ew (ve v 2)]
def signR (v : V3) : V3 := [ve v 0, ve v 1, emul (-1, 0) (ve v 2)]

def propE (u v : V3) : Bool :=
  (List.range 3).all fun k => (List.range 3).all fun l =>
    emul (ve u k) (ve v l) == emul (ve u l) (ve v k)

def qstep (gens : List (V3 → V3)) (seen : List V3) : List V3 :=
  seen.foldl (fun acc v => gens.foldl (fun acc g =>
    let w := g v
    if acc.any (propE w) then acc else acc ++ [w]) acc) seen
def qclosure (gens : List (V3 → V3)) : Nat → List V3 → List V3
  | 0, s => s
  | n + 1, s => let s' := qstep gens s; if s'.length == s.length then s else qclosure gens n s'

def qutritStates : List V3 := qclosure [fourier, phaseS] 20 [[e1, e0, e0]]

theorem qutrit_states_card : qutritStates.length = 12 := by decide +kernel

theorem qutrit_closed :
    qutritStates.all (fun v => [fourier, phaseS].all (fun g => qutritStates.any (propE (g v)))) = true := by
  decide +kernel

def pairsDistinct {α : Type} (r : α → α → Bool) : List α → Bool
  | [] => true
  | x :: xs => xs.all (fun y => !r x y) && pairsDistinct r xs

theorem qutrit_distinct : pairsDistinct propE qutritStates = true := by decide +kernel

/-! ## Wigner tables -/

/-- `⟨ψ, A(a, b) ψ⟩ = Σ_j conj(ψ_{2a-j}) ω^{b (j - a)} ψ_j` (indices mod 3). -/
def wigNum (v : V3) (a b : Nat) : E :=
  esum ((List.range 3).map fun j =>
    emul (econj (ve v ((2 * a + 3 * 3 - j) % 3))) (emul (epow ew ((b * (j + 3 - a)) % 3)) (ve v j)))
def normE (v : V3) : E := esum (v.map fun z => emul (econj z) z)
def points : List (Nat × Nat) := (List.range 3).flatMap fun a => (List.range 3).map fun b => (a, b)
def table (v : V3) : List Int := points.map fun p => (wigNum v p.1 p.2).1

def wigReal (v : V3) : Bool := points.all fun p => (wigNum v p.1 p.2).2 == 0 && (normE v).2 == 0

theorem wig_real : qutritStates.all wigReal = true := by decide +kernel

/-- The table glues: nonnegative, total `3 ⟨ψ, ψ⟩` (that is, weights summing to 1), and
uniform on exactly 3 points. -/
def glues (v : V3) : Bool :=
  let t := table v
  let n := (normE v).1
  t.all (· ≥ 0) && t.foldl (· + ·) 0 == 3 * n &&
    (t.filter (· != 0)).length == 3 && t.all (fun x => x == 0 || x == n)

theorem qutrit_tables_glue : qutritStates.all glues = true := by decide +kernel

def strange : V3 := [e0, e1, (-1, 0)]
theorem strange_negative :
    wigNum strange 0 0 = (-2, 0) ∧ normE strange = (2, 0) := by decide

def plus3 : V3 := [e1, e1, e1]
theorem sign_step_negative :
    signR plus3 = [e1, e1, (-1, 0)] ∧ wigReal (signR plus3) = true ∧
    (table (signR plus3)).any (· < 0) = true := by decide

/-- `X` (shift) and `Z` (clock) as matrices on `Z[ω]^3`, and `R X R^H`. -/
def shiftM : List V3 := [[e0, e0, e1], [e1, e0, e0], [e0, e1, e0]]
def clockM : List V3 := [[e1, e0, e0], [e0, ew, e0], [e0, e0, emul ew ew]]
def mEntry (A : List V3) (i j : Nat) : E := (A.getD i []).getD j e0
def mmul (A B : List V3) : List V3 :=
  (List.range 3).map fun i => (List.range 3).map fun j =>
    esum ((List.range 3).map fun k => emul (mEntry A i k) (mEntry B k j))
def mpow (A : List V3) : Nat → List V3
  | 0 => [[e1, e0, e0], [e0, e1, e0], [e0, e0, e1]]
  | n + 1 => mmul (mpow A n) A
def rM : List V3 := [[e1, e0, e0], [e0, e1, e0], [e0, e0, (-1, 0)]]
def weyl : List (List V3) := (List.range 3).flatMap fun a => (List.range 3).map fun b =>
  mmul (mpow shiftM a) (mpow clockM b)
def flat (A : List V3) : V3 := A.flatten
def propM (A B : List V3) : Bool :=
  let x := flat A
  let y := flat B
  (List.range 9).all fun k => (List.range 9).all fun l =>
    emul (ve x k) (ve y l) == emul (ve x l) (ve y k)

theorem sign_step_not_cheap : weyl.all (fun W => !propM (mmul (mmul rM shiftM) rM) W) = true := by
  decide +kernel

/-- Negative mass `Σ max(0, -W)` times `3 ⟨ψ, ψ⟩`, for the two non-stabilizer tables. -/
def negMass (v : V3) : Int := (table v).foldl (fun s x => if x < 0 then s - x else s) 0

theorem negative_mass_values :
    negMass strange = 2 ∧ normE strange = (2, 0) ∧
    negMass (signR plus3) = 2 ∧ normE (signR plus3) = (3, 0) := by decide

end CheapPhases.M5
