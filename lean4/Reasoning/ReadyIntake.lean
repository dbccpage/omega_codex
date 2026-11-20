import CheapPhases.QutritWigner

/-! Finite witnesses for the November 20 recovery queue. -/
namespace Reasoning.ReadyIntake

/-- A deterministic, depth-at-most-one decision tree on a pair of bits. -/
inductive OneQuery where
  | constant (out : Bool)
  | first (onFalse onTrue : Bool)
  | second (onFalse onTrue : Bool)
  deriving DecidableEq

def OneQuery.run : OneQuery → Bool → Bool → Bool
  | .constant out, _, _ => out
  | .first f t, x, _ => if x then t else f
  | .second f t, _, y => if y then t else f

/-- In the raw representation parity needs both bit probes. -/
theorem raw_parity_lower (p : OneQuery) :
    ¬ (∀ x y, p.run x y = xor x y) := by
  cases p with
  | constant b => cases b <;> decide
  | first a b => cases a <;> cases b <;> decide
  | second a b => cases a <;> cases b <;> decide

/-- Raw pair, or the reversible pair (x xor y, y). One online probe then suffices.
The presentation is supplied. Encoding a raw pair still uses two input probes. -/
theorem presented_parity :
    (∀ x y : Bool, xor (xor x y) y = x) ∧
    (∀ x y : Bool, (OneQuery.first false true).run (xor x y) y = xor x y) ∧
    (∀ c : Bool, ¬ (∀ x y : Bool, c = xor x y)) := by decide

open CheapPhases.M5

def basisVector (chirpScale basis column : Nat) : V3 :=
  (List.range 3).map fun x =>
    if basis == 0 then (if x == column then e1 else e0)
    else epow ew ((chirpScale * (basis - 1) * x * x + column * x) % 3)

def overlap (u v : V3) : E :=
  esum ((List.range 3).map fun x => emul (econj (ve u x)) (ve v x))

def gramCheck (scale : Nat) : Bool :=
  (List.range 4).all fun a => (List.range 4).all fun b =>
    (List.range 3).all fun j => (List.range 3).all fun k =>
      let z := overlap (basisVector scale a j) (basisVector scale b k)
      if a == b then z == (if j != k then e0 else if a == 0 then e1 else (3, 0))
      else emul (econj z) z == (if a == 0 || b == 0 then e1 else (3, 0))

theorem half_chirp_bases : gramCheck 2 = true := by decide +kernel
theorem chirp_bases : gramCheck 1 = true := by decide +kernel

/-- Matrix entry of the existing displaced parity convention, output index first. -/
def phasePoint (a b i j : Nat) : E :=
  if (i + j) % 3 == (2 * a) % 3 then epow ew ((b * (j + 3 - a)) % 3) else e0

/-- The trace-pairing identity on matrix units implies the Born pairing by bilinearity. -/
theorem phase_point_completeness :
    (points.all fun ij => points.all fun kl =>
      esum (points.map fun ab => emul (phasePoint ab.1 ab.2 ij.1 ij.2)
                                     (phasePoint ab.1 ab.2 kl.1 kl.2)) ==
        (if ij.1 == kl.2 && ij.2 == kl.1 then (3, 0) else e0)) = true := by decide +kernel

theorem fourier_phase_points :
    (points.all fun ab => points.all fun ij =>
      esum (points.map fun kl => emul (epow ew ((ij.1 * kl.1) % 3))
        (emul (phasePoint ab.1 ab.2 kl.1 kl.2) (econj (epow ew ((kl.2 * ij.2) % 3))))) ==
      emul (3, 0) (phasePoint ((3 - ab.2) % 3) ab.1 ij.1 ij.2)) = true := by decide +kernel

def onLine (direction offset a b : Nat) : Bool :=
  if direction == 3 then a == offset else b == (direction * a + offset) % 3

/-- Every one of the twelve affine lines occurs as a uniform pure-state table. -/
theorem affine_line_tables :
    ((List.range 4).all fun direction => (List.range 3).all fun offset =>
      qutritStates.any fun v => points.all fun ab =>
        wigNum v ab.1 ab.2 == (if onLine direction offset ab.1 ab.2 then normE v else e0)) = true := by
  decide +kernel

theorem magic_negativity_conventions :
    wigNum (signR plus3) 0 0 = (-1, 0) ∧ normE (signR plus3) = (3, 0) ∧
    negMass (signR plus3) = 2 ∧ ((table (signR plus3)).map Int.natAbs).sum = 13 := by decide

/-- The printed power-sum claim has a same-sign coordinate as well as an opposite one. -/
theorem opposite_overlap_counterexample :
    (1 : Int) * (-1) < 0 ∧ (2 + 2 : Int)^2 + (1 - 1 : Int)^2 >
      (2 : Int)^2 + 1^2 + 2^2 + (-1)^2 := by decide

/-- For amplitudes 1 and 2 the unit-sum additive sector weights are (1,2)/3.
Squaring these same amplitudes gives (1,4)/5, a different first probability. -/
theorem additive_weights_need_not_be_born :
    (1 + 2 : Nat) = 3 ∧ 1^2 + 2^2 = (5 : Nat) ∧
      (1 : Nat) * (1^2 + 2^2) ≠ 1^2 * (1 + 2) := by decide

def plug {α : Type} (x : α) (c : List (Option α)) : List α := c.map (·.getD x)

/-- Replacing all hole values can be done one slot at a time. A distinguishing
Boolean test must change on at least one of those elementary replacements. -/
theorem one_hole {α : Type} (test : List α → Bool) (x y : α)
    (c : List (Option α)) (h : test (plug x c) ≠ test (plug y c)) :
    ∃ left right : List α, left.length + 1 + right.length = c.length ∧
      test (left ++ x :: right) ≠ test (left ++ y :: right) := by
  induction c generalizing test with
  | nil => exact (h rfl).elim
  | cons v rest ih =>
    have tail (a : α) (ht : test (a :: plug x rest) ≠ test (a :: plug y rest)) :
        ∃ l r : List α, l.length + 1 + r.length = (v :: rest).length ∧
          test (l ++ x :: r) ≠ test (l ++ y :: r) := by
      obtain ⟨l, r, hl, hd⟩ := ih (fun z => test (a :: z)) ht
      exact ⟨a :: l, r, by simp at hl ⊢; omega, hd⟩
    cases v with
    | some a => exact tail a h
    | none =>
      by_cases hs : test (x :: plug x rest) = test (y :: plug x rest)
      · exact tail y (fun he => h (hs.trans he))
      · exact ⟨[], plug x rest, by simp [plug, Nat.add_comm], hs⟩

end Reasoning.ReadyIntake
