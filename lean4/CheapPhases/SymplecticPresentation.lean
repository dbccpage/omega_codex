import CheapPhases.CliffordFromBookedPhases

/-!
# M2: the Bool presentation of the cheap gates

Attack-plan milestone M2. A Pauli operator is a pair of F2 vectors `(x, z)` plus a sign (the
carrier of DER-260 `PauliStrings`). A cheap gate acts on Paulis by conjugation, and this module
checks that the action is a symplectic F2 map plus signs, with the expected counts.

One register (reusing M1's 24 classes, `CheapPhases.M1.clifford`):
* `one_conj_signed_pauli`: each class conjugates `X` and `Z` to signed Paulis (exact division by
  4 at scale 2).
* `sp2_card`: exactly 6 of the 16 F2 2x2 matrices preserve the symplectic form.
* `one_image_symplectic`, `one_image_card`, `one_fibres_four`: every class maps to one of those 6,
  all 6 are hit, each by exactly 4 classes (24 = 4 x 6).
* `one_kernel_is_pauli`: the classes of `I, X, Y, Z` are four distinct classes acting trivially;
  with `one_fibres_four` they are all of them.
* `one_faithful_with_signs`: the symplectic image together with the two signs determines the class.

Two registers (F2^4 coded as `Nat < 16`, bit 0 `x1`, bit 1 `x2`, bit 2 `z1`, bit 3 `z2`; a 4x4
F2 matrix coded as `Nat < 2^16`, column `k` in bits `4k .. 4k+3`):
* `two_gate_images`: the dense 4x4 Gaussian matrices of `V ⊗ I`, `P ⊗ I`, `I ⊗ V`, `I ⊗ P` and the
  controlled sign `CZ` conjugate the four Pauli generators to the signed Paulis whose F2 vectors
  are the columns of `symV1, symP1, symV2, symP2, symCZ`.
* `sp4_card`: exactly 720 of the 65536 F2 4x4 matrices reproduce `ω` on basis pairs `i < j`;
  with `omega_alt_symm` these are exactly the matrices that preserve the symplectic form.
* `two_generated_card`, `two_generated_symplectic`: the closure of the five images from the
  identity has 720 elements, all symplectic; so the five booked gates reach all of `Sp(4, F2)`.
* `two_without_cz`: without the controlled sign only 36 = 6 x 6 are reached.

Admissions: `S0_lean_core_host`; the carriers of DER-262 and M1; F2 vectors and matrices coded
as `Nat` bit fields; the tensor order (register 1 is the high index of the dense matrix);
`DecidableEq`. Not claimed: anything about simulation cost (M3), the size of the two-register
Clifford group with signs (it is `720 · 16`, stated in prose only), or anything for three or
more registers.
-/

open WitnessedDifference.ClassicalCorner (GaussInt)
open WitnessedDifference.DropOneImports
open CheapPhases.M1

namespace CheapPhases.M2

/-! ## One register -/

def gz : GaussInt := ⟨0, 0⟩
/-- `X`, `Y = i X Z`, `Z` at scale 1. -/
def xG : M2 GaussInt := swapG
def yG : M2 GaussInt := ⟨gz, ⟨0, -1⟩, ⟨0, 1⟩, gz⟩
def negM (A : M2 GaussInt) : M2 GaussInt := M2.smul ⟨-1, 0⟩ A

def quarter (z : GaussInt) : GaussInt := ⟨z.re / 4, z.im / 4⟩
def div4ok (z : GaussInt) : Bool := z.re % 4 == 0 && z.im % 4 == 0
def div4 (A : M2 GaussInt) : M2 GaussInt := ⟨quarter A.a, quarter A.b, quarter A.c, quarter A.d⟩
def div4M (A : M2 GaussInt) : Bool := div4ok A.a && div4ok A.b && div4ok A.c && div4ok A.d

/-- `g Q g^H` for `g` at scale 2 and `Q` at scale 1, returned at scale 1. -/
def conj1 (g Q : M2 GaussInt) : M2 GaussInt := div4 (g * Q * g.adj)

/-- Signed Pauli read back: `(sign, x, z)`, sign `true` for minus. -/
def readPauli (A : M2 GaussInt) : Option (Bool × Bool × Bool) :=
  if A == xG then some (false, true, false) else if A == negM xG then some (true, true, false)
  else if A == yG then some (false, true, true) else if A == negM yG then some (true, true, true)
  else if A == zGate then some (false, false, true) else if A == negM zGate then some (true, false, true)
  else none

/-- Images of `X` and `Z` under conjugation by `g`. -/
def oneImage (g : M2 GaussInt) : Option ((Bool × Bool × Bool) × (Bool × Bool × Bool)) :=
  match readPauli (conj1 g xG), readPauli (conj1 g zGate) with
  | some a, some b => some (a, b)
  | _, _ => none

theorem one_conj_signed_pauli :
    clifford.all (fun e => div4M (e.2 * xG * e.2.adj) && div4M (e.2 * zGate * e.2.adj) &&
      (oneImage e.2).isSome) = true := by decide +kernel

/-- A 2x2 F2 matrix as the images `(x, z)` of `X` and of `Z`. -/
abbrev Sym2 := (Bool × Bool) × (Bool × Bool)
def symp2 (u v : Bool × Bool) : Bool := (u.1 && v.2) ^^ (u.2 && v.1)
def isSymp2 (m : Sym2) : Bool := symp2 m.1 m.2
def allSym2 : List Sym2 :=
  [false, true].flatMap fun a => [false, true].flatMap fun b =>
  [false, true].flatMap fun c => [false, true].map fun d => ((a, b), (c, d))

theorem sp2_card : (allSym2.filter isSymp2).length = 6 := by decide +kernel

def symOf (g : M2 GaussInt) : Sym2 :=
  match oneImage g with
  | some ((_, x1, z1), (_, x2, z2)) => ((x1, z1), (x2, z2))
  | none => ((false, false), (false, false))

theorem one_image_symplectic : clifford.all (fun e => isSymp2 (symOf e.2)) = true := by
  decide +kernel

theorem one_image_card :
    (allSym2.filter isSymp2).all (fun m => clifford.any (fun e => symOf e.2 == m)) = true := by
  decide +kernel

theorem one_fibres_four :
    (allSym2.filter isSymp2).all (fun m => (clifford.filter (fun e => symOf e.2 == m)).length == 4) = true := by
  decide +kernel

def symId : Sym2 := ((true, false), (false, true))

theorem one_kernel_is_pauli :
    [canon id2, canon (M2.smul two zGate), canon (M2.smul two xG), canon (M2.smul two yG)].all
      (fun m => (clifford.filter (fun e => symOf e.2 == symId)).any (fun e => e.2 == m)) = true ∧
    pairsDistinct (· == ·)
      [canon id2, canon (M2.smul two zGate), canon (M2.smul two xG), canon (M2.smul two yG)] = true := by
  decide +kernel

theorem one_faithful_with_signs : pairsDistinct (· == ·) (clifford.map (fun e => oneImage e.2)) = true := by
  decide +kernel

/-! ## Two registers: dense check of the five generators -/

/-- Dense `4 x 4` matrices as row lists. -/
abbrev M4 := List (List GaussInt)
def gzero : GaussInt := ⟨0, 0⟩
def entry (A : List (List GaussInt)) (i j : Nat) : GaussInt := (A.getD i []).getD j gzero
def kron (A B : M2 GaussInt) : M4 :=
  let a := fun (i j : Nat) => if i == 0 then (if j == 0 then A.a else A.b) else (if j == 0 then A.c else A.d)
  let b := fun (i j : Nat) => if i == 0 then (if j == 0 then B.a else B.b) else (if j == 0 then B.c else B.d)
  (List.range 4).map fun i => (List.range 4).map fun j => a (i / 2) (j / 2) * b (i % 2) (j % 2)
def mul4 (A B : M4) : M4 :=
  (List.range 4).map fun i => (List.range 4).map fun j =>
    (List.range 4).foldl (fun s k => s + entry A i k * entry B k j) gzero
def adj4 (A : M4) : M4 := (List.range 4).map fun i => (List.range 4).map fun j => (entry A j i).conj
def map4 (f : GaussInt → GaussInt) (A : M4) : M4 := A.map (·.map f)

/-- Scale-1 identity and the controlled sign. -/
def i1 : M2 GaussInt := idG
def czG : M4 := (List.range 4).map fun i => (List.range 4).map fun j =>
  if i == j then (if i == 3 then ⟨-1, 0⟩ else ⟨1, 0⟩) else gzero

/-- Generators at scale 2 (register 1 first in the tensor). -/
def gV1 : M4 := kron halfStep1 i1
def gP1 : M4 := kron (M2.smul two pGate) i1
def gV2 : M4 := kron i1 halfStep1
def gP2 : M4 := kron i1 (M2.smul two pGate)
def gCZ : M4 := map4 (fun z => two * z) czG

/-- The single-register Pauli for `(x, z)`: `I, X, Z, Y`. -/
def pauli1 (x z : Bool) : M2 GaussInt :=
  if x then (if z then yG else xG) else (if z then zGate else idG)
/-- The two-register Pauli string for `u < 16`. -/
def pauli4 (u : Nat) : M4 :=
  kron (pauli1 (u % 2 == 1) ((u / 4) % 2 == 1)) (pauli1 ((u / 2) % 2 == 1) ((u / 8) % 2 == 1))

/-- Read a scale-1 dense matrix as `±` a Pauli string: its F2 vector, or 16 if none. -/
def read4 (A : M4) : Nat :=
  ((List.range 16).find? (fun u => A == pauli4 u || A == map4 (fun z => ⟨-z.re, -z.im⟩) (pauli4 u))).getD 16

def quarter4 (A : M4) : M4 := map4 quarter A
/-- Image of basis vector `e_k` (`k < 4`, vector `2^k`) under conjugation by `g` at scale 2. -/
def image4 (g : M4) (k : Nat) : Nat := read4 (quarter4 (mul4 (mul4 g (pauli4 (2 ^ k))) (adj4 g)))

/-! ## Two registers: F2 bit fields -/

def col (m k : Nat) : Nat := (m >>> (4 * k)) % 16
def ofCols (c0 c1 c2 c3 : Nat) : Nat := c0 + 16 * c1 + 256 * c2 + 4096 * c3
def apply (m u : Nat) : Nat :=
  (List.range 4).foldl (fun s k => if (u >>> k) % 2 == 1 then s ^^^ col m k else s) 0
/-- `compose m n` is `m` after `n`. -/
def compose (m n : Nat) : Nat := ofCols (apply m (col n 0)) (apply m (col n 1)) (apply m (col n 2)) (apply m (col n 3))
def popParity (u : Nat) : Nat := (u % 2 + (u / 2) % 2 + (u / 4) % 2 + (u / 8) % 2) % 2
/-- `ω(u, v) = x_u · z_v + z_u · x_v` over F2. -/
def omega (u v : Nat) : Nat := popParity (((u % 4) &&& (v / 4)) ^^^ ((u / 4) &&& (v % 4)))
def isSymp4 (m : Nat) : Bool :=
  (List.range 4).all fun i => (List.range 4).all fun j => omega (col m i) (col m j) == omega (2 ^ i) (2 ^ j)

def symV1 : Nat := ofCols 1 2 5 8
def symP1 : Nat := ofCols 5 2 4 8
def symV2 : Nat := ofCols 1 2 4 10
def symP2 : Nat := ofCols 1 10 4 8
def symCZ : Nat := ofCols 9 6 4 8
def symI : Nat := ofCols 1 2 4 8

theorem two_gate_images :
    [(gV1, symV1), (gP1, symP1), (gV2, symV2), (gP2, symP2), (gCZ, symCZ)].all
      (fun p => (List.range 4).all (fun k => image4 p.1 k == col p.2 k)) = true := by
  decide +kernel

/-- `ω(e_i, e_j)` is reproduced by the columns `ci, cj`. -/
def pairOK (i j ci cj : Nat) : Bool := omega ci cj == omega (2 ^ i) (2 ^ j)

/-- Count of column quadruples `c0, c1, c2, c3 < 16` (all `2^16` F2 4x4 matrices) whose
columns reproduce `ω` on every basis pair `i < j`. A branch is cut as soon as one pair
fails; a cut branch holds no solutions, so the count still ranges over all `2^16`. -/
def sp4Count : Nat :=
  (List.range 16).foldl (fun a c0 =>
    (List.range 16).foldl (fun a c1 => if pairOK 0 1 c0 c1 then
      (List.range 16).foldl (fun a c2 => if pairOK 0 2 c0 c2 && pairOK 1 2 c1 c2 then
        (List.range 16).foldl (fun a c3 =>
          if pairOK 0 3 c0 c3 && pairOK 1 3 c1 c3 && pairOK 2 3 c2 c3 then a + 1 else a) a
      else a) a
    else a) a) 0

/-- `ω` is alternating and symmetric on the 16 vectors, so the pairs `i < j` decide `isSymp4`. -/
theorem omega_alt_symm :
    (List.range 16).all (fun u => omega u u == 0 &&
      (List.range 16).all (fun v => omega u v == omega v u)) = true := by
  decide +kernel

theorem sp4_card : sp4Count = 720 := by decide +kernel

/-- Breadth-first closure with a bit-field visited set. -/
def bfsStep (gens : List Nat) (front : List Nat) (seen : Nat) : List Nat × Nat :=
  front.foldl (fun (acc : List Nat × Nat) m => gens.foldl (fun (acc : List Nat × Nat) g =>
    let m' := compose m g
    if (acc.2 >>> m') % 2 == 1 then acc else (m' :: acc.1, acc.2 ||| (1 <<< m'))) acc) ([], seen)

def bfs (gens : List Nat) : Nat → List Nat → Nat → List Nat → List Nat
  | 0, _, _, all => all
  | n + 1, front, seen, all =>
    let r := bfsStep gens front seen
    if r.1.isEmpty then all else bfs gens n r.1 r.2 (all ++ r.1)

def generated (gens : List Nat) : List Nat := bfs gens 40 [symI] (1 <<< symI) [symI]

theorem two_generated_card : (generated [symV1, symP1, symV2, symP2, symCZ]).length = 720 := by
  decide +kernel

theorem two_generated_symplectic :
    (generated [symV1, symP1, symV2, symP2, symCZ]).all isSymp4 = true := by decide +kernel

theorem two_without_cz : (generated [symV1, symP1, symV2, symP2]).length = 36 := by decide +kernel

end CheapPhases.M2
