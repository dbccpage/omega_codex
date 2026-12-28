import SnfRetirement.BqnfSlice
import CochainHodgeAndFsp

/-!
# SimplicialBoundaryHomology — GBQNF and General Simplicial Homology (ANA-057 v0.8.0, slice 2)

AuthorityEffect: None. `certified_implies_authorized: false`.

Obligations addressed:
- `obl.gbqnf.stokes_nilpotence_identity` (15): `gbqnf_stokes_nilpotence`,
  `gbqnf_stokes_nilpotence_vertices` — `d1 (d0 α) = 0` on an oriented
  2-face of a finite 2-complex, for an arbitrary vertex type.
- `obl.gbqnf.coboundary_repair_soundness` (16):
  `gbqnf_coboundary_repair_soundness` (generic, over any
  `CochainComplex` from `CochainHodgeAndFsp`, with the repair action and
  its laws as hypotheses) and `declared_face_exact_repair` (the declared
  triangle face instance).
- `obl.tsnf.boundary_nilpotence_identity` (17): `face_face` (the
  simplicial face identity for ordered simplices `Fin (k+1) → V`, for all
  `k`) and `tsnf_boundary_squared_eval_zero` (the alternating boundary of
  the boundary of a simplex, evaluated against any test function, is
  zero, for all `k`).
- `obl.tsnf.euler_poincare_invariance` (18): `euler_poincare` and the
  computed instance `euler_poincare_two_simplex`. Scope for (18) is
  stated openly at the theorem: the inputs are dimension data (natural
  index functions into `Int`) together with the rank-nullity equations,
  the homology-dimension equations, and `dimB n = 0` as hypotheses; the
  alternating-sum identity is derived from those equations. No chain
  complex is constructed inside the proof of (18).

Chain representation for (17): a formal integer linear combination of
simplices is a list of signed simplices `List (Int × List V)`. The
boundary of a vertex list is defined by recursion on the list
(`boundaryList`), which enumerates the vertex-deletion faces with
alternating signs: `∂(v :: τ) = τ - v :: ∂τ` in signed-list form. The
proof of `boundary_squared_eval_zero` is by induction on the vertex
list; the induction step is the same cancellation that the Fin-level
face identity `face_face` records index by index (the terms pair off
along the two deletion orders). The Fin simplex `σ : Fin (k+1) → V`
enters through its vertex list `List.ofFn σ`.

Lean core only: no Mathlib, no `sorry`, no `admit`, no custom `axiom`,
no `native_decide`, no `Classical.choice`.
-/

set_option autoImplicit false

namespace NormalForms.SimplicialBoundaryHomology

open NormalForms.CochainHodgeAndFsp

/-! ## Obligation 15: Stokes nilpotence on an oriented 2-face -/

/-- `obl.gbqnf.stokes_nilpotence_identity`: for a declared oriented
2-face `t` (three arrows chaining head to tail) over an arbitrary vertex
type, `d1 (d0 α) = 0`. The chaining equations are the face data; the
conclusion is the retired-slice theorem applied to that data. -/
theorem gbqnf_stokes_nilpotence {V : Type} (α : V → Int) (t : SnfRetirement.BqnfSlice.Tri V)
    (h01 : t.a01.tgt = t.a12.src) (h12 : t.a12.tgt = t.a20.src)
    (h20 : t.a20.tgt = t.a01.src) :
    SnfRetirement.BqnfSlice.d1 (SnfRetirement.BqnfSlice.d0 α) t = 0 :=
  SnfRetirement.BqnfSlice.d1_d0_of_declared_face α t h01 h12 h20

/-- The same identity in vertex form: the face on vertices `a, b, c` with
arrows `a → b`, `b → c`, `c → a`. -/
theorem gbqnf_stokes_nilpotence_vertices {V : Type} (α : V → Int) (a b c : V) :
    SnfRetirement.BqnfSlice.d1 (SnfRetirement.BqnfSlice.d0 α) ⟨⟨a, b⟩, ⟨b, c⟩, ⟨c, a⟩⟩ = 0 :=
  SnfRetirement.BqnfSlice.d1_d0_of_declared_face α ⟨⟨a, b⟩, ⟨b, c⟩, ⟨c, a⟩⟩ rfl rfl rfl

/-! ## Obligation 16: coboundary repair soundness -/

/-- `obl.gbqnf.coboundary_repair_soundness`, generic form. The repair
action `applyRepair`, the defect readouts `defectOf` / `defectAfter`, the
subtraction `sub` on 1-cochains, and the state invariant are parameters.
The hypotheses are laws about the action: the action preserves the
invariant (`hpres`), the post-repair defect is the defect minus the
applied coboundary (`hcancel`), and subtraction of a 1-cochain from
itself is the zero 1-cochain (`hsub_self`). From those laws and
exactness of the defect (`K.d0 α = ω`), the conclusions are derived:
the repaired state keeps the invariant and the post-repair defect is
zero. -/
theorem gbqnf_coboundary_repair_soundness {C0 C1 C2 State : Type}
    (K : CochainComplex C0 C1 C2)
    (sub : C1 → C1 → C1)
    (hsub_self : ∀ x : C1, sub x x = K.zero1)
    (invariant : State → Prop)
    (applyRepair : State → C0 → State)
    (defectOf : State → C1)
    (defectAfter : State → C0 → C1)
    (hpres : ∀ (s : State) (α : C0), invariant s → invariant (applyRepair s α))
    (hcancel : ∀ (s : State) (α : C0), defectAfter s α = sub (defectOf s) (K.d0 α))
    (target : State) (α : C0) (ω : C1)
    (htarget : invariant target)
    (hdefect : defectOf target = ω)
    (hexact : K.d0 α = ω) :
    invariant (applyRepair target α) ∧ defectAfter target α = K.zero1 := by
  refine ⟨hpres target α htarget, ?_⟩
  rw [hcancel, hdefect, ← hexact, hsub_self]

/-- The cochain complex of one declared triangle face: 0-cochains are
potentials, 1-cochains are arrow functions, 2-cochains are integers,
`d1` evaluates on the declared face. Nilpotence of this complex is the
theorem `gbqnf_stokes_nilpotence` for that face. -/
def declaredFaceComplex {V : Type} (t : SnfRetirement.BqnfSlice.Tri V)
    (h01 : t.a01.tgt = t.a12.src) (h12 : t.a12.tgt = t.a20.src)
    (h20 : t.a20.tgt = t.a01.src) :
    CochainComplex (V → Int) (SnfRetirement.BqnfSlice.Arrow V → Int) Int where
  zero1 := fun _ => 0
  zero2 := 0
  d0 := SnfRetirement.BqnfSlice.d0
  d1 := fun ω => SnfRetirement.BqnfSlice.d1 ω t
  nilpotent := fun α => SnfRetirement.BqnfSlice.d1_d0_of_declared_face α t h01 h12 h20

/-- The declared-face instance of repair soundness: a closed defect `ω`
on the face that is exact (`ω = d0 α`) repairs to the zero 1-cochain,
and the repaired defect stays closed. -/
theorem declared_face_exact_repair {V : Type} (t : SnfRetirement.BqnfSlice.Tri V)
    (h01 : t.a01.tgt = t.a12.src) (h12 : t.a12.tgt = t.a20.src)
    (h20 : t.a20.tgt = t.a01.src)
    (α : V → Int) (ω : SnfRetirement.BqnfSlice.Arrow V → Int)
    (hclosed : SnfRetirement.BqnfSlice.d1 ω t = 0) (hexact : SnfRetirement.BqnfSlice.d0 α = ω) :
    SnfRetirement.BqnfSlice.d1 (fun e => ω e - SnfRetirement.BqnfSlice.d0 α e) t = 0 ∧
      (fun e => ω e - SnfRetirement.BqnfSlice.d0 α e) = (fun _ => 0) := by
  have hgen := gbqnf_coboundary_repair_soundness
    (declaredFaceComplex t h01 h12 h20)
    (fun x y e => x e - y e)
    (by intro x; funext e; exact Int.sub_self (x e))
    (fun s => SnfRetirement.BqnfSlice.d1 s t = 0)
    (fun s β e => s e - SnfRetirement.BqnfSlice.d0 β e)
    (fun s => s)
    (fun s β e => s e - SnfRetirement.BqnfSlice.d0 β e)
    (by
      intro s β hs
      have hnil := SnfRetirement.BqnfSlice.d1_d0_of_declared_face β t h01 h12 h20
      simp only [SnfRetirement.BqnfSlice.d1] at *
      omega)
    (fun _ _ => rfl)
    ω α ω hclosed rfl hexact
  exact hgen

/-! ## Obligation 17: the simplicial face identity and `∂ ∘ ∂ = 0` -/

/-- The `i`-th face of an ordered simplex `σ : Fin (k+1) → V`: delete
the vertex at index `i`. Indices below `i` are kept; indices at or
above `i` shift by one. -/
def face {V : Type} {k : Nat} (i : Fin (k + 1)) (σ : Fin (k + 1) → V) : Fin k → V :=
  fun j => if (j : Nat) < (i : Nat) then σ ⟨j.val, by omega⟩ else σ ⟨j.val + 1, by omega⟩

/-- The simplicial identity: for `i < j`, deleting face `j` and then
face `i` equals deleting face `i` and then face `j - 1`. Stated for
ordered simplices `Fin (k+2) → V` at every `k`; the proof is a case
split on the position of the running index relative to `i` and `j`. -/
theorem face_face {V : Type} {k : Nat} (σ : Fin (k + 2) → V) (i j : Fin (k + 2))
    (hij : i.val < j.val) :
    face ⟨i.val, by omega⟩ (face j σ) =
      face ⟨j.val - 1, by omega⟩ (face i σ) := by
  funext x
  by_cases h1 : x.val < i.val
  · have h2 : x.val < j.val := by omega
    have h3 : x.val < j.val - 1 := by omega
    simp only [face, h1, h2, h3, ↓reduceIte]
  · by_cases h2 : x.val + 1 < j.val
    · have h3 : x.val < j.val - 1 := by omega
      simp only [face, h1, h2, h3, ↓reduceIte]
    · have h3 : ¬ x.val < j.val - 1 := by omega
      have h4 : ¬ x.val + 1 < i.val := by omega
      simp only [face, h1, h2, h3, h4, ↓reduceIte]

/-- The alternating boundary of a vertex list, as a signed list of
faces: `∂(v :: τ)` is the face `τ` with sign `+1`, followed by the
faces of `τ` with the head vertex reinserted and signs negated. -/
def boundaryList {V : Type} : List V → List (Int × List V)
  | [] => []
  | v :: τ => (1, τ) :: (boundaryList τ).map (fun p => (-p.1, v :: p.2))

/-- One boundary step applied to every term of a signed chain. -/
def chainBoundary {V : Type} : List (Int × List V) → List (Int × List V)
  | [] => []
  | (s, ρ) :: rest => ((boundaryList ρ).map (fun p => (s * p.1, p.2))) ++ chainBoundary rest

/-- Evaluation of a formal integer chain against a test function. -/
def evalChain {V : Type} (φ : List V → Int) : List (Int × List V) → Int
  | [] => 0
  | (s, ρ) :: rest => s * φ ρ + evalChain φ rest

theorem evalChain_append {V : Type} (φ : List V → Int) :
    ∀ l₁ l₂ : List (Int × List V),
      evalChain φ (l₁ ++ l₂) = evalChain φ l₁ + evalChain φ l₂
  | [], _ => by simp [evalChain]
  | (s, ρ) :: rest, l₂ => by
    simp only [List.cons_append, evalChain]
    rw [evalChain_append φ rest l₂]
    omega

theorem evalChain_map_scale {V : Type} (φ : List V → Int) (c : Int) :
    ∀ l : List (Int × List V),
      evalChain φ (l.map (fun p => (c * p.1, p.2))) = c * evalChain φ l
  | [] => by simp [evalChain]
  | (s, ρ) :: rest => by
    simp only [List.map_cons, evalChain]
    rw [evalChain_map_scale φ c rest, Int.mul_add, Int.mul_assoc]

theorem evalChain_map_cons {V : Type} (φ : List V → Int) (v : V) :
    ∀ l : List (Int × List V),
      evalChain φ (l.map (fun p => (p.1, v :: p.2))) =
        evalChain (fun μ => φ (v :: μ)) l
  | [] => by simp [evalChain]
  | (s, ρ) :: rest => by
    simp only [List.map_cons, evalChain]
    rw [evalChain_map_cons φ v rest]

theorem evalChain_map_negCons {V : Type} (φ : List V → Int) (v : V) :
    ∀ l : List (Int × List V),
      evalChain φ (l.map (fun p => (-p.1, v :: p.2))) =
        - evalChain φ (l.map (fun p => (p.1, v :: p.2)))
  | [] => by simp [evalChain]
  | (s, ρ) :: rest => by
    simp only [List.map_cons, evalChain]
    rw [evalChain_map_negCons φ v rest, Int.neg_mul]
    omega

theorem evalChain_chainBoundary_cons {V : Type} (φ : List V → Int)
    (s : Int) (ρ : List V) (rest : List (Int × List V)) :
    evalChain φ (chainBoundary ((s, ρ) :: rest)) =
      s * evalChain φ (boundaryList ρ) + evalChain φ (chainBoundary rest) := by
  simp only [chainBoundary, evalChain_append, evalChain_map_scale]

theorem evalChain_chainBoundary_map_negCons {V : Type} (φ : List V → Int) (v : V) :
    ∀ l : List (Int × List V),
      evalChain φ (chainBoundary (l.map (fun p => (-p.1, v :: p.2)))) =
        - evalChain φ l + evalChain (fun μ => φ (v :: μ)) (chainBoundary l)
  | [] => by simp [chainBoundary, evalChain]
  | (s, ρ) :: rest => by
    simp only [List.map_cons, evalChain_chainBoundary_cons]
    have hρ : evalChain φ (boundaryList (v :: ρ)) =
        φ ρ - evalChain (fun μ => φ (v :: μ)) (boundaryList ρ) := by
      simp only [boundaryList, evalChain, Int.one_mul, evalChain_map_negCons,
        evalChain_map_cons]
      omega
    rw [hρ, evalChain_chainBoundary_map_negCons φ v rest]
    have h1 : (-s) * (φ ρ - evalChain (fun μ => φ (v :: μ)) (boundaryList ρ)) =
        -(s * φ ρ) + s * evalChain (fun μ => φ (v :: μ)) (boundaryList ρ) := by
      rw [Int.mul_sub, Int.neg_mul, Int.neg_mul]
      omega
    rw [h1]
    simp only [evalChain]
    omega

/-- The boundary of the boundary of a vertex list, evaluated against
any test function, is zero. Induction on the list: the head face
contributes `evalChain φ (∂τ)`, the reinserted faces contribute its
negation, and the remaining double-boundary term is the induction
hypothesis at the shifted test function `μ ↦ φ (v :: μ)`. -/
theorem boundary_squared_eval_zero {V : Type} (φ : List V → Int) :
    ∀ σ : List V, evalChain φ (chainBoundary (boundaryList σ)) = 0
  | [] => by simp [boundaryList, chainBoundary, evalChain]
  | v :: τ => by
    have ihτ := boundary_squared_eval_zero φ τ
    have ihτ' := boundary_squared_eval_zero (fun μ => φ (v :: μ)) τ
    simp only [boundaryList, evalChain_chainBoundary_cons, Int.one_mul,
      evalChain_chainBoundary_map_negCons]
    omega

/-- `obl.tsnf.boundary_nilpotence_identity`: for an ordered simplex
`σ : Fin (k+1) → V` at every `k` (in particular every `k ≥ 2`), the
alternating boundary of its boundary, evaluated against any test
function on `(k-1)`-vertex lists, is zero. The simplex enters through
its vertex list `List.ofFn σ`; the index-level content is the face
identity `face_face`. -/
theorem tsnf_boundary_squared_eval_zero {V : Type} (k : Nat)
    (σ : Fin (k + 1) → V) (φ : List V → Int) :
    evalChain φ (chainBoundary (boundaryList (List.ofFn σ))) = 0 :=
  boundary_squared_eval_zero φ (List.ofFn σ)

/-! ## Obligation 18: Euler–Poincaré from rank-nullity dimension data -/

/-- The sign `(-1)^n` as an integer, by recursion. -/
def powNegOne : Nat → Int
  | 0 => 1
  | n + 1 => - powNegOne n

/-- The alternating sum `∑_{k<m} (-1)^k f k` over the first `m` indices. -/
def altSum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => altSum f n + powNegOne n * f n

theorem altSum_congr {f g : Nat → Int} :
    ∀ m, (∀ k, k < m → f k = g k) → altSum f m = altSum g m
  | 0, _ => rfl
  | n + 1, h => by
    simp only [altSum]
    rw [altSum_congr n (fun k hk => h k (by omega)), h n (by omega)]

theorem altSum_add (f g : Nat → Int) :
    ∀ m, altSum (fun k => f k + g k) m = altSum f m + altSum g m
  | 0 => rfl
  | n + 1 => by
    simp only [altSum]
    rw [altSum_add f g n, Int.mul_add]
    omega

theorem altSum_sub (f g : Nat → Int) :
    ∀ m, altSum (fun k => f k - g k) m = altSum f m - altSum g m
  | 0 => rfl
  | n + 1 => by
    simp only [altSum]
    rw [altSum_sub f g n, Int.mul_sub]
    omega

/-- The shifted boundary-dimension function: `B_{-1} = 0` at index `0`,
and `B_{k-1}` at index `k ≥ 1`. -/
def bShift (dimB : Nat → Int) (k : Nat) : Int :=
  if k = 0 then 0 else dimB (k - 1)

theorem altSum_bShift (dimB : Nat → Int) :
    ∀ n, altSum (bShift dimB) (n + 1) = - altSum dimB n
  | 0 => by simp [altSum, bShift, powNegOne]
  | n + 1 => by
    show altSum (bShift dimB) (n + 1) + powNegOne (n + 1) * bShift dimB (n + 1) =
      - (altSum dimB n + powNegOne n * dimB n)
    rw [altSum_bShift dimB n]
    have hB : bShift dimB (n + 1) = dimB n := by simp [bShift]
    have hP : powNegOne (n + 1) = - powNegOne n := rfl
    rw [hB, hP, Int.neg_mul]
    omega

/-- `obl.tsnf.euler_poincare_invariance`, at the declared scope: the
inputs are dimension data `dimC, dimZ, dimB, dimH : Nat → Int` for a
chain complex bounded in degrees `0..n`, with hypotheses
`dim C_k = dim Z_k + dim B_{k-1}` (rank-nullity, with `dim B_{-1} = 0`
built into `bShift`), `dim H_k = dim Z_k - dim B_k`, and `dim B_n = 0`.
The alternating-sum identity over `Int`,
`∑ (-1)^k dim C_k = ∑ (-1)^k dim H_k` in degrees `0..n`, is derived
from those equations. -/
theorem euler_poincare (n : Nat) (dimC dimZ dimB dimH : Nat → Int)
    (hC : ∀ k, k ≤ n → dimC k = dimZ k + bShift dimB k)
    (hH : ∀ k, k ≤ n → dimH k = dimZ k - dimB k)
    (hBn : dimB n = 0) :
    altSum dimC (n + 1) = altSum dimH (n + 1) := by
  have eC : altSum dimC (n + 1) =
      altSum dimZ (n + 1) + altSum (bShift dimB) (n + 1) := by
    calc altSum dimC (n + 1)
        = altSum (fun k => dimZ k + bShift dimB k) (n + 1) :=
          altSum_congr (n + 1) (fun k hk => hC k (by omega))
      _ = altSum dimZ (n + 1) + altSum (bShift dimB) (n + 1) :=
          altSum_add dimZ (bShift dimB) (n + 1)
  have eH : altSum dimH (n + 1) = altSum dimZ (n + 1) - altSum dimB (n + 1) := by
    calc altSum dimH (n + 1)
        = altSum (fun k => dimZ k - dimB k) (n + 1) :=
          altSum_congr (n + 1) (fun k hk => hH k (by omega))
      _ = altSum dimZ (n + 1) - altSum dimB (n + 1) :=
          altSum_sub dimZ dimB (n + 1)
  have eB : altSum dimB (n + 1) = altSum dimB n := by
    simp only [altSum]
    rw [hBn]
    simp
  rw [eC, eH, altSum_bShift dimB n, eB]
  omega

/-- Chain dimensions of the filled 2-simplex: `C = (3, 3, 1)`. -/
def triDimC : Nat → Int
  | 0 => 3
  | 1 => 3
  | 2 => 1
  | _ => 0

/-- Cycle dimensions of the filled 2-simplex: `Z = (3, 1, 0)`. -/
def triDimZ : Nat → Int
  | 0 => 3
  | 1 => 1
  | 2 => 0
  | _ => 0

/-- Boundary dimensions of the filled 2-simplex: `B = (2, 1, 0)`. -/
def triDimB : Nat → Int
  | 0 => 2
  | 1 => 1
  | 2 => 0
  | _ => 0

/-- Homology dimensions of the filled 2-simplex: `H = (1, 0, 0)`. -/
def triDimH : Nat → Int
  | 0 => 1
  | 1 => 0
  | 2 => 0
  | _ => 0

/-- The computed instance: for the filled 2-simplex dimension data
(`C = (3,3,1)`, `Z = (3,1,0)`, `B = (2,1,0)`, `H = (1,0,0)`, which
satisfy the rank-nullity and homology equations in degrees `0..2`),
both alternating sums equal `1`. The witness equations are checked by
`rfl` in each degree; the sums are checked by `decide`. -/
theorem euler_poincare_two_simplex :
    altSum triDimC 3 = altSum triDimH 3 ∧ altSum triDimC 3 = 1 ∧
      altSum triDimH 3 = 1 := by
  have hmain := euler_poincare 2 triDimC triDimZ triDimB triDimH
    (by
      intro k hk
      cases k with
      | zero => rfl
      | succ k =>
        cases k with
        | zero => rfl
        | succ k =>
          cases k with
          | zero => rfl
          | succ k => exact absurd hk (by omega))
    (by
      intro k _
      cases k with
      | zero => rfl
      | succ k =>
        cases k with
        | zero => rfl
        | succ k =>
          cases k with
          | zero => rfl
          | succ k => rfl)
    rfl
  refine ⟨hmain, by decide, by decide⟩

#print axioms gbqnf_stokes_nilpotence
#print axioms gbqnf_stokes_nilpotence_vertices
#print axioms gbqnf_coboundary_repair_soundness
#print axioms declared_face_exact_repair
#print axioms face_face
#print axioms boundary_squared_eval_zero
#print axioms tsnf_boundary_squared_eval_zero
#print axioms euler_poincare
#print axioms euler_poincare_two_simplex
#print axioms evalChain_append
#print axioms evalChain_map_scale
#print axioms evalChain_map_cons
#print axioms evalChain_map_negCons
#print axioms evalChain_chainBoundary_cons
#print axioms evalChain_chainBoundary_map_negCons
#print axioms altSum_congr
#print axioms altSum_add
#print axioms altSum_sub
#print axioms altSum_bShift

end NormalForms.SimplicialBoundaryHomology
