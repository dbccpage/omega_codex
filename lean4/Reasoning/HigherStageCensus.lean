/-! Source slices and target mappings are recorded in the companion proof table. -/
namespace Reasoning.HigherStageCensus

structure Complex where
  c0 : List Nat
  c1 : List (Nat × Nat)
  c2 : List (Nat × Nat × Nat)
  c3 : List (Nat × Nat × Nat × Nat)
deriving Repr, DecidableEq

def emptyComplex : Complex := ⟨[], [], [], []⟩

def shell1 (C : Complex) (i j : Nat) : Bool :=
  (decide (i ∈ C.c0)) && (decide (j ∈ C.c0)) && (i != j)
    && !(decide ((i, j) ∈ C.c1))

def edgeIn (C : Complex) (i j : Nat) : Bool :=
  decide ((i, j) ∈ C.c1)

def shell2 (C : Complex) (i j k : Nat) : Bool :=
  edgeIn C i j && edgeIn C j k && edgeIn C i k
    && !(decide ((i, j, k) ∈ C.c2))

def triIn (C : Complex) (i j k : Nat) : Bool :=
  decide ((i, j, k) ∈ C.c2)

def shell3 (C : Complex) (i j k l : Nat) : Bool :=
  triIn C j k l && triIn C i k l && triIn C i j l && triIn C i j k
    && !(decide ((i, j, k, l) ∈ C.c3))

inductive CEvent where
  | addV (v : Nat)
  | addE (i j : Nat)
  | addT (i j k : Nat)
  | addQ (i j k l : Nat)
deriving Repr, DecidableEq

def cstep (C : Complex) : CEvent → Complex
  | .addV v => if v ∈ C.c0 then C else { C with c0 := C.c0 ++ [v] }
  | .addE i j =>
      if shell1 C i j then { C with c1 := C.c1 ++ [(i, j)] } else C
  | .addT i j k =>
      if shell2 C i j k then { C with c2 := C.c2 ++ [(i, j, k)] }
      else C
  | .addQ i j k l =>
      if shell3 C i j k l then
        { C with c3 := C.c3 ++ [(i, j, k, l)] }
      else C

def creplay (h : List CEvent) (C : Complex) : Complex :=
  h.foldl cstep C

def k4Events : List CEvent :=
  [.addV 0, .addV 1, .addV 2, .addV 3,
   .addE 0 1, .addE 1 2, .addE 2 3, .addE 0 2, .addE 1 3,
   .addE 0 3,
   .addT 0 1 2, .addT 0 1 3, .addT 0 2 3, .addT 1 2 3,
   .addQ 0 1 2 3]

def k4 : Complex := creplay k4Events emptyComplex

def altNum (C : Complex) : Int :=
  (C.c0.length : Int) - (C.c1.length : Int)
    + (C.c2.length : Int) - (C.c3.length : Int)

theorem altNum_not_invariant :
    altNum (creplay (k4Events.take 4) emptyComplex) ≠ altNum (creplay (k4Events.take 10) emptyComplex) ∧
    altNum (cstep k4 (.addV 4)) = 2 := by
  decide

end Reasoning.HigherStageCensus
