import Lean

namespace Reasoning.GradeTwo.Source25Future

structure Table (S A O P : Type) where
  present : S → O
  probe : S → A → P
  child : S → A → Option S
  occurrences : S → A → Nat

def Key (A O P : Type) : Nat → Type
  | 0 => O × Option (A → P)
  | h + 1 => O × (A → P × Nat × Option (Key A O P h))

def signature {S A O P : Type} (table : Table S A O P) (terminalProbes : Bool) :
    (h : Nat) → S → Key A O P h
  | 0, s => (table.present s, if terminalProbes then some (table.probe s) else none)
  | h + 1, s => (table.present s, fun a =>
    (table.probe s a, table.occurrences s a, (table.child s a).map (signature table terminalProbes h)))

def childrenAgree {S : Type} (rel : S → S → Prop) : Option S → Option S → Prop
  | none, none => True
  | some x, some y => rel x y
  | _, _ => False

def agrees {S A O P : Type} (table : Table S A O P) (terminalProbes : Bool) :
    Nat → S → S → Prop
  | 0, x, y => table.present x = table.present y ∧
      (terminalProbes = true → ∀ a, table.probe x a = table.probe y a)
  | h + 1, x, y => table.present x = table.present y ∧ ∀ a,
      table.probe x a = table.probe y a ∧ table.occurrences x a = table.occurrences y a ∧
      childrenAgree (agrees table terminalProbes h) (table.child x a) (table.child y a)

theorem signature_correct {S A O P : Type} (table : Table S A O P) (terminalProbes : Bool)
    (h : Nat) (x y : S) :
    signature table terminalProbes h x = signature table terminalProbes h y ↔
      agrees table terminalProbes h x y := by
  induction h generalizing x y with
  | zero =>
    change ((table.present x, if terminalProbes then some (table.probe x) else none) :
      O × Option (A → P)) = (table.present y, if terminalProbes then some (table.probe y) else none) ↔ _
    cases terminalProbes <;> simp [agrees, Prod.mk.injEq, funext_iff]
  | succ h ih =>
    have childKey (x y : Option S) :
        x.map (signature table terminalProbes h) = y.map (signature table terminalProbes h) ↔
          childrenAgree (agrees table terminalProbes h) x y := by
      cases x <;> cases y <;> simp [childrenAgree, ih]
    let entry (s : S) (a : A) :=
      (table.probe s a, table.occurrences s a, (table.child s a).map (signature table terminalProbes h))
    change ((table.present x, entry x) : O × (A → P × Nat × Option (Key A O P h))) =
      (table.present y, entry y) ↔ _
    simp only [entry, agrees, Prod.mk.injEq, funext_iff, childKey]

theorem horizon_refines {S A O P : Type} (table : Table S A O P) (terminalProbes : Bool)
    (h : Nat) (x y : S) : agrees table terminalProbes (h + 1) x y → agrees table terminalProbes h x y := by
  induction h generalizing x y with
  | zero =>
    rintro ⟨obs, future⟩
    exact ⟨obs, fun _ a => (future a).1⟩
  | succ h ih =>
    rintro ⟨obs, future⟩
    refine ⟨obs, fun a => ?_⟩
    obtain ⟨probe, occurrences, next⟩ := future a
    refine ⟨probe, occurrences, ?_⟩
    cases hx : table.child x a <;> cases hy : table.child y a <;>
      simp only [hx, hy, childrenAgree] at next ⊢
    all_goals first | trivial | exact next | exact ih _ _ next

theorem class_index_correct {K : Type} [BEq K] [LawfulBEq K] (keys : List K) (x y : K)
    (hx : x ∈ keys) (hy : y ∈ keys) : keys.idxOf x = keys.idxOf y ↔ x = y := by
  constructor
  · intro h
    have bx := List.idxOf_lt_length_of_mem hx
    have by' := List.idxOf_lt_length_of_mem hy
    calc
      x = keys[keys.idxOf x] := (List.getElem_idxOf bx).symm
      _ = keys[keys.idxOf y] := by simp only [h]
      _ = y := List.getElem_idxOf by'
  · rintro rfl
    rfl

abbrev Count := Bool × Nat

def clipped (xs : List Count) : List Count := xs.map fun x => (x.1, min 2 x.2)

def mass (xs : List Count) : Nat := (xs.map Prod.snd).sum

def signedEntry (x : Count) : Int := if x.1 then (x.2 : Int) else -(x.2 : Int)

def signedTotal (xs : List Count) : Int := (xs.map signedEntry).sum

private theorem clipped_small {xs ys : List Count} (h : mass xs ≤ 1)
    (same : clipped xs = clipped ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [clipped]
  | cons x xs ih =>
    cases ys with
    | nil => simp [clipped] at same
    | cons y ys =>
      obtain ⟨⟨sign, count⟩, tail⟩ := by simpa only [clipped, List.map_cons, List.cons.injEq, Prod.mk.injEq] using same
      have bound : x.2 + mass xs ≤ 1 := by simpa only [mass, List.map_cons, List.sum_cons] using h
      have head : x = y := Prod.ext sign (by omega)
      rw [head, ih (by omega) tail]

theorem recover_single_positive (sigma known : Int) (x : Nat) (h : sigma = known + x) :
    sigma - known = (x : Int) := by omega

theorem recover_single_negative (sigma known : Int) (x : Nat) (h : sigma = known - x) :
    known - sigma = (x : Int) := by omega

theorem clipped_report_injective (xs ys : List Count)
    (hx : mass xs ≤ 4) (hy : mass ys ≤ 4)
    (hc : clipped xs = clipped ys) (hs : signedTotal xs = signedTotal ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [clipped]
  | cons x xs ih =>
    cases ys with
    | nil => simp [clipped] at hc
    | cons y ys =>
      obtain ⟨⟨sign, count⟩, tail⟩ := by simpa only [clipped, List.map_cons, List.cons.injEq, Prod.mk.injEq] using hc
      have bx : x.2 + mass xs ≤ 4 := by simpa only [mass, List.map_cons, List.sum_cons] using hx
      have by' : y.2 + mass ys ≤ 4 := by simpa only [mass, List.map_cons, List.sum_cons] using hy
      have total : signedEntry x + signedTotal xs = signedEntry y + signedTotal ys := by
        simpa only [signedTotal, List.map_cons, List.sum_cons] using hs
      by_cases eq : x.2 = y.2
      · have head : x = y := Prod.ext sign eq
        have ts : signedTotal xs = signedTotal ys := by rw [head] at total; omega
        rw [head, ih ys (by omega) (by omega) tail ts]
      · have sameTail : xs = ys := by
          by_cases larger : x.2 > y.2
          · exact clipped_small (by omega) tail
          · exact (clipped_small (by omega) tail.symm).symm
        rw [sameTail] at total
        simp only [signedEntry, sign] at total
        split at total <;> omega

theorem mass_five_clipping_counterexample :
    let x : List Count := [(true, 3), (true, 2)]
    let y : List Count := [(true, 2), (true, 3)]
    mass x = 5 ∧ mass y = 5 ∧ clipped x = clipped y ∧ signedTotal x = signedTotal y ∧ x ≠ y := by
  decide +kernel

end Reasoning.GradeTwo.Source25Future
