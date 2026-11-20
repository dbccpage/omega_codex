import WitnessedDifference.CarryingMapObstruction
import Computation.CircuitCounting

/-! OWE-38. An asserted edge in either orientation separates its two colours.
Restricting a colouring to a clique gives a duplicate-free list of colours. -/
namespace WitnessedDifference.CliqueSplit

open WitnessedDifference.CarryingMapObstruction
open OmegaCodex.Computation.CircuitCounting (nodup_length_le_of_subset)

def Joined (s : St) (x y : Nat) : Prop := (x,y) ∈ s.A ∨ (y,x) ∈ s.A

def Clique (s : St) (xs : List Nat) : Prop :=
  xs ⊆ s.T ∧ xs.Nodup ∧ xs.Pairwise (Joined s)

theorem clique_bound {s : St} {xs : List Nat} {k : Nat}
    (h : Clique s xs) (colouring : Split s k) : xs.length ≤ k := by
  obtain ⟨c,hc⟩ := colouring
  have distinct : (xs.map c).Nodup := by
    apply List.pairwise_map.mpr
    apply h.2.2.imp
    intro x y e
    rcases e with e | e
    · exact hc (x,y) e
    · exact Ne.symm (hc (y,x) e)
  simpa using nodup_length_le_of_subset (xs.map c) (List.finRange k) distinct
    (fun x _ => List.mem_finRange x)

theorem least_split_clique_bound {s : St} {xs : List Nat} {k : Nat}
    (h : Clique s xs) (least : LeastSplit s k) : xs.length ≤ k := clique_bound h least.1

def pentagon : St := ⟨[0,1,2,3,4], [(0,1),(1,2),(2,3),(3,4),(4,0)], 0,1⟩

theorem pentagon_clique_at_most_two (xs : List Nat) (h : Clique pentagon xs) :
    xs.length ≤ 2 := by
  match xs with
  | [] | [_] | [_,_] => simp
  | x :: y :: z :: tail =>
    obtain ⟨hx,hyz⟩ := List.pairwise_cons.mp h.2.2
    have hxy := hx y (by simp)
    have hxz := hx z (by simp)
    have hyz' := (List.pairwise_cons.mp hyz).1 z (by simp)
    simp [Joined,pentagon] at hxy hxz hyz'
    omega

theorem pentagon_clique_two : Clique pentagon [0,1] := by
  simp [Clique,Joined,pentagon,List.subset_def]

theorem pentagon_least_three : LeastSplit pentagon 3 := by
  constructor
  · refine ⟨fun x => if x = 4 then 2 else if x % 2 = 0 then 0 else 1, ?_⟩
    intro p hp
    simp [pentagon] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide
  · rintro k ⟨c,hc⟩
    apply Nat.ge_of_not_lt
    intro hk
    let f (x : Nat) : Fin 2 := ⟨(c x).val, by have := (c x).isLt; omega⟩
    have edge (x y : Nat) (e : (x,y) ∈ pentagon.A) : f x ≠ f y :=
      fun eq => hc (x,y) e (Fin.ext (congrArg (fun v : Fin 2 => v.val) eq))
    have odd : ∀ a b c d e : Fin 2, a ≠ b → b ≠ c → c ≠ d → d ≠ e → e ≠ a → False := by
      intro a b c d e hab hbc hcd hde hea
      omega
    exact odd _ _ _ _ _ (edge 0 1 (by decide)) (edge 1 2 (by decide))
      (edge 2 3 (by decide)) (edge 3 4 (by decide)) (edge 4 0 (by decide))

end WitnessedDifference.CliqueSplit
