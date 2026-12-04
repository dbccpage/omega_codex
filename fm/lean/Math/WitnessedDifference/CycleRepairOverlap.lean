import WitnessedDifference.CycleRepairWeightBlocks

namespace WitnessedDifference.CycleRepairOverlap
open CycleL1Minimum
open CycleRepairWeightBlocks (Sector weight localCost)
open Obstruction (qabs sumOver sumOver_le sumOver_nil sumOver_cons)

abbrev Chart {n : Nat} (sectors : Fin n → Sector) (V : Type) :=
  (i : Fin n) → Fin (sectors i).size → V

def zeroVertex (s : Sector) : Fin s.size := ⟨0, Nat.zero_lt_of_lt s.light.isLt⟩

def canonical (s : Sector) (v : Fin s.size) : Int :=
  concPot s.size s.claims s.light.val v.val

def Strict (s : Sector) : Prop :=
  ∀ e : Fin s.size, e ≠ s.light → s.price s.light.val < s.price e.val

def localView {V : Type} (s : Sector) (place : Fin s.size → V) (u : V → Int) (j : Nat) : Int :=
  u (place ⟨j % s.size, Nat.mod_lt _ (Nat.zero_lt_of_lt s.light.isLt)⟩)

private theorem view_on_vertex {V : Type} (s : Sector) (place : Fin s.size → V)
    (u : V → Int) (v : Fin s.size) : localView s place u v.val = u (place v) := by
  unfold localView
  rw [show (⟨v.val % s.size, Nat.mod_lt _ (Nat.zero_lt_of_lt s.light.isLt)⟩ : Fin s.size) =
    v from Fin.ext (Nat.mod_eq_of_lt v.isLt)]

private theorem weight_cast (s : Sector) :
    (weight s : Int) = (s.price s.light.val : Int) * qabs (hol s.size s.claims) := by
  unfold weight
  rw [Int.natCast_mul, Int.toNat_of_nonneg (qabs_nonneg _)]

private theorem lower (s : Sector) (p : Nat → Int) : (weight s : Int) ≤ localCost s p := by
  rw [weight_cast]
  exact cycle_lower_bound s.size _ _ _ (by omega)
    (fun e he => Int.ofNat_le.mpr (s.lightest ⟨e, he⟩)) p

/-- With a strictly lightest edge the minimizing potential is fixed
    on the cycle after subtracting its value at vertex zero. -/
theorem minimum_fixes_relative_potential (s : Sector) (strict : Strict s)
    (p : Nat → Int) (minimum : localCost s p = (weight s : Int)) (v : Fin s.size) :
    p v.val - p 0 = canonical s v := by
  rw [weight_cast] at minimum
  obtain ⟨off, on⟩ := cycle_unique_residual s.size (fun e => (s.price e : Int))
    s.claims s.light.val s.light.isLt (by omega)
    (fun e he different => Int.ofNat_lt.mpr (strict ⟨e,he⟩ (fun eq => different (congrArg Fin.val eq))))
    p minimum
  let chosen := concPot s.size s.claims s.light.val
  have coboundary_agrees (e : Nat) (he : e < s.size) :
      cobd s.size p e = cobd s.size chosen e := by
    have target := concPot_cobd s.size s.claims s.light.val e s.light.isLt he
    change cobd s.size chosen e = _ at target
    by_cases same : e = s.light.val
    · subst e
      rw [if_pos rfl] at target
      omega
    · rw [if_neg same] at target
      have zero := off e he same
      omega
  have along (e : Nat) (he : e < s.size) : p e - p 0 = chosen e := by
    induction e with
    | zero =>
      rw [Int.sub_self]
      rfl
    | succ e ih =>
      have prev : e < s.size := by omega
      have equal := coboundary_agrees e prev
      unfold cobd at equal
      rw [Nat.mod_eq_of_lt prev, Nat.mod_eq_of_lt he] at equal
      have earlier := ih prev
      omega
  exact along v.val v.isLt

def Agree {n : Nat} {V : Type} {sectors : Fin n → Sector} (place : Chart sectors V) : Prop :=
  ∀ (i j : Fin n) (v : Fin (sectors i).size) (w : Fin (sectors j).size),
    place i v = place j w → canonical (sectors i) v = canonical (sectors j) w

def Attains {n : Nat} {V : Type} {sectors : Fin n → Sector}
    (place : Chart sectors V) (u : V → Int) : Prop :=
  ∀ i, localCost (sectors i) (localView (sectors i) (place i) u) = (weight (sectors i) : Int)

private def table {n : Nat} {V : Type} {sectors : Fin n → Sector} (place : Chart sectors V) :
    List (V × Int) :=
  (List.ofFn fun i : Fin n => List.ofFn fun v : Fin (sectors i).size =>
    (place i v, canonical (sectors i) v)).flatten

private theorem mem_table {n : Nat} {V : Type} {sectors : Fin n → Sector}
    (place : Chart sectors V) (entry : V × Int) :
    entry ∈ table place ↔
      ∃ i : Fin n, ∃ v : Fin (sectors i).size, (place i v, canonical (sectors i) v) = entry := by
  unfold table
  constructor
  · intro member
    obtain ⟨rows, listed, item⟩ := List.mem_flatten.mp member
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp listed
    exact ⟨i,List.mem_ofFn.mp item⟩
  · rintro ⟨i,v,eq⟩
    exact List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,List.mem_ofFn.mpr ⟨v,eq⟩⟩

private def lookup {V : Type} [DecidableEq V] (key : V) : List (V × Int) → Int
  | [] => 0
  | e :: entries => if e.1 = key then e.2 else lookup key entries

private theorem lookup_of_consistent {V : Type} [DecidableEq V] (key : V) (value : Int)
    (entries : List (V × Int)) (present : (key,value) ∈ entries)
    (agrees : ∀ e ∈ entries, e.1 = key → e.2 = value) :
    lookup key entries = value := by
  induction entries with
  | nil => simp at present
  | cons e entries ih =>
    unfold lookup
    split
    · rename_i same
      exact agrees e List.mem_cons_self same
    · rename_i different
      have presentTail := (List.mem_cons.mp present).resolve_left
        (fun eq => different (congrArg Prod.fst eq).symm)
      exact ih presentTail (fun x hx => agrees x (List.mem_cons_of_mem _ hx))

def assemble {n : Nat} {V : Type} [DecidableEq V] {sectors : Fin n → Sector}
    (place : Chart sectors V) (key : V) : Int := lookup key (table place)

theorem assemble_recovers_vertex {n : Nat} {V : Type} [DecidableEq V] {sectors : Fin n → Sector}
    (place : Chart sectors V) (agree : Agree place) (i : Fin n) (v : Fin (sectors i).size) :
    assemble place (place i v) = canonical (sectors i) v := by
  apply lookup_of_consistent
  · exact (mem_table _ _).mpr ⟨i,v,rfl⟩
  · intro e member same
    obtain ⟨j,w,rfl⟩ := (mem_table _ _).mp member
    exact agree j i w v same

theorem assemble_attains {n : Nat} {V : Type} [DecidableEq V] {sectors : Fin n → Sector}
    (place : Chart sectors V) (agree : Agree place) : Attains place (assemble place) := by
  intro i
  let s := sectors i
  let canonicalPotential := concPot s.size s.claims s.light.val
  have edgeAgreement (e : Nat) :
      cobd s.size (localView s (place i) (assemble place)) e = cobd s.size canonicalPotential e := by
    unfold cobd
    let a : Fin s.size := ⟨(e+1)%s.size, Nat.mod_lt _ (Nat.zero_lt_of_lt s.light.isLt)⟩
    let b : Fin s.size := ⟨e%s.size, Nat.mod_lt _ (Nat.zero_lt_of_lt s.light.isLt)⟩
    rw [view_on_vertex s (place i) _ a, view_on_vertex s (place i) _ b,
      assemble_recovers_vertex place agree i a, assemble_recovers_vertex place agree i b]
    rfl
  change localCost s _ = _
  have sameCost : localCost s (localView s (place i) (assemble place)) =
      localCost s canonicalPotential := by
    unfold localCost cost
    exact sumOver_congr _ _ _ (fun e _ => by rw [edgeAgreement])
  rw [sameCost, weight_cast]
  exact cycle_attained _ _ _ _ s.light.isLt

theorem joint_minimum_iff_overlap_agrees {n : Nat} {V : Type} [DecidableEq V]
    {sectors : Fin n → Sector} (place : Chart sectors V) (root : V)
    (sharesRoot : ∀ i, place i (zeroVertex (sectors i)) = root)
    (strict : ∀ i, Strict (sectors i)) : (∃ u : V → Int, Attains place u) ↔ Agree place := by
  constructor
  · rintro ⟨u, attains⟩ i j v w same
    have relative (i : Fin n) (v : Fin (sectors i).size) :
        u (place i v) - u root = canonical (sectors i) v := by
      have recovered := minimum_fixes_relative_potential _ (strict i) _ (attains i) v
      change localView _ _ _ v.val - localView (sectors i) (place i) u
        (zeroVertex (sectors i)).val = _ at recovered
      rw [view_on_vertex, view_on_vertex, sharesRoot] at recovered
      exact recovered
    rw [← relative i v, ← relative j w, same]
  · intro agree
    exact ⟨assemble place, assemble_attains place agree⟩

def checkOverlap {n : Nat} {V : Type} [DecidableEq V] {sectors : Fin n → Sector}
    (place : Chart sectors V) : Bool :=
  let entries := table place
  entries.all fun x => entries.all fun y => decide (x.1 = y.1 → x.2 = y.2)

theorem overlap_check_exact {n : Nat} {V : Type} [DecidableEq V] {sectors : Fin n → Sector}
    (place : Chart sectors V) : checkOverlap place = true ↔ Agree place := by
  simp only [checkOverlap, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro agrees i j v w same
    exact agrees _ ((mem_table _ _).mpr ⟨i, v, rfl⟩) _
      ((mem_table _ _).mpr ⟨j, w, rfl⟩) same
  · intro agree x xMember y yMember same
    obtain ⟨i, v, rfl⟩ := (mem_table _ _).mp xMember
    obtain ⟨j, w, rfl⟩ := (mem_table _ _).mp yMember
    exact agree i j v w same

def gap {n : Nat} {V : Type} {sectors : Fin n → Sector} (place : Chart sectors V) (u : V → Int) : Int :=
  sumOver (List.ofFn fun i : Fin n => i)
    (fun i => localCost (sectors i) (localView (sectors i) (place i) u) - (weight (sectors i) : Int))

private theorem sum_zero {A : Type} (xs : List A) : sumOver xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => rw [sumOver_cons, ih]; rfl

theorem disagreement_forces_positive_gap {n : Nat} {V : Type} [DecidableEq V]
    {sectors : Fin n → Sector} (place : Chart sectors V) (root : V)
    (sharesRoot : ∀ i, place i (zeroVertex (sectors i)) = root)
    (strict : ∀ i, Strict (sectors i)) (disagrees : ¬ Agree place) (u : V → Int) :
    1 ≤ gap place u := by
  let excess (i : Fin n) := localCost (sectors i) (localView (sectors i) (place i) u) - (weight (sectors i) : Int)
  have nonnegative (i : Fin n) : 0 ≤ excess i :=
    Int.sub_nonneg_of_le (lower (sectors i) _)
  have bound := sumOver_le (List.ofFn fun i : Fin n => i) (fun _ => 0) excess (fun i _ => nonnegative i)
  rw [sum_zero] at bound
  change 1 ≤ sumOver (List.ofFn fun i : Fin n => i) excess
  by_cases zero : sumOver (List.ofFn fun i : Fin n => i) excess = 0
  · have all := sumOver_nonneg_zero _ excess (fun i _ => nonnegative i) zero
    have attained : Attains place u := by
      intro i
      have solved : excess i = 0 := all i (List.mem_ofFn.mpr ⟨i,rfl⟩)
      exact Int.sub_eq_zero.mp solved
    exact (disagrees ((joint_minimum_iff_overlap_agrees place root sharesRoot strict).mp ⟨u,attained⟩)).elim
  · omega

#print axioms minimum_fixes_relative_potential
#print axioms assemble_recovers_vertex
#print axioms assemble_attains
#print axioms joint_minimum_iff_overlap_agrees
#print axioms overlap_check_exact
#print axioms disagreement_forces_positive_gap
end WitnessedDifference.CycleRepairOverlap
