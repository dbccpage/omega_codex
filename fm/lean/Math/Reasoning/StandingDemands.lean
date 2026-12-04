/-! Growth and pairwise demands under an explicit Boolean commitment.

Adapted from dbccpage/19L57G1 at 217130a61a1c591d42f746f7508ffa27b6f7b03b,
research/standing_commitment/lean/StandingCommitment/{Base,Commitment}.lean. -/

namespace Reasoning.StandingDemands

abbrev View := List Nat

abbrev Req := Nat × Nat

structure World where
  data : List Nat
  views : List View
  reqs : List Req
  refusals : List Req
  budget : Nat
  augLicensed : Bool
  notes : List Nat
deriving Repr, DecidableEq

def genesis : World := ⟨[], [], [], [], 0, true, []⟩

def sepB (c : View) (i j : Nat) : Bool :=
  (decide (i ∈ c)) != (decide (j ∈ c))

def satB (w : World) (r : Req) : Bool :=
  w.views.any (fun c => sepB c r.1 r.2)

namespace Standing

def pairsOf : List Nat → List Req
  | [] => []
  | d :: rest => rest.map (fun e => (d, e)) ++ pairsOf rest

theorem pairsOf_cons (d : Nat) (rest : List Nat) :
    pairsOf (d :: rest) = rest.map (fun e => (d, e)) ++ pairsOf rest := rfl

theorem pairsOf_mem : ∀ {l : List Nat} {r : Req}, r ∈ pairsOf l → r.1 ∈ l ∧ r.2 ∈ l
  | [], r, h => absurd h (by simp [pairsOf])
  | d :: rest, r, h => by
    rw [pairsOf_cons, List.mem_append] at h
    rcases h with hl | hr
    · rcases List.mem_map.mp hl with ⟨e, he, hre⟩
      subst hre
      exact ⟨List.mem_cons_self, List.mem_cons_of_mem d he⟩
    · have := pairsOf_mem hr
      exact ⟨List.mem_cons_of_mem d this.1, List.mem_cons_of_mem d this.2⟩

theorem pairsOf_length_cons (d : Nat) (rest : List Nat) :
    (pairsOf (d :: rest)).length = rest.length + (pairsOf rest).length := by
  rw [pairsOf_cons, List.length_append, List.length_map]

structure Commitment where
  holds : Nat → Nat → Bool
  irrefl : ∀ i, holds i i = false

def total : Commitment where
  holds i j := i != j
  irrefl i := bne_self_eq_false i

def empty : Commitment where
  holds _ _ := false
  irrefl _ := rfl

def demands (C : Commitment) (w : World) : List Req :=
  (pairsOf w.data).filter (fun r => C.holds r.1 r.2 && !satB w r)

theorem demands_congr (C : Commitment) {w w' : World}
    (hd : w.data = w'.data) (hv : w.views = w'.views) :
    demands C w = demands C w' := by
  have hs : ∀ r : Req, satB w r = satB w' r := by
    intro r; show w.views.any _ = w'.views.any _; rw [hv]
  simp only [demands, hd, hs]

def grow (w : World) (d : Nat) : World := { w with data := d :: w.data }

theorem satB_grow (w : World) (d : Nat) (r : Req) : satB (grow w d) r = satB w r := rfl

theorem demands_grow (C : Commitment) (w : World) (d : Nat) :
    demands C (grow w d)
      = (w.data.map (fun e => (d, e))).filter
          (fun r => C.holds r.1 r.2 && !satB w r)
        ++ demands C w := by
  simp only [demands, grow, pairsOf_cons, List.filter_append, satB]

theorem demands_persist_under_growth (C : Commitment) (w : World) (d : Nat)
    {r : Req} (h : r ∈ demands C w) : r ∈ demands C (grow w d) := by
  rw [demands_grow]
  exact List.mem_append_right _ h

theorem growth_generates (C : Commitment) (w : World) (d e : Nat)
    (hfresh : d ∉ w.data) (hmem : e ∈ w.data)
    (hC : C.holds d e = true) (hsep : satB w (d, e) = false) :
    (d, e) ∈ demands C (grow w d) ∧ (d, e) ∉ demands C w := by
  constructor
  · rw [demands_grow]
    refine List.mem_append_left _ ?_
    rw [List.mem_filter]
    refine ⟨List.mem_map.mpr ⟨e, hmem, rfl⟩, ?_⟩
    show (C.holds d e && !satB w (d, e)) = true
    rw [hC, hsep]; rfl
  · intro hbad
    have := (List.mem_filter.mp hbad).1
    exact hfresh (pairsOf_mem this).1

theorem demand_count_grows (w : World) (d : Nat)
    (hnoviews : w.views = []) (hfresh : d ∉ w.data) :
    (demands total (grow w d)).length
      = w.data.length + (demands total w).length := by
  have hsat : ∀ r : Req, satB w r = false := by
    intro r; show w.views.any _ = false; rw [hnoviews]; rfl
  have hkeep : ∀ r : Req, r ∈ w.data.map (fun e => (d, e)) →
      ((total.holds r.1 r.2 && !satB w r) = true) := by
    intro r hr
    rcases List.mem_map.mp hr with ⟨e, he, hre⟩
    subst hre
    have hne : d ≠ e := fun h => hfresh (h ▸ he)
    show ((d != e) && !satB w (d, e)) = true
    rw [hsat, bne_iff_ne.mpr hne]; rfl
  rw [demands_grow, List.length_append]
  congr 1
  rw [List.filter_eq_self.mpr hkeep, List.length_map]

theorem filter_of_false {α : Type} (p : α → Bool) (hp : ∀ a, p a = false) :
    ∀ l : List α, l.filter p = []
  | [] => rfl
  | a :: t => by
      rw [List.filter_cons, hp a]
      exact filter_of_false p hp t

theorem empty_commitment_has_no_demand (w : World) : demands empty w = [] :=
  filter_of_false _ (fun _ => rfl) (pairsOf w.data)

theorem empty_commitment_generates_nothing (w : World) (ds : List Nat) :
    demands empty (ds.foldl grow w) = [] :=
  empty_commitment_has_no_demand _

theorem accounting_instance :
    (demands total ⟨[1, 2, 3], [], [], [], 0, true, []⟩).length = 3
      ∧ (demands total (grow ⟨[1, 2, 3], [], [], [], 0, true, []⟩ 4)).length = 6
      ∧ (demands total (grow (grow ⟨[1, 2, 3], [], [], [], 0, true, []⟩ 4) 5)).length
          = 10 := by
  decide

theorem demand_equations (C : Commitment) (w : World) (d : Nat) :
    demands C w = (pairsOf w.data).filter (fun r => C.holds r.1 r.2 && !satB w r) ∧
    grow w d = { w with data := d :: w.data } := ⟨rfl,rfl⟩

end Standing
end Reasoning.StandingDemands
