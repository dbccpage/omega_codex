/-
Test civilization, slice 1: independence of witnesses.

A civ has `size` actors, the elements of `Fin size`. Each actor may have
observed the claim directly (`observes`), may have taken it from other actors
of the same civ (`heard`), and may wear an institution's uniform
(`authority`). The carrier is closed: `heard` can only name actors of the civ,
and every query names one. The origins of an actor's belief are the observing
actors upstream of it along `heard`. What this slice counts is the number of
distinct declared observing actors reachable through the supplied hearing
graph, not the number of voices repeating the claim.

Terms of this slice (what must hold between the parties for the counts to
have force): the parties agree on the list of actors, on who observed, and on
who heard from whom. `reach` walks `heard` with an explicit step budget
(`fuel`); each count below is stated for the budget it needs. That a budget
of `size` always suffices is owed (OWE-8035). Whether a hearing record is
accurate, whether two observers are one observer under two names, and
whether origins make signals independent are not settled here.

Core Lean only; no imports.
-/

namespace CognitiveWarfare.TestCiv.WitnessIndependence

structure Civ where
  size : Nat
  observes : Fin size → Bool
  heard : Fin size → List (Fin size)
  authority : Fin size → Bool

/-- `reach c f b r`: within `f` steps along `heard`, actor `b`'s belief goes
back to actor `r`, who observed directly. -/
def reach (c : Civ) : Nat → Fin c.size → Fin c.size → Bool
  | 0, _, _ => false
  | f + 1, b, r => (decide (b = r) && c.observes b) || (c.heard b).any (fun a => reach c f a r)

/-- `upto n = [n-1, ..., 1, 0]`. -/
def upto : Nat → List Nat
  | 0 => []
  | n + 1 => n :: upto n

/-- Every actor of a civ of size `n`, as `[n-1, ..., 0]`. -/
def allFin : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => ⟨n, Nat.lt_succ_self n⟩ :: (allFin n).map (fun i => ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

/-- The origins of actor `b`'s belief within budget `f`. -/
def origins (c : Civ) (f : Nat) (b : Fin c.size) : List (Fin c.size) :=
  (allFin c.size).filter (fun r => reach c f b r)

/-- The number of distinct declared observing actors behind `b`'s belief. -/
def witnessCount (c : Civ) (f : Nat) (b : Fin c.size) : Nat := (origins c f b).length

/-- Origins of the claim across the whole civ: every actor some voice goes back to. -/
def civOrigins (c : Civ) (f : Nat) : List (Fin c.size) :=
  (allFin c.size).filter (fun r => (allFin c.size).any (fun b => reach c f b r))

def civWitnessCount (c : Civ) (f : Nat) : Nat := (civOrigins c f).length

/-! ## List lemmas (own, core only) -/

theorem mem_upto : ∀ {n x : Nat}, x ∈ upto n → x < n
  | 0, _, h => nomatch h
  | n + 1, x, h => by
      cases h with
      | head => exact Nat.lt_succ_self n
      | tail _ h' => exact Nat.lt_succ_of_lt (mem_upto h')

theorem length_upto : ∀ n : Nat, (upto n).length = n
  | 0 => rfl
  | n + 1 => by simp only [upto, List.length_cons, length_upto n]

theorem any_congr_mem {α : Type} (p q : α → Bool) :
    ∀ (l : List α), (∀ x, x ∈ l → p x = q x) → l.any p = l.any q
  | [], _ => rfl
  | a :: l, h => by
      simp only [List.any]
      rw [h a (List.Mem.head l), any_congr_mem p q l (fun x hx => h x (List.Mem.tail a hx))]

theorem filter_congr_mem {α : Type} (p q : α → Bool) :
    ∀ (l : List α), (∀ x, x ∈ l → p x = q x) → l.filter p = l.filter q
  | [], _ => rfl
  | a :: l, h => by
      have ha := h a (List.Mem.head l)
      have hl := filter_congr_mem p q l (fun x hx => h x (List.Mem.tail a hx))
      simp only [List.filter, ha, hl]

theorem any_false {α : Type} : ∀ (l : List α), l.any (fun _ => false) = false
  | [] => rfl
  | _ :: l => by simp only [List.any, Bool.false_or, any_false l]

theorem filter_false {α : Type} : ∀ (l : List α), l.filter (fun _ => false) = []
  | [] => rfl
  | _ :: l => by simp only [List.filter, filter_false l]

/-- In `upto k`, some actor equals `r` exactly when `r < k`. -/
theorem any_upto_eq : ∀ (k r : Nat), (upto k).any (fun a => decide (a = r)) = decide (r < k)
  | 0, r => by simp only [upto, List.any, Nat.not_lt_zero, decide_false]
  | k + 1, r => by
      simp only [upto, List.any, any_upto_eq k r]
      by_cases h : k = r
      · subst h
        simp only [decide_true, Bool.true_or, Nat.lt_succ_self]
      · have e : (r < k + 1) = (r < k) :=
          propext ⟨fun hr => Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hr) (fun e => h e.symm),
                   Nat.lt_succ_of_lt⟩
        simp only [h, decide_false, Bool.false_or, e]

/-- Exactly one actor of `upto (n+1)` is actor 0. -/
theorem filter_upto_zero : ∀ n : Nat, (upto (n + 1)).filter (fun r => decide (r = 0)) = [0]
  | 0 => rfl
  | n + 1 => by
      have h : decide (n + 1 = 0) = false := decide_eq_false (Nat.succ_ne_zero n)
      simp only [upto] at *
      simp only [List.filter, h]
      exact filter_upto_zero n

theorem filter_upto_all : ∀ (m : Nat), (upto m).filter (fun r => decide (r < m)) = upto m
  | m => filter_congr_mem _ (fun _ => true) (upto m)
          (fun x hx => decide_eq_true (mem_upto hx)) |>.trans (filter_true (upto m))
where
  filter_true : ∀ (l : List Nat), l.filter (fun _ => true) = l
    | [] => rfl
    | a :: l => by simp only [List.filter, filter_true l]

/-- `k` of the actors `upto m` lie below `k`, when `k ≤ m`. -/
theorem length_filter_upto_lt : ∀ (m k : Nat), k ≤ m →
    ((upto m).filter (fun r => decide (r < k))).length = k
  | 0, k, h => by
      have : k = 0 := Nat.le_zero.mp h
      subst this; rfl
  | m + 1, k, h => by
      by_cases hk : k = m + 1
      · subst hk
        rw [filter_upto_all (m + 1), length_upto]
      · have hle : k ≤ m := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h hk)
        have hm : decide (m < k) = false := decide_eq_false (Nat.not_lt.mpr hle)
        simp only [upto, List.filter, hm]
        exact length_filter_upto_lt m k hle
/-! ## Fin lemmas (own, core only) -/

theorem map_map_own {α β γ : Type} (f : α → β) (g : β → γ) :
    ∀ (l : List α), (l.map f).map g = l.map (fun x => g (f x))
  | [] => rfl
  | a :: l => by simp only [List.map, map_map_own f g l]

theorem allFin_val : ∀ n : Nat, (allFin n).map Fin.val = upto n
  | 0 => rfl
  | n + 1 => by
      simp only [allFin, upto, List.map]
      rw [map_map_own]
      exact congrArg (List.cons n) (allFin_val n)

theorem any_map_own {α β : Type} (f : α → β) (p : β → Bool) :
    ∀ (l : List α), (l.map f).any p = l.any (fun x => p (f x))
  | [] => rfl
  | a :: l => by simp only [List.map, List.any, any_map_own f p l]

theorem length_filter_map_own {α β : Type} (f : α → β) (q : β → Bool) :
    ∀ (l : List α), (l.filter (fun x => q (f x))).length = ((l.map f).filter q).length
  | [] => rfl
  | a :: l => by
      have ih := length_filter_map_own f q l
      cases h : q (f a) <;> simp only [List.map, List.filter, h, List.length_cons, ih]

/-- Counting actors by a property of their number is counting numbers. -/
theorem count_allFin (n : Nat) (q : Nat → Bool) :
    ((allFin n).filter (fun r => q r.val)).length = ((upto n).filter q).length := by
  rw [length_filter_map_own Fin.val q (allFin n), allFin_val]

theorem decide_fin_eq {n : Nat} (a b : Fin n) : decide (a = b) = decide (a.val = b.val) := by
  by_cases h : a = b
  · subst h; rw [decide_eq_true rfl, decide_eq_true rfl]
  · have h' : a.val ≠ b.val := fun e => h (Fin.ext e)
    rw [decide_eq_false h, decide_eq_false h']

/-! ## Relays, silence and circular reporting -/

/-- A relay that did not observe and heard from one actor has exactly that
actor's origins, one step later. Repeating adds no origin. -/
theorem relay_inherits (c : Civ) (f : Nat) (b a r : Fin c.size)
    (hobs : c.observes b = false) (hheard : c.heard b = [a]) :
    reach c (f + 1) b r = reach c f a r := by
  simp only [reach, hobs, hheard, Bool.and_false, Bool.false_or, List.any, Bool.or_false]

/-- An actor that neither observed nor heard from anyone has no origins,
whatever uniform it wears. -/
theorem unsourced_has_no_origin (c : Civ) (f : Nat) (b r : Fin c.size)
    (hobs : c.observes b = false) (hheard : c.heard b = []) :
    reach c f b r = false := by
  cases f with
  | zero => rfl
  | succ f => simp only [reach, hobs, hheard, Bool.and_false, Bool.false_or, List.any]

/-- If nobody in the civ observed, no belief has an origin, however the
actors cite one another (circular reporting included). -/
theorem no_observer_no_origin (c : Civ) (h : ∀ a, c.observes a = false) :
    ∀ f b r, reach c f b r = false
  | 0, _, _ => rfl
  | f + 1, b, r => by
      simp only [reach, h b, Bool.and_false, Bool.false_or]
      rw [any_congr_mem _ (fun _ => false) (c.heard b)
            (fun a _ => no_observer_no_origin c h f a r)]
      exact any_false _

theorem no_observer_count_zero (c : Civ) (h : ∀ a, c.observes a = false) (f : Nat) :
    civWitnessCount c f = 0 := by
  unfold civWitnessCount civOrigins
  rw [filter_congr_mem _ (fun _ => false) (allFin c.size)
        (fun r _ => by
          rw [any_congr_mem _ (fun _ => false) (allFin c.size)
                (fun b _ => no_observer_no_origin c h f b r)]
          exact any_false _)]
  rw [filter_false]; rfl

/-- A ring of `n+1` actors, each citing the next, nobody observing. -/
def ring (n : Nat) : Civ where
  size := n + 1
  observes := fun _ => false
  heard := fun b => [⟨(b.val + 1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩]
  authority := fun _ => false

theorem ring_voices_without_witness (n f : Nat) :
    (ring n).size = n + 1 ∧ civWitnessCount (ring n) f = 0 :=
  ⟨rfl, no_observer_count_zero (ring n) (fun _ => rfl) f⟩

/-- The uniform is not read by `reach`: changing the authority marks of a civ
leaves every reach value unchanged. By construction; a term of the model. -/
theorem authority_not_counted (c : Civ) (a : Fin c.size → Bool) :
    ∀ f b r, reach { c with authority := a } f b r = reach c f b r
  | 0, _, _ => rfl
  | f + 1, b, r => by
      simp only [reach]
      rw [any_congr_mem _ (fun x => reach c f x r) (c.heard b)
            (fun x _ => authority_not_counted c a f x r)]

/-- Same carrier, same reach, so the same origins. -/
theorem authority_same_origins (c : Civ) (a : Fin c.size → Bool) (f : Nat) (b : Fin c.size) :
    origins { c with authority := a } f b = origins c f b := by
  unfold origins
  exact filter_congr_mem _ _ (allFin c.size) (fun r _ => authority_not_counted c a f b r)

/-! ## One observer, many repeaters -/

/-- Actor 0 observed; actors 1..n each repeat actor 0. -/
@[reducible] def star (n : Nat) : Civ where
  size := n + 1
  observes := fun b => decide (b.val = 0)
  heard := fun b => if b.val = 0 then [] else [⟨0, Nat.succ_pos n⟩]
  authority := fun _ => false

theorem star_source (n f : Nat) (r : Fin (n + 1)) :
    reach (star n) (f + 1) ⟨0, Nat.succ_pos n⟩ r = decide (r.val = 0) := by
  have hobs : (star n).observes ⟨0, Nat.succ_pos n⟩ = true := rfl
  have hheard : (star n).heard ⟨0, Nat.succ_pos n⟩ = [] := rfl
  show (decide (⟨0, Nat.succ_pos n⟩ = r) && (star n).observes ⟨0, Nat.succ_pos n⟩ ||
      ((star n).heard ⟨0, Nat.succ_pos n⟩).any (fun a => reach (star n) f a r)) = decide (r.val = 0)
  rw [hobs, hheard, Bool.and_true, List.any, Bool.or_false, decide_fin_eq]
  by_cases h : r.val = 0
  · rw [h]
  · rw [decide_eq_false (fun e => h e.symm), decide_eq_false h]

theorem star_repeater (n f : Nat) (b r : Fin (n + 1)) (hb : b.val ≠ 0) :
    reach (star n) (f + 2) b r = decide (r.val = 0) := by
  have hobs : (star n).observes b = false := decide_eq_false hb
  have hheard : (star n).heard b = [⟨0, Nat.succ_pos n⟩] := if_neg hb
  rw [relay_inherits _ _ _ _ _ hobs hheard]
  exact star_source n f r

/-- Every repeater in `star n` has exactly one origin, for every `n`: a
thousand repeaters of one report go back to one observer. -/
theorem star_one_witness (n f : Nat) (b : Fin (n + 1)) (hb : b.val ≠ 0) :
    witnessCount (star n) (f + 2) b = 1 := by
  unfold witnessCount origins
  rw [filter_congr_mem _ (fun r => decide (r.val = 0)) (allFin (star n).size)
        (fun r _ => star_repeater n f b r hb)]
  show ((allFin (n + 1)).filter (fun r => decide (r.val = 0))).length = 1
  rw [count_allFin (n + 1) (fun r => decide (r = 0)), filter_upto_zero]; rfl

/-! ## A few anonymous sources, one outlet, many repeaters -/

def embed (k n : Nat) (i : Fin k) : Fin (k + 1 + n) :=
  ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_trans (Nat.le_succ k) (Nat.le_add_right _ n))⟩

def outlet (k n : Nat) : Fin (k + 1 + n) :=
  ⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (Nat.le_add_right _ n)⟩

/-- Actors 0..k-1 observed (anonymous sources). Actor k (the outlet, in
uniform) observed nothing and heard from all of them. Actors k+1..k+n repeat
the outlet. -/
@[reducible] def fan (k n : Nat) : Civ where
  size := k + 1 + n
  observes := fun b => decide (b.val < k)
  heard := fun b => if b.val < k then [] else if b.val = k then (allFin k).map (embed k n) else [outlet k n]
  authority := fun b => decide (b.val = k)

theorem fan_source (k n f : Nat) (a r : Fin (k + 1 + n)) (ha : a.val < k) :
    reach (fan k n) (f + 1) a r = decide (a.val = r.val) := by
  have hobs : (fan k n).observes a = true := decide_eq_true ha
  have hheard : (fan k n).heard a = [] := if_pos ha
  show (decide (a = r) && (fan k n).observes a ||
      ((fan k n).heard a).any (fun x => reach (fan k n) f x r)) = decide (a.val = r.val)
  rw [hobs, hheard, Bool.and_true, List.any, Bool.or_false]
  exact decide_fin_eq a r

theorem fan_outlet (k n f : Nat) (r : Fin (k + 1 + n)) :
    reach (fan k n) (f + 2) (outlet k n) r = decide (r.val < k) := by
  have hobs : (fan k n).observes (outlet k n) = false := decide_eq_false (Nat.lt_irrefl k)
  have hheard : (fan k n).heard (outlet k n) = (allFin k).map (embed k n) := by
    show (if k < k then [] else if k = k then (allFin k).map (embed k n) else [outlet k n]) = _
    rw [if_neg (Nat.lt_irrefl k), if_pos rfl]
  show (decide (outlet k n = r) && (fan k n).observes (outlet k n) ||
      ((fan k n).heard (outlet k n)).any (fun a => reach (fan k n) (f + 1) a r)) = decide (r.val < k)
  rw [hobs, hheard, Bool.and_false, Bool.false_or, any_map_own]
  rw [any_congr_mem _ (fun i => decide (i.val = r.val)) (allFin k)
        (fun i _ => fan_source k n f (embed k n i) r i.isLt)]
  rw [← any_map_own Fin.val (fun x => decide (x = r.val)) (allFin k), allFin_val]
  exact any_upto_eq k r.val

theorem fan_repeater (k n f : Nat) (b r : Fin (k + 1 + n)) (hb : k < b.val) :
    reach (fan k n) (f + 3) b r = decide (r.val < k) := by
  have hlt : ¬ b.val < k := Nat.not_lt.mpr (Nat.le_of_lt hb)
  have hne : b.val ≠ k := fun e => Nat.lt_irrefl k (by rw [e] at hb; exact hb)
  have hobs : (fan k n).observes b = false := decide_eq_false hlt
  have hheard : (fan k n).heard b = [outlet k n] := by
    show (if b.val < k then [] else if b.val = k then (allFin k).map (embed k n) else [outlet k n]) = _
    rw [if_neg hlt, if_neg hne]
  rw [relay_inherits _ _ _ _ _ hobs hheard]
  exact fan_outlet k n f r

theorem fan_count (k n : Nat) :
    ((allFin (k + 1 + n)).filter (fun r => decide (r.val < k))).length = k := by
  rw [count_allFin (k + 1 + n) (fun r => decide (r < k))]
  exact length_filter_upto_lt (k + 1 + n) k (Nat.le_trans (Nat.le_succ k) (Nat.le_add_right _ n))

/-- Every repeater of the outlet has exactly `k` origins, the anonymous
sources, however many repeaters `n` there are. -/
theorem fan_k_witnesses (k n f : Nat) (b : Fin (k + 1 + n)) (hb : k < b.val) :
    witnessCount (fan k n) (f + 3) b = k := by
  unfold witnessCount origins
  rw [filter_congr_mem _ (fun r => decide (r.val < k)) (allFin (fan k n).size)
        (fun r _ => fan_repeater k n f b r hb)]
  exact fan_count k n

/-- The outlet, though it wears the uniform, adds no origin of its own. -/
theorem fan_outlet_k_witnesses (k n f : Nat) : witnessCount (fan k n) (f + 2) (outlet k n) = k := by
  unfold witnessCount origins
  rw [filter_congr_mem _ (fun r => decide (r.val < k)) (allFin (fan k n).size)
        (fun r _ => fan_outlet k n f r)]
  exact fan_count k n

/-- The shape of the motivating example: six anonymous sources, one outlet,
a thousand repeaters. Each repeater goes back to six observers, not 1007. -/
theorem six_sources_thousand_repeaters :
    (fan 6 1000).size = 1007 ∧
      ∀ b : Fin (6 + 1 + 1000), 6 < b.val → witnessCount (fan 6 1000) 3 b = 6 :=
  ⟨rfl, fun b hb => fan_k_witnesses 6 1000 0 b hb⟩

/-! ## The voice count does not decide the witness count -/

/-- Three actors, each observing for itself. -/
def threeObservers : Civ where
  size := 3
  observes := fun _ => true
  heard := fun _ => []
  authority := fun _ => false

theorem star2_count : civWitnessCount (star 2) 3 = 1 := by decide
theorem threeObservers_count : civWitnessCount threeObservers 3 = 3 := by decide

/-- No rule that reads only how many voices assert a claim returns how many
observers stand behind it: three voices can go back to one or to three. -/
theorem no_witness_count_from_voices :
    ¬ ∃ d : Nat → Nat, ∀ c : Civ, civWitnessCount c c.size = d c.size := by
  intro ⟨d, h⟩
  have h1 : civWitnessCount (star 2) 3 = d 3 := h (star 2)
  have h3 : civWitnessCount threeObservers 3 = d 3 := h threeObservers
  rw [star2_count] at h1
  rw [threeObservers_count] at h3
  exact absurd (h1.trans h3.symm) (by decide)

end CognitiveWarfare.TestCiv.WitnessIndependence
