/-
Test civilization, slice 1: independence of witnesses.

A civ has numbered actors. Each actor may have observed the claim directly
(`observes`), may have taken it from other actors (`heard`), and may wear an
institution's uniform (`authority`). The origins of an actor's belief are the
actors upstream of it, along `heard`, who observed directly. The number of
independent witnesses behind a belief is the number of its origins, not the
number of voices repeating it.

Terms of this slice (what must hold between the parties for the counts to
have force): the parties agree on the list of actors, on who observed, and on
who heard from whom. `reach` walks `heard` with an explicit step budget
(`fuel`); each count below is stated for the budget it needs. Whether a
record of who heard from whom is accurate is not settled here.

Core Lean only; no imports.
-/

namespace CognitiveWarfare.TestCiv.WitnessIndependence

structure Civ where
  size : Nat
  observes : Nat → Bool
  heard : Nat → List Nat
  authority : Nat → Bool

/-- `reach c f b r`: within `f` steps along `heard`, actor `b`'s belief goes
back to actor `r`, who observed directly. -/
def reach (c : Civ) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | f + 1, b, r => (decide (b = r) && c.observes b) || (c.heard b).any (fun a => reach c f a r)

/-- `upto n = [n-1, ..., 1, 0]`. -/
def upto : Nat → List Nat
  | 0 => []
  | n + 1 => n :: upto n

/-- The origins of actor `b`'s belief within budget `f`. -/
def origins (c : Civ) (f b : Nat) : List Nat :=
  (upto c.size).filter (fun r => reach c f b r)

/-- The number of independent witnesses behind actor `b`'s belief. -/
def witnessCount (c : Civ) (f b : Nat) : Nat := (origins c f b).length

/-- Origins of the claim across the whole civ: every actor some voice goes back to. -/
def civOrigins (c : Civ) (f : Nat) : List Nat :=
  (upto c.size).filter (fun r => (upto c.size).any (fun b => reach c f b r))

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

/-! ## Relays, silence and circular reporting -/

/-- A relay that did not observe and heard from one actor has exactly that
actor's origins, one step later. Repeating adds no witness. -/
theorem relay_inherits (c : Civ) (f b a r : Nat)
    (hobs : c.observes b = false) (hheard : c.heard b = [a]) :
    reach c (f + 1) b r = reach c f a r := by
  simp only [reach, hobs, hheard, Bool.and_false, Bool.false_or, List.any, Bool.or_false]

/-- An actor that neither observed nor heard from anyone has no origins,
whatever uniform it wears. -/
theorem unsourced_has_no_origin (c : Civ) (f b r : Nat)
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
  rw [filter_congr_mem _ (fun _ => false) (upto c.size)
        (fun r _ => by
          rw [any_congr_mem _ (fun _ => false) (upto c.size)
                (fun b _ => no_observer_no_origin c h f b r)]
          exact any_false _)]
  rw [filter_false]; rfl

/-- A ring of `n+1` actors, each citing the next, nobody observing. -/
def ring (n : Nat) : Civ where
  size := n + 1
  observes := fun _ => false
  heard := fun b => [(b + 1) % (n + 1)]
  authority := fun _ => false

theorem ring_voices_without_witness (n f : Nat) :
    (ring n).size = n + 1 ∧ civWitnessCount (ring n) f = 0 :=
  ⟨rfl, no_observer_count_zero (ring n) (fun _ => rfl) f⟩

/-- The uniform is not read by the count: two civs that agree on who observed
and who heard from whom have the same origins, whatever the authority marks.
This holds by construction of `reach`; it is a term of the model. -/
theorem authority_not_counted (c d : Civ)
    (ho : c.observes = d.observes) (hh : c.heard = d.heard) :
    ∀ f b r, reach c f b r = reach d f b r
  | 0, _, _ => rfl
  | f + 1, b, r => by
      simp only [reach, ho, hh]
      rw [any_congr_mem _ (fun a => reach d f a r) (d.heard b)
            (fun a _ => authority_not_counted c d ho hh f a r)]

/-! ## One observer, many repeaters -/

/-- Actor 0 observed; actors 1..n each repeat actor 0. -/
def star (n : Nat) : Civ where
  size := n + 1
  observes := fun b => decide (b = 0)
  heard := fun b => if b = 0 then [] else [0]
  authority := fun _ => false

theorem star_source (n f r : Nat) : reach (star n) (f + 1) 0 r = decide (0 = r) := by
  simp only [reach, star, decide_true, Bool.and_true, if_pos, List.any, Bool.or_false]

theorem star_repeater (n f b r : Nat) (hb : b ≠ 0) :
    reach (star n) (f + 2) b r = decide (r = 0) := by
  have hobs : (star n).observes b = false := decide_eq_false hb
  have hheard : (star n).heard b = [0] := if_neg hb
  rw [relay_inherits _ _ _ _ _ hobs hheard, star_source]
  by_cases h : r = 0
  · subst h; rfl
  · rw [decide_eq_false h, decide_eq_false (fun e => h e.symm)]

/-- Every repeater in `star n` has exactly one independent witness, for every
`n`: a thousand repeaters of one report are one witness. -/
theorem star_one_witness (n f b : Nat) (hb : b ≠ 0) : witnessCount (star n) (f + 2) b = 1 := by
  unfold witnessCount origins
  rw [filter_congr_mem _ (fun r => decide (r = 0)) (upto (star n).size)
        (fun r _ => star_repeater n f b r hb)]
  show ((upto (n + 1)).filter (fun r => decide (r = 0))).length = 1
  rw [filter_upto_zero]; rfl

/-! ## A few anonymous sources, one outlet, many repeaters -/

/-- Actors 0..k-1 observed (anonymous sources). Actor k (the outlet) observed
nothing and heard from all of them. Actors k+1..k+n repeat the outlet. -/
def fan (k n : Nat) : Civ where
  size := k + 1 + n
  observes := fun b => decide (b < k)
  heard := fun b => if b < k then [] else if b = k then upto k else [k]
  authority := fun b => decide (b = k)

theorem fan_source (k n f a r : Nat) (ha : a < k) :
    reach (fan k n) (f + 1) a r = decide (a = r) := by
  simp only [reach, fan, decide_eq_true ha, Bool.and_true, if_pos ha, List.any, Bool.or_false]

theorem fan_outlet (k n f r : Nat) : reach (fan k n) (f + 2) k r = decide (r < k) := by
  have hobs : (fan k n).observes k = false := decide_eq_false (Nat.lt_irrefl k)
  have hheard : (fan k n).heard k = upto k := by
    show (if k < k then [] else if k = k then upto k else [k]) = upto k
    rw [if_neg (Nat.lt_irrefl k), if_pos rfl]
  show (decide (k = r) && (fan k n).observes k || ((fan k n).heard k).any (fun a => reach (fan k n) (f + 1) a r)) = decide (r < k)
  rw [hobs, hheard, Bool.and_false, Bool.false_or]
  rw [any_congr_mem _ (fun a => decide (a = r)) (upto k)
        (fun a ha => fan_source k n f a r (mem_upto ha))]
  exact any_upto_eq k r

theorem fan_repeater (k n f b r : Nat) (hb : k < b) :
    reach (fan k n) (f + 3) b r = decide (r < k) := by
  have hlt : ¬ b < k := Nat.not_lt.mpr (Nat.le_of_lt hb)
  have hne : b ≠ k := fun e => Nat.lt_irrefl k (e ▸ hb)
  have hobs : (fan k n).observes b = false := decide_eq_false hlt
  have hheard : (fan k n).heard b = [k] := by simp only [fan, if_neg hlt, if_neg hne]
  rw [relay_inherits _ _ _ _ _ hobs hheard, fan_outlet]

/-- Every repeater of the outlet has exactly `k` independent witnesses, the
anonymous sources, however many repeaters `n` there are. -/
theorem fan_k_witnesses (k n f b : Nat) (hb : k < b) : witnessCount (fan k n) (f + 3) b = k := by
  unfold witnessCount origins
  rw [filter_congr_mem _ (fun r => decide (r < k)) (upto (fan k n).size)
        (fun r _ => fan_repeater k n f b r hb)]
  exact length_filter_upto_lt (k + 1 + n) k (Nat.le_trans (Nat.le_succ k) (Nat.le_add_right _ n))

/-- The outlet, though it wears the uniform, adds no witness of its own. -/
theorem fan_outlet_k_witnesses (k n f : Nat) : witnessCount (fan k n) (f + 2) k = k := by
  unfold witnessCount origins
  rw [filter_congr_mem _ (fun r => decide (r < k)) (upto (fan k n).size)
        (fun r _ => fan_outlet k n f r)]
  exact length_filter_upto_lt (k + 1 + n) k (Nat.le_trans (Nat.le_succ k) (Nat.le_add_right _ n))

/-- The shape of the motivating example: six anonymous sources, one outlet,
a thousand repeaters. Each repeater stands on six witnesses, not 1007. -/
theorem six_sources_thousand_repeaters (b : Nat) (hb : 6 < b) :
    (fan 6 1000).size = 1007 ∧ witnessCount (fan 6 1000) 3 b = 6 :=
  ⟨rfl, fan_k_witnesses 6 1000 0 b hb⟩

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
independent witnesses stand behind it: three voices can stand on one witness
or on three. -/
theorem no_witness_count_from_voices :
    ¬ ∃ d : Nat → Nat, ∀ c : Civ, civWitnessCount c c.size = d c.size := by
  intro ⟨d, h⟩
  have h1 : civWitnessCount (star 2) 3 = d 3 := h (star 2)
  have h3 : civWitnessCount threeObservers 3 = d 3 := h threeObservers
  rw [star2_count] at h1
  rw [threeObservers_count] at h3
  exact absurd (h1.trans h3.symm) (by decide)

end CognitiveWarfare.TestCiv.WitnessIndependence
