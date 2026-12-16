import Probability.WalkHolonomy

/-!
# What holonomy does not force: closure under shared reports (Milestone 10.3)

Layer: a recorded negative with its finite theorems; no reading of experience.

The proposed inference was: a nonzero relative tally at a returning report means
the unmatched count lives on an inner side that no report can carry ("to know
it, be him"). It fails at the step from "this report omits a distinction" to
"every report must omit it". The theorems below are the exact replacements.

* `closure_iff`: a readout is recoverable from a finite family of jointly used
  reports exactly when no two records that every report identifies differ in
  the readout. Failure of closure is exactly such a pair (`residue_iff`): a
  residue relative to the declared family, not one that survives every
  enlargement of it.
* `indicator_sharp`: with indicator reports only, dropping any one leaves a
  residue. That all `n - 1` can be needed is the Rust check.
* `combined_reports`: two reports each insufficient, jointly sufficient.
* `copy_protocol`: at a reunion the arrangement returns, the relative count
  changes by 1 (tallies 2 and 1), and each self-tally is a function of itself.
* `faithful_report`: a readout always descends through a faithful copy of
  itself. Descent through the copy sent across is the Rust replay.
* `relative_offset`: tallies known only through differences along links are
  fixed up to one constant on everything a root reaches.
* `counter_lift`: if the full state carries its counter, every closed walk of
  the full state tallies zero; a returning coarse report is not a returning
  full state.
* `tagged_catalogue`: two tagged loops (1 and 2) at one report: the decoder
  indexed by participant succeeds, the decoder by report alone fails; the
  neutral catalogue is the sigma type of participant-tagged passages.
* `ambiguity_flag_descends`: the flag "this report is ambiguous for the
  readout" is itself a function of the report.
* `fresh_predicate_free`: terms that do not mention a fresh predicate are met by
  both its empty and its full expansion, so they settle nothing about it.

Terms used: `S0_lean_core_host`. Owed (OWE-11004): any phenomenal reading of a
tally or of a predicate. Not claimed: that experience is or is not a tally.
Source: an external write-up, "finite mind" (2026-11-18), verdict C; re-derived.
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace OmegaCodex.Reasoning.ReportClosure

variable {n f r : Nat}

/-- Records `x, y` are identified by every report in the family. -/
def Same (F : Fin f → Fin n → Fin r) (x y : Fin n) : Prop := ∀ j, F j x = F j y

/-- The readout is a function of the joint report. -/
def Recoverable (F : Fin f → Fin n → Fin r) (a : Fin n → Int) : Prop :=
  ∃ g : (Fin f → Fin r) → Int, ∀ x, a x = g (fun j => F j x)

/-- The readout of the first record below `k` whose joint report is `v`. -/
def findJoint (F : Fin f → Fin n → Fin r) (a : Fin n → Int) (v : Fin f → Fin r) :
    Nat → Int
  | 0 => 0
  | k + 1 =>
    if h : k < n then
      (if ∀ j, F j ⟨k, h⟩ = v j then a ⟨k, h⟩ else findJoint F a v k)
    else findJoint F a v k

theorem findJoint_spec (F : Fin f → Fin n → Fin r) (a : Fin n → Int)
    (hc : ∀ x y, Same F x y → a x = a y) (x : Fin n) :
    ∀ k, x.val < k → findJoint F a (fun j => F j x) k = a x := by
  intro k
  induction k with
  | zero => intro hx; omega
  | succ k ih =>
    intro hx
    unfold findJoint
    by_cases h : k < n
    · rw [dif_pos h]
      by_cases he : ∀ j, F j ⟨k, h⟩ = F j x
      · rw [if_pos he]; exact hc _ _ he
      · rw [if_neg he]
        apply ih
        by_cases hxk : x.val = k
        · exfalso; apply he; intro j
          exact congrArg (F j) (Fin.ext hxk.symm)
        · omega
    · rw [dif_neg h]
      apply ih
      have := x.isLt
      omega

/-- Closure: recoverable from the jointly used family exactly when no two
records identified by every report differ in the readout. -/
theorem closure_iff (F : Fin f → Fin n → Fin r) (a : Fin n → Int) :
    Recoverable F a ↔ ∀ x y, Same F x y → a x = a y := by
  constructor
  · intro ⟨g, hg⟩ x y hs
    rw [hg x, hg y]
    have : (fun j => F j x) = (fun j => F j y) := funext hs
    rw [this]
  · intro hc
    exact ⟨fun v => findJoint F a v n, fun x => (findJoint_spec F a hc x n x.isLt).symm⟩

/-- The last residue: failure of closure is exactly a pair identified by every
report with different readouts. -/
theorem residue_iff (F : Fin f → Fin n → Fin r) (a : Fin n → Int) :
    ¬ Recoverable F a ↔ ∃ x y, Same F x y ∧ a x ≠ a y := by
  rw [closure_iff]
  have : Decidable (∃ x y, Same F x y ∧ a x ≠ a y) := by unfold Same; exact inferInstance
  constructor
  · intro h
    apply Decidable.byContradiction
    intro hne
    apply h
    intro x y hs
    by_cases e : a x = a y
    · exact e
    · exact absurd ⟨x, y, hs, e⟩ hne
  · intro ⟨x, y, hs, e⟩ h
    exact e (h x y hs)

/-- Indicator reports `r_j x = [x = j]`, `1 ≤ j < n`, with readout `0` at
record `0` and `1` elsewhere. -/
def indicator (n : Nat) (j x : Fin n) : Fin 2 := if x = j then 1 else 0
def indicatorReadout (n : Nat) (x : Fin n) : Int := if x.val = 0 then 0 else 1

/-- Sharpness: every family of indicators that omits `r_j` (for some `j ≠ 0`)
identifies records `0` and `j`, which differ in the readout. -/
theorem indicator_sharp (n : Nat) (hn : 0 < n) (j : Fin n) (hj : j.val ≠ 0)
    (F : Fin f → Fin n → Fin 2)
    (hF : ∀ i, ∃ k : Fin n, k.val ≠ 0 ∧ k ≠ j ∧ F i = indicator n k) :
    ¬ Recoverable F (indicatorReadout n) := by
  intro hr
  have h := (closure_iff F _).mp hr ⟨0, hn⟩ j (by
    intro i
    obtain ⟨k, hk0, hk, hFk⟩ := hF i
    rw [hFk]
    unfold indicator
    have h0 : ¬ (⟨0, hn⟩ : Fin n) = k := fun e => hk0 (by rw [← e])
    have hjk : ¬ j = k := fun e => hk e.symm
    rw [if_neg h0, if_neg hjk])
  unfold indicatorReadout at h
  rw [if_pos rfl, if_neg hj] at h
  omega

/-- Combining reports: `r₁ = (0, 0, 1)`, `r₂ = (0, 1, 1)`, readout `(0, 1, 0)`. -/
def r12 : Fin 2 → Fin 3 → Fin 2 := fun i x =>
  if i.val = 0 then (if x.val = 2 then 1 else 0) else (if x.val = 0 then 0 else 1)
def a3 : Fin 3 → Int := fun x => if x.val = 1 then 1 else 0

theorem combined_reports :
    ¬ Recoverable (fun _ : Fin 1 => r12 0) a3 ∧
    ¬ Recoverable (fun _ : Fin 1 => r12 1) a3 ∧ Recoverable r12 a3 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [closure_iff] <;> unfold Same <;> decide

/-- A faithful report always carries its readout. -/
theorem faithful_report (a : Fin n → Int) : ∃ g : Int → Int, ∀ x, a x = g (a x) :=
  ⟨id, fun _ => rfl⟩

/-- The copy protocol at a reunion. Records: departure `0`, reunion `1`. The
arrangement is `0` at both; tallies `C_A = (0, 2)`, `C_B = (0, 1)`. The
theorem records the return, the relative change of 1, and that each tally
is a function of itself. -/
def arrangement : Fin 2 → Fin 1 := fun _ => 0
def tallyA : Fin 2 → Int := fun x => if x.val = 1 then 2 else 0
def tallyB : Fin 2 → Int := fun x => if x.val = 1 then 1 else 0

theorem copy_protocol :
    arrangement 0 = arrangement 1 ∧
    (tallyA 1 - tallyB 1) - (tallyA 0 - tallyB 0) = 1 ∧
    (∃ g : Int → Int, ∀ x, tallyA x = g (tallyA x)) ∧
    (∃ g : Int → Int, ∀ x, tallyB x = g (tallyB x)) :=
  ⟨rfl, by decide, faithful_report tallyA, faithful_report tallyB⟩

open WalkHolonomy WalkHolonomy.Walk

/-- Relative offset: two potentials whose differences agree on every link
differ by one constant on everything a root reaches. -/
theorem relative_offset {p m : Nat} (G : Graph p m) (φ ψ : Fin p → Int)
    (hφ : ∀ e, G.w e = φ (G.tgt e) - φ (G.src e))
    (hψ : ∀ e, G.w e = ψ (G.tgt e) - ψ (G.src e)) (u v : Fin p) (γ : Walk G u v) :
    φ v - ψ v = φ u - ψ u := by
  have h1 := exact_tally G φ hφ γ
  have h2 := exact_tally G ψ hψ γ
  omega

/-- Counter lift: a full state that carries its counter `c` has link tallies
`c t - c s`, so every closed walk of the full state tallies zero. -/
theorem counter_lift {p m : Nat} (G : Graph p m) (c : Fin p → Int)
    (hc : ∀ e, G.w e = c (G.tgt e) - c (G.src e)) : ClosedZero G :=
  exact_closed_zero G ⟨c, hc⟩

/-- Tagged catalogue: passages tagged by participant, `Σ i : Fin 2, Fin 1`
(each participant one loop at the one report vertex), tallies `1` and `2`. -/
def taggedTally : (Σ _ : Fin 2, Fin 1) → Int := fun s => if s.1.val = 0 then 1 else 2

theorem tagged_catalogue :
    (∃ g : Fin 2 → Int, ∀ s, taggedTally s = g s.1) ∧
    ¬ ∃ g : Unit → Int, ∀ s, taggedTally s = g () := by
  refine ⟨⟨fun i => if i.val = 0 then 1 else 2, fun _ => rfl⟩, ?_⟩
  intro ⟨g, hg⟩
  have h0 := hg ⟨0, 0⟩
  have h1 := hg ⟨1, 0⟩
  simp [taggedTally] at h0 h1
  omega

/-- The ambiguity flag of a report for a readout. -/
def ambiguous (q : Fin n → Fin r) (a : Fin n → Int) (x : Fin n) : Bool :=
  decide (∃ y, q y = q x ∧ a y ≠ a x)

theorem ambiguity_flag_descends (q : Fin n → Fin r) (a : Fin n → Int) (x y : Fin n)
    (hq : q x = q y) : ambiguous q a x = ambiguous q a y := by
  unfold ambiguous
  by_cases hx : ∃ z, q z = q x ∧ a z ≠ a x
  · obtain ⟨z, hz, hza⟩ := hx
    rw [decide_eq_true ⟨z, hz, hza⟩]
    by_cases e : a z = a y
    · refine (decide_eq_true ⟨x, hq, ?_⟩).symm
      intro e2; exact hza (e.trans e2.symm)
    · exact (decide_eq_true ⟨z, hz.trans hq, e⟩).symm
  · rw [decide_eq_false hx]
    by_cases hy : ∃ z, q z = q y ∧ a z ≠ a y
    · exfalso
      obtain ⟨z, hz, hza⟩ := hy
      apply hx
      by_cases e : a z = a x
      · exact ⟨y, hq.symm, fun e2 => hza (e.trans e2.symm)⟩
      · exact ⟨z, hz.trans hq.symm, e⟩
    · exact (decide_eq_false hy).symm

/-- A fresh predicate: terms `T` on the old structure `S` say nothing about a
predicate `P` they do not mention; both the empty and the full expansion meet
them, and the two differ at every record. -/
theorem fresh_predicate_free {S : Type} (T : S → Prop) (s : S) (hs : T s) (x : Fin n) :
    (fun (_ : S × (Fin n → Bool)) => T s) (s, fun _ => false) ∧
    (fun (_ : S × (Fin n → Bool)) => T s) (s, fun _ => true) ∧
    (fun _ : Fin n => false) x ≠ (fun _ : Fin n => true) x :=
  ⟨hs, hs, fun h => Bool.noConfusion h⟩

end OmegaCodex.Reasoning.ReportClosure
