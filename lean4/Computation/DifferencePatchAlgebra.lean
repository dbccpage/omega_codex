import Computation.WitnessedDifferenceErasure

/-!
# Boundary-Relation Calculus & Expressive Completeness of Witnessed-Difference Patches

Slice 2 of the Witnessed-Difference Erasure campaign (`OWE-51`).
Classifies exactly which finite boundary relations `R : (Fin k → Bool) → Prop` can be forced
at the boundary ports `0..k-1` by a finite patch of pure monotone 3-occurrence difference reports
(`AllMixed`):

1. **Necessary condition (`boundaryRealized_poleFlip_invariant`):** Every boundary relation forced
   by a finite `AllMixed` patch is pole-flip invariant (`R (¬ ∘ b) ↔ R b`), and its counting
   multiplicity satisfies `W (¬ ∘ b) = W b`.
2. **Sufficient condition (`poleFlip_invariant_boundaryRealized`) & Exact Classification
   (`boundary_relation_classification`):** Every decidable pole-flip-invariant Boolean relation
   `R : (Fin k → Bool) → Bool` (for any `k : Nat`) is realized as the exact boundary projection
   of an explicit finite list of pure monotone 3-occurrence difference reports (using `splitNae`
   for antipodal-pair exclusion + Slice 1's punctured-Fano `signedToMonotone` negation gadget).
3. **Concrete small-patch multiplicity contrasts:**
   - 5-vertex, 6-triple non-linear `EQ_2` patch forces `a = b` with exact multiplicity `4`
     (even, contrasting with punctured-Fano's odd multiplicity `5`).
   - 2-edge hypertree `{a, b, x}, {c, d, x}` eliminates `x` to force the 4-ary hyper-resolution
     relation `¬(a = b ∧ c = d ∧ a ≠ c)` with exact multiplicity histogram `(0: 2, 1: 10, 2: 4)`,
     demonstrating arity growth (`3 -> 4`) under single-port elimination.

Core-only Lean 4.33.0, axioms within `[propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`.
-/

set_option autoImplicit false

namespace OmegaCodex.Computation.DifferencePatchAlgebra

open OmegaCodex.Computation
open OmegaCodex.Computation.WitnessedDifferenceErasure

/-! ## Part 1. Pole-flip symmetry (necessary condition for every difference patch) -/

def flipReadout {α : Type} (r : α → Bool) : α → Bool := fun x => !(r x)

theorem mixed_flip {α : Type} (r : α → Bool) (row : Report α) :
    Mixed (flipReadout r) row ↔ Mixed r row := by
  unfold Mixed flipReadout
  cases r row.anchor <;> cases r row.left <;> cases r row.right <;> decide

theorem allMixed_flip {α : Type} (r : α → Bool) (rs : List (Report α)) :
    AllMixed (flipReadout r) rs ↔ AllMixed r rs := by
  unfold AllMixed
  constructor
  · intro h row hrow
    exact (mixed_flip r row).mp (h row hrow)
  · intro h row hrow
    exact (mixed_flip r row).mpr (h row hrow)

/-- A relation `R` on `k` boundary ports is realized by a finite monotone difference patch if
    there exists a finite list of `Report Nat` whose satisfying readouts restrict on `0..k-1`
    to precisely the assignments satisfying `R`. -/
def BoundaryRealized {k : Nat} (R : (Fin k → Bool) → Prop) : Prop :=
  ∃ rs : List (Report Nat), ∀ b : Fin k → Bool,
    R b ↔ ∃ r : Nat → Bool, (∀ i : Fin k, r i.val = b i) ∧ AllMixed r rs

theorem boundaryRealized_poleFlip_invariant {k : Nat} {R : (Fin k → Bool) → Prop}
    (h : BoundaryRealized R) (b : Fin k → Bool) :
    R (fun i => !(b i)) ↔ R b := by
  obtain ⟨rs, hrs⟩ := h
  rw [hrs (fun i => !(b i)), hrs b]
  constructor
  · rintro ⟨r, hagree, hsat⟩
    refine ⟨flipReadout r, ?_, (allMixed_flip r rs).mpr hsat⟩
    intro i
    simp [flipReadout, hagree i]
  · rintro ⟨r, hagree, hsat⟩
    refine ⟨flipReadout r, ?_, (allMixed_flip r rs).mpr hsat⟩
    intro i
    simp [flipReadout, hagree i]

/-! ## Part 2. Splitting k-ary antipodal exclusion (`NAE_k`) into signed `NAE_3` triples -/

/-- A list of signed literals is mixed under `b` if some pair takes distinct Boolean values. -/
def LitMixed {α : Type} (b : α → Bool) (ls : List (SATGraphGadgets.Lit α)) : Prop :=
  ∃ l₁ ∈ ls, ∃ l₂ ∈ ls, SATGraphGadgets.val b l₁ ≠ SATGraphGadgets.val b l₂

def MaxVarLt (bound : Nat) (ls : List (SATGraphGadgets.Lit Nat)) : Prop :=
  ∀ l ∈ ls, l.1 < bound

/-- Recursive reduction of arbitrary-arity `NAE_k` to `NAE_3` triples using fresh auxiliary wires
    allocated sequentially starting at `fresh`. -/
def splitNae (fresh : Nat) (ls : List (SATGraphGadgets.Lit Nat)) :
    Nat × List (SATGraphGadgets.Triple Nat) :=
  match ls with
  | [] => (fresh + 1, [((fresh, true), (fresh, true), (fresh, true))])
  | [l] => (fresh, [(l, l, l)])
  | [l₁, l₂] => (fresh, [(l₁, l₁, l₂)])
  | [l₁, l₂, l₃] => (fresh, [(l₁, l₂, l₃)])
  | l₁ :: l₂ :: l₃ :: l₄ :: rest =>
    let res := splitNae (fresh + 1) ((fresh, false) :: l₃ :: l₄ :: rest)
    (res.1, (l₁, l₂, (fresh, true)) :: res.2)
termination_by ls.length

@[simp] theorem splitNae_nil (fresh : Nat) :
    splitNae fresh [] = (fresh + 1, [((fresh, true), (fresh, true), (fresh, true))]) := by
  rw [splitNae]

@[simp] theorem splitNae_one (fresh : Nat) (l : SATGraphGadgets.Lit Nat) :
    splitNae fresh [l] = (fresh, [(l, l, l)]) := by
  rw [splitNae]

@[simp] theorem splitNae_two (fresh : Nat) (l₁ l₂ : SATGraphGadgets.Lit Nat) :
    splitNae fresh [l₁, l₂] = (fresh, [(l₁, l₁, l₂)]) := by
  rw [splitNae]

@[simp] theorem splitNae_three (fresh : Nat) (l₁ l₂ l₃ : SATGraphGadgets.Lit Nat) :
    splitNae fresh [l₁, l₂, l₃] = (fresh, [(l₁, l₂, l₃)]) := by
  rw [splitNae]

@[simp] theorem splitNae_cons4 (fresh : Nat) (l₁ l₂ l₃ l₄ : SATGraphGadgets.Lit Nat)
    (rest : List (SATGraphGadgets.Lit Nat)) :
    splitNae fresh (l₁ :: l₂ :: l₃ :: l₄ :: rest) =
      let res := splitNae (fresh + 1) ((fresh, false) :: l₃ :: l₄ :: rest)
      (res.1, (l₁, l₂, (fresh, true)) :: res.2) := by
  rw [splitNae]

theorem splitNae_mono (fresh : Nat) (ls : List (SATGraphGadgets.Lit Nat)) :
    fresh ≤ (splitNae fresh ls).1 := by
  match ls with
  | [] => rw [splitNae_nil]; exact Nat.le_succ fresh
  | [_] => rw [splitNae_one]; exact Nat.le_refl fresh
  | [_, _] => rw [splitNae_two]; exact Nat.le_refl fresh
  | [_, _, _] => rw [splitNae_three]; exact Nat.le_refl fresh
  | _ :: _ :: l₃ :: l₄ :: rest =>
    rw [splitNae_cons4]
    have ih := splitNae_mono (fresh + 1) ((fresh, false) :: l₃ :: l₄ :: rest)
    exact Nat.le_trans (Nat.le_succ fresh) ih
termination_by ls.length

theorem splitNae_vars_lt (fresh : Nat) (ls : List (SATGraphGadgets.Lit Nat))
    (hb : MaxVarLt fresh ls) :
    ∀ t ∈ (splitNae fresh ls).2,
      t.1.1 < (splitNae fresh ls).1 ∧
      t.2.1.1 < (splitNae fresh ls).1 ∧
      t.2.2.1 < (splitNae fresh ls).1 := by
  match ls with
  | [] =>
    intro t ht
    rw [splitNae_nil] at ht ⊢
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    subst ht
    exact ⟨Nat.lt_succ_self _, Nat.lt_succ_self _, Nat.lt_succ_self _⟩
  | [l] =>
    intro t ht
    rw [splitNae_one] at ht ⊢
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    subst ht
    have h1 := hb l (List.mem_cons_self ..)
    exact ⟨h1, h1, h1⟩
  | [l₁, l₂] =>
    intro t ht
    rw [splitNae_two] at ht ⊢
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    subst ht
    have h1 := hb l₁ (List.mem_cons_self ..)
    have h2 := hb l₂ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    exact ⟨h1, h1, h2⟩
  | [l₁, l₂, l₃] =>
    intro t ht
    rw [splitNae_three] at ht ⊢
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    subst ht
    have h1 := hb l₁ (List.mem_cons_self ..)
    have h2 := hb l₂ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have h3 := hb l₃ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    exact ⟨h1, h2, h3⟩
  | l₁ :: l₂ :: l₃ :: l₄ :: rest =>
    have hb' : MaxVarLt (fresh + 1) ((fresh, false) :: l₃ :: l₄ :: rest) := by
      intro l hl
      rcases List.mem_cons.mp hl with rfl | hl'
      · exact Nat.lt_succ_self fresh
      · exact Nat.lt_succ_of_lt (hb l (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hl')))
    have ih := splitNae_vars_lt (fresh + 1) ((fresh, false) :: l₃ :: l₄ :: rest) hb'
    have hmono := splitNae_mono (fresh + 1) ((fresh, false) :: l₃ :: l₄ :: rest)
    intro t ht
    rw [splitNae_cons4] at ht ⊢
    simp only [List.mem_cons] at ht
    rcases ht with rfl | hrest
    · have h1 := hb l₁ (List.mem_cons_self ..)
      have h2 := hb l₂ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      exact ⟨Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt h1) hmono,
             Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt h2) hmono,
             Nat.lt_of_lt_of_le (Nat.lt_succ_self fresh) hmono⟩
    · exact ih t hrest
termination_by ls.length

private theorem val_congr_lt {b₁ b₂ : Nat → Bool} {bound : Nat}
    (h : ∀ i, i < bound → b₁ i = b₂ i) {l : SATGraphGadgets.Lit Nat} (hl : l.1 < bound) :
    SATGraphGadgets.val b₁ l = SATGraphGadgets.val b₂ l := by
  unfold SATGraphGadgets.val
  rw [h l.1 hl]

private theorem holds_nae_iff (a b c : Bool) :
    SATGraphGadgets.nae a b c = true ↔ (a ≠ b ∨ a ≠ c ∨ b ≠ c) := by
  cases a <;> cases b <;> cases c <;> decide

private theorem holds_nae_pair_iff (a b : Bool) :
    SATGraphGadgets.nae a a b = true ↔ a ≠ b := by
  cases a <;> cases b <;> decide

theorem splitNae_spec (fresh : Nat) (ls : List (SATGraphGadgets.Lit Nat))
    (hb : MaxVarLt fresh ls) (b : Nat → Bool) :
    LitMixed b ls ↔
      ∃ ext : Nat → Bool, (∀ i, i < fresh → ext i = b i) ∧
        ∀ t ∈ (splitNae fresh ls).2, SATGraphGadgets.holds ext t := by
  match ls with
  | [] =>
    rw [splitNae_nil]
    constructor
    · rintro ⟨_, h, _⟩; exact nomatch h
    · rintro ⟨ext, _, h⟩
      have h0 := h _ (List.mem_cons_self ..)
      unfold SATGraphGadgets.holds SATGraphGadgets.nae at h0
      cases SATGraphGadgets.val ext (fresh, true) <;> simp at h0
  | [l] =>
    rw [splitNae_one]
    constructor
    · rintro ⟨l₁, h1, l₂, h2, hne⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      subst h1; subst h2; exact absurd rfl hne
    · rintro ⟨ext, _, h⟩
      have h0 := h _ (List.mem_cons_self ..)
      unfold SATGraphGadgets.holds SATGraphGadgets.nae at h0
      cases SATGraphGadgets.val ext l <;> simp at h0
  | [l₁, l₂] =>
    rw [splitNae_two]
    have h1 := hb l₁ (List.mem_cons_self ..)
    have h2 := hb l₂ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    constructor
    · rintro ⟨x, hx, y, hy, hne⟩
      have h12 : SATGraphGadgets.val b l₁ ≠ SATGraphGadgets.val b l₂ := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact absurd rfl hne
        · exact hne
        · exact hne.symm
        · exact absurd rfl hne
      refine ⟨b, fun _ _ => rfl, ?_⟩
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      subst ht
      exact (holds_nae_pair_iff _ _).mpr h12
    · rintro ⟨ext, hag, h⟩
      have h0 := h _ (List.mem_cons_self ..)
      have hne := (holds_nae_pair_iff _ _).mp h0
      rw [val_congr_lt hag h1, val_congr_lt hag h2] at hne
      exact ⟨l₁, List.mem_cons_self .., l₂, List.mem_cons_of_mem _ (List.mem_cons_self ..), hne⟩
  | [l₁, l₂, l₃] =>
    rw [splitNae_three]
    have h1 := hb l₁ (List.mem_cons_self ..)
    have h2 := hb l₂ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have h3 := hb l₃ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    constructor
    · rintro ⟨x, hx, y, hy, hne⟩
      refine ⟨b, fun _ _ => rfl, ?_⟩
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      subst ht
      apply (holds_nae_iff _ _ _).mpr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hne
      · exact Or.inl hne
      · exact Or.inr (Or.inl hne)
      · exact Or.inl hne.symm
      · exact absurd rfl hne
      · exact Or.inr (Or.inr hne)
      · exact Or.inr (Or.inl hne.symm)
      · exact Or.inr (Or.inr hne.symm)
      · exact absurd rfl hne
    · rintro ⟨ext, hag, h⟩
      have h0 := h _ (List.mem_cons_self ..)
      have hdisj := (holds_nae_iff _ _ _).mp h0
      rw [val_congr_lt hag h1, val_congr_lt hag h2, val_congr_lt hag h3] at hdisj
      rcases hdisj with h12 | h13 | h23
      · exact ⟨l₁, by simp, l₂, by simp, h12⟩
      · exact ⟨l₁, by simp, l₃, by simp, h13⟩
      · exact ⟨l₂, by simp, l₃, by simp, h23⟩
  | l₁ :: l₂ :: l₃ :: l₄ :: rest =>
    rw [splitNae_cons4]
    have hb' : MaxVarLt (fresh + 1) ((fresh, false) :: l₃ :: l₄ :: rest) := by
      intro l hl
      rcases List.mem_cons.mp hl with rfl | hl'
      · exact Nat.lt_succ_self fresh
      · exact Nat.lt_succ_of_lt (hb l (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hl')))
    have h1 := hb l₁ (List.mem_cons_self ..)
    have h2 := hb l₂ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    constructor
    · intro hmix
      -- Choose fresh wire `w` so both `(l₁, l₂, (fresh, true))` and `(fresh, false) :: l₃ :: l₄ :: rest` are mixed.
      let wVal : Bool :=
        if SATGraphGadgets.val b l₁ == SATGraphGadgets.val b l₂
        then !(SATGraphGadgets.val b l₁)
        else SATGraphGadgets.val b l₃
      let b' : Nat → Bool := fun i => if i = fresh then wVal else b i
      have hb'_ag : ∀ i, i < fresh → b' i = b i := by
        intro i hi
        have hne : i ≠ fresh := Nat.ne_of_lt hi
        simp [b', hne]
      have hmix' : LitMixed b' ((fresh, false) :: l₃ :: l₄ :: rest) := by
        by_cases heq : SATGraphGadgets.val b l₁ = SATGraphGadgets.val b l₂
        · have hwVal : wVal = !(SATGraphGadgets.val b l₁) := by
            dsimp only [wVal]; rw [heq]; simp
          have hw : SATGraphGadgets.val b' (fresh, false) = SATGraphGadgets.val b l₁ := by
            simp only [SATGraphGadgets.val, Bool.false_eq_true, if_false, b', if_true, hwVal, Bool.not_not]
          obtain ⟨x, hx, y, hy, hne⟩ := hmix
          have hex : ∃ z ∈ l₃ :: l₄ :: rest, SATGraphGadgets.val b z ≠ SATGraphGadgets.val b l₁ := by
            rcases List.mem_cons.mp hx with rfl | hx'
            · rcases List.mem_cons.mp hy with rfl | hy'
              · exact absurd rfl hne
              · rcases List.mem_cons.mp hy' with rfl | hy''
                · exact absurd heq hne
                · exact ⟨y, hy'', hne.symm⟩
            · rcases List.mem_cons.mp hx' with rfl | hx''
              · rcases List.mem_cons.mp hy with rfl | hy'
                · exact absurd heq.symm hne
                · rcases List.mem_cons.mp hy' with rfl | hy''
                  · exact absurd rfl hne
                  · rw [← heq] at hne; exact ⟨y, hy'', hne.symm⟩
              · by_cases hxz : SATGraphGadgets.val b x = SATGraphGadgets.val b l₁
                · rcases List.mem_cons.mp hy with rfl | hy'
                  · exact absurd hxz hne
                  · rcases List.mem_cons.mp hy' with rfl | hy''
                    · rw [← heq] at hne; exact absurd hxz hne
                    · rw [hxz] at hne; exact ⟨y, hy'', hne.symm⟩
                · exact ⟨x, hx'', hxz⟩
          obtain ⟨z, hz, hzne⟩ := hex
          have hzlt : z.1 < fresh := hb z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))
          refine ⟨(fresh, false), List.mem_cons_self .., z, List.mem_cons_of_mem _ hz, ?_⟩
          rw [hw, val_congr_lt hb'_ag hzlt]
          exact hzne.symm
        · have hbeq : (SATGraphGadgets.val b l₁ == SATGraphGadgets.val b l₂) = false := by
            cases hA : SATGraphGadgets.val b l₁ <;> cases hB : SATGraphGadgets.val b l₂ <;> simp_all
          have hwVal : wVal = SATGraphGadgets.val b l₃ := by
            dsimp only [wVal]; rw [hbeq]; rfl
          have hw : SATGraphGadgets.val b' (fresh, false) = !(SATGraphGadgets.val b l₃) := by
            simp only [SATGraphGadgets.val, Bool.false_eq_true, if_false, b', if_true, hwVal]
          have h3lt : l₃.1 < fresh := hb l₃ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
          refine ⟨(fresh, false), List.mem_cons_self .., l₃, List.mem_cons_of_mem _ (List.mem_cons_self ..), ?_⟩
          rw [hw, val_congr_lt hb'_ag h3lt]
          cases SATGraphGadgets.val b l₃ <;> decide
      obtain ⟨ext, hext_ag, hext_sat⟩ :=
        (splitNae_spec (fresh + 1) ((fresh, false) :: l₃ :: l₄ :: rest) hb' b').mp hmix'
      refine ⟨ext, fun i hi => (hext_ag i (Nat.lt_succ_of_lt hi)).trans (hb'_ag i hi), ?_⟩
      intro t ht
      simp only [List.mem_cons] at ht
      rcases ht with rfl | hrest
      · unfold SATGraphGadgets.holds
        have he1 : SATGraphGadgets.val ext l₁ = SATGraphGadgets.val b l₁ :=
          val_congr_lt (fun i hi => (hext_ag i (Nat.lt_succ_of_lt hi)).trans (hb'_ag i hi)) h1
        have he2 : SATGraphGadgets.val ext l₂ = SATGraphGadgets.val b l₂ :=
          val_congr_lt (fun i hi => (hext_ag i (Nat.lt_succ_of_lt hi)).trans (hb'_ag i hi)) h2
        have hew : SATGraphGadgets.val ext (fresh, true) = wVal := by
          unfold SATGraphGadgets.val
          rw [hext_ag fresh (Nat.lt_succ_self fresh)]
          simp [b']
        rw [he1, he2, hew]
        cases hA : SATGraphGadgets.val b l₁ <;> cases hB : SATGraphGadgets.val b l₂ <;>
          cases hC : SATGraphGadgets.val b l₃ <;> simp [wVal, hA, hB, hC, SATGraphGadgets.nae]
      · exact hext_sat t hrest
    · rintro ⟨ext, hag, hsat⟩
      have hhead := hsat _ (List.mem_cons_self ..)
      have htail : ∀ t ∈ (splitNae (fresh + 1) ((fresh, false) :: l₃ :: l₄ :: rest)).2,
          SATGraphGadgets.holds ext t :=
        fun t ht => hsat t (List.mem_cons_of_mem _ ht)
      have hmix' : LitMixed ext ((fresh, false) :: l₃ :: l₄ :: rest) :=
        (splitNae_spec (fresh + 1) ((fresh, false) :: l₃ :: l₄ :: rest) hb' ext).mpr
          ⟨ext, fun _ _ => rfl, htail⟩
      have hdisj := (holds_nae_iff _ _ _).mp hhead
      by_cases h12 : SATGraphGadgets.val b l₁ = SATGraphGadgets.val b l₂
      · have h12e : SATGraphGadgets.val ext l₁ = SATGraphGadgets.val ext l₂ := by
          rw [val_congr_lt hag h1, val_congr_lt hag h2]; exact h12
        have hwne : SATGraphGadgets.val ext (fresh, true) ≠ SATGraphGadgets.val ext l₁ := by
          rcases hdisj with h | h | h
          · exact absurd h12e h
          · exact h.symm
          · rw [← h12e] at h; exact h.symm
        have hwf : SATGraphGadgets.val ext (fresh, false) = SATGraphGadgets.val b l₁ := by
          rw [val_congr_lt hag h1] at hwne
          unfold SATGraphGadgets.val at hwne ⊢
          cases he : ext fresh <;> cases hA : SATGraphGadgets.val b l₁ <;> simp_all
        obtain ⟨x, hx, y, hy, hxy⟩ := hmix'
        rcases List.mem_cons.mp hx with rfl | hx'
        · rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · have hylt : y.1 < fresh := hb y (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy'))
            rw [hwf, val_congr_lt hag hylt] at hxy
            exact ⟨l₁, List.mem_cons_self .., y, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy'), hxy⟩
        · rcases List.mem_cons.mp hy with rfl | hy'
          · have hxlt : x.1 < fresh := hb x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx'))
            rw [hwf, val_congr_lt hag hxlt] at hxy
            exact ⟨x, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx'), l₁, List.mem_cons_self .., hxy⟩
          · have hxlt : x.1 < fresh := hb x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx'))
            have hylt : y.1 < fresh := hb y (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy'))
            rw [val_congr_lt hag hxlt, val_congr_lt hag hylt] at hxy
            exact ⟨x, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx'),
                   y, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy'), hxy⟩
      · exact ⟨l₁, List.mem_cons_self .., l₂, List.mem_cons_of_mem _ (List.mem_cons_self ..), h12⟩
termination_by ls.length

/-! ## Part 3. Universal boundary-relation completeness for pole-flip-invariant Boolean relations -/

/-- Build signed literals that all evaluate to `false` on `v` and all evaluate to `true` on `¬v`. -/
def antipodalLits (v : List Bool) : List (SATGraphGadgets.Lit Nat) :=
  (List.range v.length).map fun i => (i, !(v.getD i false))

theorem antipodalLits_maxVarLt (v : List Bool) : MaxVarLt v.length (antipodalLits v) := by
  intro l hl
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
  exact List.mem_range.mp hi

private theorem litMixed_antipodalLits_iff (b : Nat → Bool) (v : List Bool) :
    LitMixed b (antipodalLits v) ↔
      ¬ ((∀ i, i < v.length → b i = v.getD i false) ∨
         (∀ i, i < v.length → b i = !(v.getD i false))) := by
  constructor
  · rintro ⟨l₁, h1, l₂, h2, hne⟩ hbad
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h1
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h2
    have hi' := List.mem_range.mp hi
    have hj' := List.mem_range.mp hj
    rcases hbad with hsame | hopp
    · have hbi := hsame i hi'
      have hbj := hsame j hj'
      unfold SATGraphGadgets.val at hne
      rw [hbi, hbj] at hne
      cases hvi : v.getD i false <;> cases hvj : v.getD j false <;> simp_all
    · have hbi := hopp i hi'
      have hbj := hopp j hj'
      unfold SATGraphGadgets.val at hne
      rw [hbi, hbj] at hne
      cases hvi : v.getD i false <;> cases hvj : v.getD j false <;> simp_all
  · intro hnot
    -- Either `v` is empty (vacuously all-equal, contradicting `hnot`) or some index disagrees with `b 0`.
    cases hv : v with
    | nil =>
      subst hv
      exfalso
      apply hnot
      exact Or.inl (fun i hi => absurd hi (Nat.not_lt_zero i))
    | cons v0 rest =>
      subst hv
      -- Compare every index `i` with the polarity agreement at index `0`.
      have hex : ∃ i, i < (v0 :: rest).length ∧
          (b i == (v0 :: rest).getD i false) ≠ (b 0 == v0) := by
        -- Decide by finite search over `List.range (v0 :: rest).length`.
        let pred : Nat → Bool := fun i => (b i == (v0 :: rest).getD i false) != (b 0 == v0)
        cases hany : (List.range (v0 :: rest).length).any pred with
        | true =>
          obtain ⟨i, hi, hp⟩ := List.any_eq_true.mp hany
          exact ⟨i, List.mem_range.mp hi, by simp [pred] at hp; exact hp⟩
        | false =>
          exfalso
          apply hnot
          have hall : ∀ i, i < (v0 :: rest).length →
              (b i == (v0 :: rest).getD i false) = (b 0 == v0) := by
            intro i hi
            have hf : pred i = false := by
              have := List.any_eq_false.mp hany i (List.mem_range.mpr hi)
              exact Bool.eq_false_iff.mpr this
            simpa [pred] using hf
          cases h0 : (b 0 == v0)
          · right
            intro i hi
            have hi0 := hall i hi
            rw [h0] at hi0
            cases hbi : b i <;> cases hvi : (v0 :: rest).getD i false <;> simp_all
          · left
            intro i hi
            have hi0 := hall i hi
            rw [h0] at hi0
            cases hbi : b i <;> cases hvi : (v0 :: rest).getD i false <;> simp_all
      obtain ⟨i, hi, hdiff⟩ := hex
      refine ⟨(0, !v0), List.mem_map.mpr ⟨0, List.mem_range.mpr (Nat.zero_lt_succ _), rfl⟩,
              (i, !((v0 :: rest).getD i false)),
              List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, ?_⟩
      unfold SATGraphGadgets.val
      cases hb0 : b 0 <;> cases hv0 : v0 <;> cases hbi : b i <;>
        cases hvi : (v0 :: rest).getD i false <;> simp_all

/-- Chain multiple `splitNae` blocks using disjoint fresh wire intervals so every block's auxiliary
    wires are completely independent. -/
def chainSplits (fresh : Nat) :
    List (List (SATGraphGadgets.Lit Nat)) → Nat × List (SATGraphGadgets.Triple Nat)
  | [] => (fresh, [])
  | ls :: rest =>
    let r1 := splitNae fresh ls
    let r2 := chainSplits r1.1 rest
    (r2.1, r1.2 ++ r2.2)

theorem chainSplits_spec (fresh : Nat) (lss : List (List (SATGraphGadgets.Lit Nat)))
    (hb : ∀ ls ∈ lss, MaxVarLt fresh ls) (b : Nat → Bool) :
    (∀ ls ∈ lss, LitMixed b ls) ↔
      ∃ ext : Nat → Bool, (∀ i, i < fresh → ext i = b i) ∧
        ∀ t ∈ (chainSplits fresh lss).2, SATGraphGadgets.holds ext t := by
  induction lss generalizing fresh b with
  | nil =>
    exact ⟨fun _ => ⟨b, fun _ _ => rfl, fun _ h => nomatch h⟩, fun _ _ h => nomatch h⟩
  | cons ls rest ih =>
    have hls : MaxVarLt fresh ls := hb ls (List.mem_cons_self ..)
    have hmono : fresh ≤ (splitNae fresh ls).1 := splitNae_mono fresh ls
    have hrest : ∀ l ∈ rest, MaxVarLt (splitNae fresh ls).1 l := by
      intro l hl x hx
      exact Nat.lt_of_lt_of_le (hb l (List.mem_cons_of_mem _ hl) x hx) hmono
    constructor
    · intro hall
      have h1 : LitMixed b ls := hall ls (List.mem_cons_self ..)
      obtain ⟨ext₁, hag₁, hsat₁⟩ := (splitNae_spec fresh ls hls b).mp h1
      have hrest_mix : ∀ l ∈ rest, LitMixed ext₁ l := by
        intro l hl
        obtain ⟨x, hx, y, hy, hne⟩ := hall l (List.mem_cons_of_mem _ hl)
        have hxl := hb l (List.mem_cons_of_mem _ hl) x hx
        have hyl := hb l (List.mem_cons_of_mem _ hl) y hy
        refine ⟨x, hx, y, hy, ?_⟩
        rw [val_congr_lt hag₁ hxl, val_congr_lt hag₁ hyl]
        exact hne
      obtain ⟨ext₂, hag₂, hsat₂⟩ := (ih (splitNae fresh ls).1 hrest ext₁).mp hrest_mix
      refine ⟨ext₂, fun i hi => (hag₂ i (Nat.lt_of_lt_of_le hi hmono)).trans (hag₁ i hi), ?_⟩
      intro t ht
      simp only [chainSplits, List.mem_append] at ht
      rcases ht with ht₁ | ht₂
      · have hvars := splitNae_vars_lt fresh ls hls t ht₁
        have ht₁' := hsat₁ t ht₁
        unfold SATGraphGadgets.holds at ht₁' ⊢
        rw [val_congr_lt hag₂ hvars.1, val_congr_lt hag₂ hvars.2.1, val_congr_lt hag₂ hvars.2.2]
        exact ht₁'
      · exact hsat₂ t ht₂
    · rintro ⟨ext, hag, hsat⟩ l hl
      rcases List.mem_cons.mp hl with rfl | hl'
      · exact (splitNae_spec fresh l hls b).mpr
          ⟨ext, hag, fun t ht => hsat t (List.mem_append_left _ ht)⟩
      · have hmix_ext : LitMixed ext l :=
          (ih (splitNae fresh ls).1 hrest ext).mpr
            ⟨ext, fun _ _ => rfl, fun t ht => hsat t (List.mem_append_right _ ht)⟩ l hl'
        obtain ⟨x, hx, y, hy, hne⟩ := hmix_ext
        have hxl := hb l (List.mem_cons_of_mem _ hl') x hx
        have hyl := hb l (List.mem_cons_of_mem _ hl') y hy
        rw [val_congr_lt hag hxl, val_congr_lt hag hyl] at hne
        exact ⟨x, hx, y, hy, hne⟩

/-- Injective encoding of `MonoPort Nat` into `Nat` that preserves positive literals `< k`
    verbatim at indices `0..k-1` so boundary ports keep their exact `Fin k` indices. -/
def encodeMonoPort (k : Nat) : MonoPort Nat → Nat
  | .lit (x, true) => if x < k then x else k + 8 * x
  | .lit (x, false) => k + 8 * x + 1
  | .dup x ⟨0, _⟩ => k + 8 * x + 2
  | .dup x ⟨1, _⟩ => k + 8 * x + 3
  | .fano x ⟨0, _⟩ => k + 8 * x + 4
  | .fano x ⟨1, _⟩ => k + 8 * x + 5
  | .fano x ⟨2, _⟩ => k + 8 * x + 6
  | .fano x ⟨3, _⟩ => k + 8 * x + 7

def decodeMonoPort (k n : Nat) : Option (MonoPort Nat) :=
  if n < k then some (.lit (n, true))
  else
    let m := n - k
    let x := m / 8
    match m % 8 with
    | 0 => if x < k then none else some (.lit (x, true))
    | 1 => some (.lit (x, false))
    | 2 => some (.dup x ⟨0, by decide⟩)
    | 3 => some (.dup x ⟨1, by decide⟩)
    | 4 => some (.fano x ⟨0, by decide⟩)
    | 5 => some (.fano x ⟨1, by decide⟩)
    | 6 => some (.fano x ⟨2, by decide⟩)
    | _ => some (.fano x ⟨3, by decide⟩)

theorem decode_encodeMonoPort (k : Nat) (p : MonoPort Nat) :
    decodeMonoPort k (encodeMonoPort k p) = some p := by
  rcases p with ⟨x, pol⟩ | ⟨x, ⟨i, hi⟩⟩ | ⟨x, ⟨j, hj⟩⟩
  · cases pol
    · unfold encodeMonoPort decodeMonoPort
      have hge : ¬ (k + 8 * x + 1 < k) := by omega
      have hsub : k + 8 * x + 1 - k = 8 * x + 1 := by omega
      have hdiv : (8 * x + 1) / 8 = x := by omega
      have hmod : (8 * x + 1) % 8 = 1 := by omega
      simp [hge, hsub, hdiv, hmod]
    · unfold encodeMonoPort decodeMonoPort
      by_cases hxk : x < k
      · simp [hxk]
      · have hge : ¬ (k + 8 * x < k) := by omega
        have hsub : k + 8 * x - k = 8 * x := by omega
        have hdiv : (8 * x) / 8 = x := by omega
        have hmod : (8 * x) % 8 = 0 := by omega
        simp [hxk, hge, hsub, hdiv, hmod]
  · match i, hi with
    | 0, _ =>
      unfold encodeMonoPort decodeMonoPort
      have hge : ¬ (k + 8 * x + 2 < k) := by omega
      have hsub : k + 8 * x + 2 - k = 8 * x + 2 := by omega
      have hdiv : (8 * x + 2) / 8 = x := by omega
      have hmod : (8 * x + 2) % 8 = 2 := by omega
      simp [hge, hsub, hdiv, hmod]
    | 1, _ =>
      unfold encodeMonoPort decodeMonoPort
      have hge : ¬ (k + 8 * x + 3 < k) := by omega
      have hsub : k + 8 * x + 3 - k = 8 * x + 3 := by omega
      have hdiv : (8 * x + 3) / 8 = x := by omega
      have hmod : (8 * x + 3) % 8 = 3 := by omega
      simp [hge, hsub, hdiv, hmod]
  · match j, hj with
    | 0, _ =>
      unfold encodeMonoPort decodeMonoPort
      have hge : ¬ (k + 8 * x + 4 < k) := by omega
      have hsub : k + 8 * x + 4 - k = 8 * x + 4 := by omega
      have hdiv : (8 * x + 4) / 8 = x := by omega
      have hmod : (8 * x + 4) % 8 = 4 := by omega
      simp [hge, hsub, hdiv, hmod]
    | 1, _ =>
      unfold encodeMonoPort decodeMonoPort
      have hge : ¬ (k + 8 * x + 5 < k) := by omega
      have hsub : k + 8 * x + 5 - k = 8 * x + 5 := by omega
      have hdiv : (8 * x + 5) / 8 = x := by omega
      have hmod : (8 * x + 5) % 8 = 5 := by omega
      simp [hge, hsub, hdiv, hmod]
    | 2, _ =>
      unfold encodeMonoPort decodeMonoPort
      have hge : ¬ (k + 8 * x + 6 < k) := by omega
      have hsub : k + 8 * x + 6 - k = 8 * x + 6 := by omega
      have hdiv : (8 * x + 6) / 8 = x := by omega
      have hmod : (8 * x + 6) % 8 = 6 := by omega
      simp [hge, hsub, hdiv, hmod]
    | 3, _ =>
      unfold encodeMonoPort decodeMonoPort
      have hge : ¬ (k + 8 * x + 7 < k) := by omega
      have hsub : k + 8 * x + 7 - k = 8 * x + 7 := by omega
      have hdiv : (8 * x + 7) / 8 = x := by omega
      have hmod : (8 * x + 7) % 8 = 7 := by omega
      simp [hge, hsub, hdiv, hmod]

def mapReport {α β : Type} (f : α → β) (r : Report α) : Report β :=
  ⟨f r.anchor, f r.left, f r.right⟩

private theorem vec_mem_allBits (k : Nat) (v : List Bool) (hv : v.length = k) :
    v ∈ allBits k := by
  induction k generalizing v with
  | zero =>
    cases v with
    | nil => exact List.mem_cons_self ..
    | cons _ _ => exact Nat.noConfusion hv
  | succ k ih =>
    cases hrev : v.reverse with
    | nil =>
      have hnil : v = [] := List.reverse_eq_nil_iff.mp hrev
      subst hnil
      exact Nat.noConfusion hv
    | cons last prefRev =>
      have hv_eq : v = prefRev.reverse ++ [last] := by
        have := congrArg List.reverse hrev
        simpa only [List.reverse_reverse, List.reverse_cons] using this
      have hplen : prefRev.reverse.length = k := by
        rw [hv_eq, List.length_append] at hv
        exact Nat.succ.inj hv
      have hpmem : prefRev.reverse ∈ allBits k := ih prefRev.reverse hplen
      rw [hv_eq]
      apply List.mem_flatMap.mpr
      refine ⟨prefRev.reverse, hpmem, ?_⟩
      cases last
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)

private theorem evalFin_list (k : Nat) (b : Fin k → Bool) :
    ∃ v ∈ allBits k, v.length = k ∧ ∀ i : Fin k, v.getD i.val false = b i := by
  let v : List Bool := List.ofFn b
  have hlen : v.length = k := List.length_ofFn
  refine ⟨v, vec_mem_allBits k v hlen, hlen, ?_⟩
  intro i
  simp [v, List.getD_eq_getElem?_getD, i.isLt]

private theorem allBits_len_eq (k : Nat) : ∀ v ∈ allBits k, v.length = k := by
  induction k with
  | zero =>
    intro v hv
    simp only [allBits, List.mem_cons, List.not_mem_nil, or_false] at hv
    subst hv; rfl
  | succ k ih =>
    intro v hv
    obtain ⟨p, hp, hmp⟩ := List.mem_flatMap.mp hv
    have hl := ih p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmp
    rcases hmp with rfl | rfl <;> simp [hl]

/-- Explicit monotone 3-occurrence difference patch realizing any decidable pole-flip-invariant
    Boolean relation `R` on `k` boundary ports `0..k-1`. -/
def relationPatch {k : Nat} (R : (Fin k → Bool) → Bool) : List (Report Nat) :=
  let forbidden := (allBits k).filter fun v => !(R (fun i => v.getD i.val false))
  let signed := (chainSplits k (forbidden.map antipodalLits)).2
  (signedToMonotone signed).map (mapReport (encodeMonoPort k))

/-- Converse (Sufficiency): every decidable pole-flip-invariant Boolean relation on `Fin k` is
    realized by `relationPatch R`. -/
theorem poleFlip_invariant_boundaryRealized {k : Nat} (R : (Fin k → Bool) → Bool)
    (hflip : ∀ b : Fin k → Bool, R (fun i => !(b i)) = R b) :
    BoundaryRealized (fun b => R b = true) := by
  let forbidden := (allBits k).filter fun v => !(R (fun i => v.getD i.val false))
  let lss := forbidden.map antipodalLits
  let signed := (chainSplits k lss).2
  have hb_lss : ∀ ls ∈ lss, MaxVarLt k ls := by
    intro ls hls
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hls
    have hvl : v.length = k := allBits_len_eq k v (List.mem_filter.mp hv).1
    simpa [hvl] using antipodalLits_maxVarLt v
  refine ⟨relationPatch R, ?_⟩
  intro b
  let bNat : Nat → Bool := fun i => if h : i < k then b ⟨i, h⟩ else false
  have hrb_iff : R b = true ↔ ∀ ls ∈ lss, LitMixed bNat ls := by
    constructor
    · intro hRb ls hls
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hls
      have hvf := List.mem_filter.mp hv
      have hlen : v.length = k := allBits_len_eq k v hvf.1
      have hRv : R (fun i => v.getD i.val false) = false := by
        simpa using hvf.2
      rw [litMixed_antipodalLits_iff]
      rintro (hsame | hopp)
      · have hfun : b = (fun i : Fin k => v.getD i.val false) := by
          funext i
          have := hsame i.val (hlen.symm ▸ i.isLt)
          simpa [bNat, i.isLt] using this
        rw [hfun, hRv] at hRb
        exact Bool.noConfusion hRb
      · have hfun : (fun i : Fin k => !(b i)) = (fun i : Fin k => v.getD i.val false) := by
          funext i
          have := hopp i.val (hlen.symm ▸ i.isLt)
          have hb_eq : b i = !(v.getD i.val false) := by simpa [bNat, i.isLt] using this
          simp [hb_eq]
        have := hflip b
        rw [hfun, hRv] at this
        rw [hRb] at this
        exact Bool.noConfusion this
    · intro hall
      cases hRb : R b with
      | true => rfl
      | false =>
        exfalso
        obtain ⟨v, hv_mem, hv_len, hv_eq⟩ := evalFin_list k b
        have hv_forb : v ∈ forbidden := by
          apply List.mem_filter.mpr
          refine ⟨hv_mem, ?_⟩
          have hfun : (fun i : Fin k => v.getD i.val false) = b := funext hv_eq
          change (!(R (fun i : Fin k => v.getD i.val false))) = true
          rw [hfun, hRb]
          rfl
        have hmix := hall (antipodalLits v) (List.mem_map.mpr ⟨v, hv_forb, rfl⟩)
        apply (litMixed_antipodalLits_iff bNat v).mp hmix
        left
        intro i hi
        have hik : i < k := hv_len ▸ hi
        simpa [bNat, hik] using (hv_eq ⟨i, hik⟩).symm
  dsimp only
  rw [hrb_iff, chainSplits_spec k lss hb_lss bNat]
  constructor
  · rintro ⟨ext, hag, hsat⟩
    -- Lift `ext` through `signedToMonotone` via `liftAssignment`, then push forward by `decodeMonoPort`.
    let rNat : Nat → Bool := fun n =>
      match decodeMonoPort k n with
      | some p => liftAssignment ext p
      | none => false
    refine ⟨rNat, ?_, ?_⟩
    · intro i
      have henc : encodeMonoPort k (.lit (i.val, true)) = i.val := by
        simp [encodeMonoPort, i.isLt]
      have hdec : decodeMonoPort k i.val = some (.lit (i.val, true)) := by
        simpa [henc] using decode_encodeMonoPort k (.lit (i.val, true))
      simp only [rNat, hdec, liftAssignment]
      have := hag i.val i.isLt
      simpa [bNat, i.isLt] using this
    · intro row hrow
      obtain ⟨row₀, hrow₀, rfl⟩ := List.mem_map.mp hrow
      have hmono_sat : AllMixed (liftAssignment ext) (signedToMonotone signed) := by
        -- Reuse forward direction of `signed_nae_iff_monotone_mixed` directly on `liftAssignment ext`.
        intro r₀ hr₀
        obtain ⟨t, ht, hmt⟩ := List.mem_flatMap.mp hr₀
        rcases List.mem_cons.mp hmt with rfl | hrest
        · have hholds := hsat t ht
          unfold SATGraphGadgets.holds at hholds
          rw [← mixedBit_iff, mixedBit_eq_nae]
          have hlit (l : SATGraphGadgets.Lit Nat) :
              liftAssignment ext (.lit l) = SATGraphGadgets.val ext l := by
            rcases l with ⟨x, pol⟩; cases pol <;> rfl
          rw [hlit, hlit, hlit]
          exact hholds
        · simp only [List.mem_append] at hrest
          rcases hrest with (h1 | h2) | h3
          · exact negGadget_satisfied_by_lift ext t.1.1 r₀ h1
          · exact negGadget_satisfied_by_lift ext t.2.1.1 r₀ h2
          · exact negGadget_satisfied_by_lift ext t.2.2.1 r₀ h3
      have hm0 := hmono_sat row₀ hrow₀
      unfold Mixed mapReport
      simp only [rNat, decode_encodeMonoPort]
      exact hm0
  · rintro ⟨rNat, hag, hsat⟩
    let rMono : MonoPort Nat → Bool := fun p => rNat (encodeMonoPort k p)
    have hmono_sat : AllMixed rMono (signedToMonotone signed) := by
      intro row₀ hrow₀
      have hm := hsat (mapReport (encodeMonoPort k) row₀) (List.mem_map.mpr ⟨row₀, hrow₀, rfl⟩)
      exact hm
    -- Extract the underlying signed assignment `ext x := rMono (.lit (x, true))`.
    let ext : Nat → Bool := fun x => rMono (.lit (x, true))
    refine ⟨ext, ?_, ?_⟩
    · intro i hi
      have henc : encodeMonoPort k (.lit (i, true)) = i := by simp [encodeMonoPort, hi]
      have h1 : ext i = rNat i := by simp [ext, rMono, henc]
      rw [h1, hag ⟨i, hi⟩]
      simp [bNat, hi]
    · intro t ht
      have hall : AllMixed rMono (tripleToMonotone t) :=
        fun row₀ hrow₀ => hmono_sat row₀ (List.mem_flatMap.mpr ⟨t, ht, hrow₀⟩)
      have hmain : Mixed rMono ⟨.lit t.1, .lit t.2.1, .lit t.2.2⟩ :=
        hall _ (List.mem_cons_self ..)
      have hrest : AllMixed rMono (negGadget t.1.1 ++ negGadget t.2.1.1 ++ negGadget t.2.2.1) :=
        fun row₀ hrow₀ => hall row₀ (List.mem_cons_of_mem _ hrow₀)
      obtain ⟨h12, h3⟩ := (allMixed_append rMono _ _).mp hrest
      obtain ⟨h1, h2⟩ := (allMixed_append rMono _ _).mp h12
      have opp1 := negGadget_forces_opposite rMono t.1.1 h1
      have opp2 := negGadget_forces_opposite rMono t.2.1.1 h2
      have opp3 := negGadget_forces_opposite rMono t.2.2.1 h3
      have vEq (l : SATGraphGadgets.Lit Nat)
          (hopp : rMono (.lit (l.1, false)) = !(rMono (.lit (l.1, true)))) :
          SATGraphGadgets.val ext l = rMono (.lit l) := by
        rcases l with ⟨x, pol⟩
        cases pol
        · exact hopp.symm
        · rfl
      unfold SATGraphGadgets.holds
      rw [vEq t.1 opp1, vEq t.2.1 opp2, vEq t.2.2 opp3, ← mixedBit_eq_nae]
      exact (mixedBit_iff rMono _).mpr hmain

/-- Exact classification of boundary relations forced by finite witnessed-difference patches:
    a decidable `k`-ary Boolean relation is boundary-realizable iff it is pole-flip invariant. -/
theorem boundary_relation_classification {k : Nat} (R : (Fin k → Bool) → Bool) :
    BoundaryRealized (fun b => R b = true) ↔
      (∀ b : Fin k → Bool, R (fun i => !(b i)) = R b) := by
  constructor
  · intro h b
    have hiff := boundaryRealized_poleFlip_invariant h b
    cases h1 : R (fun i => !(b i)) <;> cases h2 : R b <;> simp_all
  · exact poleFlip_invariant_boundaryRealized R

/-! ## Part 4. Concrete small-patch multiplicity contrasts (5-vertex EQ_2 x4 & 2-edge tree 3 -> 4) -/

/-- Non-linear 5-vertex, 6-triple patch on boundary `(a, b)` with interior `(x, y, z)`. -/
def eq2NonLinear (a b x y z : Bool) : Bool :=
  mixedBit a x y && mixedBit a x z && mixedBit a y z &&
  mixedBit b x y && mixedBit b x z && mixedBit b y z

def eq2NonLinearCount (a b : Bool) : Nat :=
  let bits := [false, true]
  let vals := bits.flatMap fun x => bits.flatMap fun y => bits.map fun z => eq2NonLinear a b x y z
  (vals.filter id).length

/-- The 5-vertex non-linear patch forces `a = b` with exact even multiplicity `4`
    (contrasting with punctured-Fano's linear odd multiplicity `5`). -/
theorem eq2NonLinear_boundary_iff (a b : Bool) :
    (∃ x y z : Bool, eq2NonLinear a b x y z = true) ↔ a = b := by
  cases a <;> cases b
  · exact ⟨fun _ => rfl, fun _ => ⟨false, true, true, by decide⟩⟩
  · constructor
    · rintro ⟨x, y, z, h⟩; cases x <;> cases y <;> cases z <;> simp [eq2NonLinear, mixedBit] at h
    · intro h; exact Bool.noConfusion h
  · constructor
    · rintro ⟨x, y, z, h⟩; cases x <;> cases y <;> cases z <;> simp [eq2NonLinear, mixedBit] at h
    · intro h; exact Bool.noConfusion h
  · exact ⟨fun _ => rfl, fun _ => ⟨false, false, true, by decide⟩⟩

theorem eq2NonLinear_count (a b : Bool) :
    eq2NonLinearCount a b = (if a = b then 4 else 0) := by
  cases a <;> cases b <;> decide

/-- Eliminating the shared interior port `x` from the 2-edge hypertree `{a, b, x}, {c, d, x}`
    yields the 4-ary hyper-resolution constraint `¬(a = b ∧ c = d ∧ a ≠ c)`. -/
def twoEdgeTree (a b c d x : Bool) : Bool :=
  mixedBit a b x && mixedBit c d x

def twoEdgeTreeCount (a b c d : Bool) : Nat :=
  (([false, true].map fun x => twoEdgeTree a b c d x).filter id).length

theorem twoEdgeTree_boundary_iff (a b c d : Bool) :
    (∃ x : Bool, twoEdgeTree a b c d x = true) ↔ ¬ (a = b ∧ c = d ∧ a ≠ c) := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    first
    | exact ⟨fun _ => by decide, fun _ => ⟨false, by decide⟩⟩
    | exact ⟨fun _ => by decide, fun _ => ⟨true, by decide⟩⟩
    | exact ⟨fun ⟨x, hx⟩ => by cases x <;> simp [twoEdgeTree, mixedBit] at hx, fun h => absurd (by decide) h⟩

theorem twoEdgeTree_count_histogram :
    let all4 := [false, true].flatMap fun a => [false, true].flatMap fun b =>
      [false, true].flatMap fun c => [false, true].map fun d => twoEdgeTreeCount a b c d
    (all4.filter (· == 0)).length = 2 ∧
    (all4.filter (· == 1)).length = 10 ∧
    (all4.filter (· == 2)).length = 4 := by
  decide

end OmegaCodex.Computation.DifferencePatchAlgebra
