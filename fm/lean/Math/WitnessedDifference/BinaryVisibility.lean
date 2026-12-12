import Aleph.«1.1.0.0.153.RungIso»

/-!
# Binary regimes: separability is row and column visibility

Source: 19L57G1 at revision 217130a61a1c591d42f746f7508ffa27b6f7b03b, path
`research/setting_translation/lean/Visible.lean` (`Binary`, `two_slots` (here `slots_two_iff`), `wfCtx_binary`,
`Visible`, `separable_iff_visible`, `collapsed_iff_not_visible`, `visible_iff_rows_columns`,
`A_separable`, `A_separable_rev`, `witness_alone_invisible`, `everyPair_collapsed`,
`noPair_collapsed`). This is a Lean 4.33 core-only reconstruction on the carrier
`RungRegime` of WdpBatch9, with `wf`, `wfCtx`, `separable` and `collapsed` taken from
RungIso (`collapsedRung` ignores well-formedness, so it is not used).

Layer: formal distinction. The module states, for a regime all of whose forms have arity
two, which contexts are well formed and that separability of two data is a decidable
comparison of self-instances, rows and columns.

Admissions: the chosen carrier `RungRegime` with `Nat` data and instances as pairs of a
form index and an argument list; the arity hypothesis `Binary` (every admitted form has
arity two); the well-formed context grammar of RungIso (`wfCtx`); `DecidableEq` on `Nat`
through the instance membership test; the two-point exhibits are chosen regimes on the
data 0 and 1 with a single form of arity two, decided by `decide`. The legacy encoding
of a finite setting is not carried: the exhibits are chosen two-point regimes (`bothLinks`, `everyPair`, `noPair`) with one binary form, decided directly.

Differences from the legacy. The legacy statements are over its own `Regime`; here they
are over `RungRegime`. `Visible` is quantified over a form index below the form count, as
in the legacy. `collapsed_iff_not_visible` is derived from RungIso's
`collapsed_iff_not_separable`, which keeps the proof constructive. `A_separable` is stated
on a regime with one form hypothesis: some form `f` of the regime has the link `(f,[a,b])`
derivable and `(f,[b,b])` not derivable; the legacy states it on an encoded finite
setting, which is the special case of one form. Both orders are stated.

Negative fixtures: `unary_form_not_visible` and `ternary_form_not_visible` give regimes
with a form of arity one, respectively three, that are separable but not visible, so the
hypothesis `Binary` of `separable_iff_visible` is needed. `visible_needs_admitted` and `visible_needs_admitted_rev` (the mirror, second datum unadmitted) show
that the admitted-data hypotheses of `visible_iff_rows_columns` are needed: with an
unadmitted datum the self-instance clause is the only witness.

Not carried: the engine statements of the legacy file (`Fire`, `IsMin`, `validResponse`,
minima, `seed_embeds`), which depend on the Magnification engine and carry minimum claims;
the three encoded-setting exhibits `selfOnly_visible`, `linkOnly_visible` and
`selfAndLink_visible` of the legacy file (the encoding of a finite setting is not carried).
No minimum or lower bound is stated here. MinimalSeparation's
`separable4_iff_collapsed4Bool_false` decides separability by context enumeration on
another carrier (`Regime4`); it is cited, not imported.
-/

namespace WitnessedDifference.BinaryVisibility

open WitnessedDifference.WdpBatch9
open WitnessedDifference.RungIso

/-! ## 1. Contexts of a binary regime -/

/-- Every admitted form has arity two. -/
def Binary (r : RungRegime) : Prop := ∀ a ∈ r.forms, a = 2

instance (r : RungRegime) : Decidable (Binary r) := by
  unfold Binary; infer_instance

theorem binary_getD {r : RungRegime} (hb : Binary r) {f : Nat} (hf : f < r.forms.length) :
    r.forms.getD f 0 = 2 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hf]
  exact hb _ (List.getElem_mem hf)

/-- The slot lists of length two with a hole whose filled slots are admitted are the three
shapes: two holes, hole then datum, datum then hole. Derived by cases on the list. -/
theorem slots_two_iff (n : Nat) (sl : List (Option Nat)) :
    (sl.length = 2 ∧ none ∈ sl ∧ ∀ s ∈ sl, slotOk n s) ↔
      (sl = [none, none] ∨
        ∃ w, w < n ∧ (sl = [none, some w] ∨ sl = [some w, none])) := by
  match sl with
  | [] => exact ⟨fun h => by have := h.1; simp at this, fun h => by simp at h⟩
  | [_] => exact ⟨fun h => by have := h.1; simp at this, fun h => by simp at h⟩
  | [a, b] =>
    cases a <;> cases b <;> simp [slotOk]
  | _ :: _ :: _ :: t =>
    exact ⟨fun h => by have := h.1; simp at this, fun h => by simp at h⟩

/-- The well-formed contexts of a binary regime are the self-instance shape (two holes),
the row shape (hole, admitted datum) and the column shape (admitted datum, hole). -/
theorem wfCtx_binary {r : RungRegime} (hb : Binary r) (c : RungCtx) :
    wfCtx r c ↔ c.form < r.forms.length ∧
      (c.slots = [none, none] ∨
        ∃ w, w < r.data ∧ (c.slots = [none, some w] ∨ c.slots = [some w, none])) :=
  ⟨fun ⟨hf, hl, hh, hok⟩ =>
      ⟨hf, (slots_two_iff r.data c.slots).mp ⟨hl.trans (binary_getD hb hf), hh, hok⟩⟩,
   fun ⟨hf, hs⟩ =>
      let ⟨hl, hh, hok⟩ := (slots_two_iff r.data c.slots).mpr hs
      ⟨hf, hl.trans (binary_getD hb hf).symm, hh, hok⟩⟩

theorem wfCtx_row {r : RungRegime} (hb : Binary r) {f w : Nat} (hf : f < r.forms.length)
    (hw : w < r.data) : wfCtx r ⟨f, [none, some w]⟩ :=
  (wfCtx_binary hb _).mpr ⟨hf, Or.inr ⟨w, hw, Or.inl rfl⟩⟩

theorem wfCtx_column {r : RungRegime} (hb : Binary r) {f w : Nat} (hf : f < r.forms.length)
    (hw : w < r.data) : wfCtx r ⟨f, [some w, none]⟩ :=
  (wfCtx_binary hb _).mpr ⟨hf, Or.inr ⟨w, hw, Or.inr rfl⟩⟩

/-! ## 2. Visibility -/

/-- Some form's self-instance, row at an admitted datum, or column at an admitted datum
reads the two data differently. -/
def Visible (r : RungRegime) (u v : Nat) : Prop :=
  ∃ f, f < r.forms.length ∧
    (¬ (derivableRung r (f, [u, u]) ↔ derivableRung r (f, [v, v])) ∨
      ∃ w, w < r.data ∧
        (¬ (derivableRung r (f, [u, w]) ↔ derivableRung r (f, [v, w])) ∨
          ¬ (derivableRung r (f, [w, u]) ↔ derivableRung r (f, [w, v]))))

instance (r : RungRegime) (u v : Nat) : Decidable (Visible r u v) := by
  unfold Visible; infer_instance

/-- A well-formed context that reads the two data differently makes them visible. -/
theorem visible_of_ctx {r : RungRegime} (hb : Binary r) {u v : Nat} (c : RungCtx)
    (hc : wfCtx r c)
    (hne : ¬ (derivableRung r (plugCtx c u) ↔ derivableRung r (plugCtx c v))) :
    Visible r u v :=
  let ⟨hf, hs⟩ := (wfCtx_binary hb c).mp hc
  ⟨c.form, hf, hs.elim (fun h => Or.inl (by simpa [plugCtx, h] using hne))
    (fun ⟨w, hw, h⟩ => Or.inr ⟨w, hw, h.elim
      (fun h' => Or.inl (by simpa [plugCtx, h'] using hne))
      (fun h' => Or.inr (by simpa [plugCtx, h'] using hne))⟩)⟩

/-- Separable data are visible. -/
theorem visible_of_separable {r : RungRegime} (hb : Binary r) {u v : Nat}
    (h : separable r u v) : Visible r u v :=
  let ⟨c, hc, hne⟩ := h
  visible_of_ctx hb c hc hne

/-- Visible data are separable: the witnessing shape is itself a well-formed context. -/
theorem separable_of_visible {r : RungRegime} (hb : Binary r) {u v : Nat}
    (h : Visible r u v) : separable r u v :=
  let ⟨f, hf, h⟩ := h
  h.elim (fun d => ⟨⟨f, [none, none]⟩, (wfCtx_binary hb _).mpr ⟨hf, Or.inl rfl⟩, d⟩)
    (fun ⟨w, hw, d⟩ => d.elim
      (fun d => ⟨⟨f, [none, some w]⟩, wfCtx_row hb hf hw, d⟩)
      (fun d => ⟨⟨f, [some w, none]⟩, wfCtx_column hb hf hw, d⟩))

/-- In a binary regime, two data are separable exactly when they are visible. -/
theorem separable_iff_visible {r : RungRegime} (hb : Binary r) (u v : Nat) :
    separable r u v ↔ Visible r u v :=
  ⟨visible_of_separable hb, separable_of_visible hb⟩

/-- In a binary regime, two data are collapsed exactly when they are not visible. -/
theorem collapsed_iff_not_visible {r : RungRegime} (hb : Binary r) (u v : Nat) :
    collapsed r u v ↔ ¬ Visible r u v := by
  rw [collapsed_iff_not_separable, separable_iff_visible hb]

/-- Propositional step: if `A` and `C` differ, `B` differs from `C` or from `A`. -/
theorem iff_gap {A B C : Prop} [Decidable A] [Decidable B] [Decidable C]
    (h : ¬ (A ↔ C)) : ¬ (B ↔ C) ∨ ¬ (A ↔ B) := by
  cases Decidable.em B with
  | inl hB =>
    cases Decidable.em A with
    | inl hA => exact Or.inl (fun e => h ⟨fun _ => e.mp hB, fun _ => hA⟩)
    | inr hA => exact Or.inr (fun e => hA (e.mpr hB))
  | inr hB =>
    cases Decidable.em A with
    | inl hA => exact Or.inr (fun e => hB (e.mp hA))
    | inr hA => exact Or.inl (fun e => h ⟨fun a => absurd a hA, fun c => absurd (e.mpr c) hB⟩)

/-- Forward half of the redundancy: a self-instance gap yields a row or column gap, using
the row at `v` and the column at `u`. -/
theorem rows_columns_of_self {r : RungRegime} {u v f : Nat} (hu : u < r.data)
    (hv : v < r.data)
    (h : ¬ (derivableRung r (f, [u, u]) ↔ derivableRung r (f, [v, v]))) :
    ∃ w, w < r.data ∧
      (¬ (derivableRung r (f, [u, w]) ↔ derivableRung r (f, [v, w])) ∨
        ¬ (derivableRung r (f, [w, u]) ↔ derivableRung r (f, [w, v]))) :=
  (iff_gap (B := derivableRung r (f, [u, v])) h).elim
    (fun g => ⟨v, hv, Or.inl g⟩) (fun g => ⟨u, hu, Or.inr g⟩)

/-- For admitted data the self-instance clause is redundant: visibility is a row or a
column difference. -/
theorem visible_iff_rows_columns {r : RungRegime} {u v : Nat} (hu : u < r.data)
    (hv : v < r.data) :
    Visible r u v ↔
      ∃ f, f < r.forms.length ∧ ∃ w, w < r.data ∧
        (¬ (derivableRung r (f, [u, w]) ↔ derivableRung r (f, [v, w])) ∨
          ¬ (derivableRung r (f, [w, u]) ↔ derivableRung r (f, [w, v]))) :=
  ⟨fun ⟨f, hf, h⟩ => ⟨f, hf, h.elim (rows_columns_of_self hu hv) (fun ⟨w, hw, g⟩ => ⟨w, hw, g⟩)⟩,
   fun ⟨f, hf, w, hw, g⟩ => ⟨f, hf, Or.inr ⟨w, hw, g⟩⟩⟩

/-! ## 3. Exhibits on two points -/

/-- A witnessed irreflexive pair: some form has the link `a, b` derivable and the
self-instance at `b` not derivable. The row context at `b` separates `a` from `b`. -/
theorem A_separable {r : RungRegime} (hb : Binary r) {f a b : Nat}
    (hf : f < r.forms.length) (hbd : b < r.data)
    (hlink : derivableRung r (f, [a, b])) (hself : ¬ derivableRung r (f, [b, b])) :
    separable r a b :=
  ⟨⟨f, [none, some b]⟩, wfCtx_row hb hf hbd, fun h => hself (h.mp hlink)⟩

theorem A_separable_rev {r : RungRegime} (hb : Binary r) {f a b : Nat}
    (hf : f < r.forms.length) (hbd : b < r.data)
    (hlink : derivableRung r (f, [a, b])) (hself : ¬ derivableRung r (f, [b, b])) :
    separable r b a := by
  obtain ⟨c, hc, hne⟩ := A_separable hb hf hbd hlink hself
  exact ⟨c, hc, fun h => hne h.symm⟩

/-- The regime of two points, one binary form, and the given instances. -/
def pairRegime (is : List (Nat × List Nat)) : RungRegime := ⟨2, [2], is, [], []⟩

/-- Both links, no self-instance. -/
def bothLinks : RungRegime := pairRegime [(0, [0, 1]), (0, [1, 0])]

/-- The constant relation, every pair asserted. -/
def everyPair : RungRegime := pairRegime [(0, [0, 0]), (0, [0, 1]), (0, [1, 0]), (0, [1, 1])]

/-- No pair asserted. -/
def noPair : RungRegime := pairRegime []

theorem pairRegime_binary (is : List (Nat × List Nat)) : Binary (pairRegime is) := by
  intro a ha
  exact List.mem_singleton.mp ha

theorem bothLinks_separable : separable bothLinks 0 1 ∧ separable bothLinks 1 0 :=
  ⟨A_separable (pairRegime_binary _) (f := 0) (by decide) (by decide) (by decide) (by decide),
   A_separable_rev (pairRegime_binary _) (f := 0) (by decide) (by decide) (by decide) (by decide)⟩

theorem everyPair_collapsed : collapsed everyPair 0 1 ∧ collapsed everyPair 1 0 :=
  ⟨(collapsed_iff_not_visible (pairRegime_binary _) 0 1).mpr (by decide),
   (collapsed_iff_not_visible (pairRegime_binary _) 1 0).mpr (by decide)⟩

theorem noPair_collapsed : collapsed noPair 0 1 ∧ collapsed noPair 1 0 :=
  ⟨(collapsed_iff_not_visible (pairRegime_binary _) 0 1).mpr (by decide),
   (collapsed_iff_not_visible (pairRegime_binary _) 1 0).mpr (by decide)⟩

/-- The pair asserted in the constant relation is derivable, and still collapsed: a bare
witness without an irreflexive reading leaves the pair invisible. -/
theorem witness_alone_invisible :
    derivableRung everyPair (0, [0, 1]) ∧ collapsed everyPair 0 1 :=
  ⟨by decide, everyPair_collapsed.1⟩

/-! ## 4. Negative fixtures -/

/-- A form of arity one: separable, but no binary self-instance, row or column sees it. -/
def unaryForm : RungRegime := ⟨2, [1], [(0, [0])], [], []⟩

/-- A form of arity three: separable, but not visible. -/
def ternaryForm : RungRegime := ⟨2, [3], [(0, [0, 0, 1])], [], []⟩

theorem unary_form_not_visible :
    separable unaryForm 0 1 ∧ ¬ Visible unaryForm 0 1 ∧ ¬ Binary unaryForm :=
  ⟨⟨⟨0, [none]⟩, by decide, by decide⟩, by decide, by decide⟩

theorem ternary_form_not_visible :
    separable ternaryForm 0 1 ∧ ¬ Visible ternaryForm 0 1 ∧ ¬ Binary ternaryForm :=
  ⟨⟨⟨0, [none, some 0, some 1]⟩, by decide, by decide⟩, by decide, by decide⟩

/-- Without admitted data the self-instance clause is the only witness: datum 5 is not
admitted, visibility holds through the self-instance, and no row or column at an admitted
datum sees the difference. -/
theorem visible_needs_admitted :
    Visible (pairRegime [(0, [5, 5])]) 5 0 ∧
    ¬ (∃ f, f < (pairRegime [(0, [5, 5])]).forms.length ∧
        ∃ w, w < (pairRegime [(0, [5, 5])]).data ∧
          (¬ (derivableRung (pairRegime [(0, [5, 5])]) (f, [5, w]) ↔
              derivableRung (pairRegime [(0, [5, 5])]) (f, [0, w])) ∨
            ¬ (derivableRung (pairRegime [(0, [5, 5])]) (f, [w, 5]) ↔
              derivableRung (pairRegime [(0, [5, 5])]) (f, [w, 0])))) :=
  ⟨by decide, by decide⟩

/-- Mirror of `visible_needs_admitted`: the second datum is the unadmitted one. -/
theorem visible_needs_admitted_rev :
    Visible (pairRegime [(0, [5, 5])]) 0 5 ∧
    ¬ (∃ f, f < (pairRegime [(0, [5, 5])]).forms.length ∧
        ∃ w, w < (pairRegime [(0, [5, 5])]).data ∧
          (¬ (derivableRung (pairRegime [(0, [5, 5])]) (f, [0, w]) ↔
              derivableRung (pairRegime [(0, [5, 5])]) (f, [5, w])) ∨
            ¬ (derivableRung (pairRegime [(0, [5, 5])]) (f, [w, 0]) ↔
              derivableRung (pairRegime [(0, [5, 5])]) (f, [w, 5])))) :=
  ⟨by decide, by decide⟩

end WitnessedDifference.BinaryVisibility
