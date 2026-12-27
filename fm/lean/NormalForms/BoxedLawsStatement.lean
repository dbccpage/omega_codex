import Init
import AlephObligationBridges

/-!
# BoxedLawsStatement — a Lean statement of the two boxed laws of S(n) (TFQ-0510)

This module supplies the item TFQ-0510 records as its missing obligation:
"no Lean statement of the boxed laws; they are declared design rules"
(`dag/derivations/05_mssn_sn/tfq_0510_sn_two_boxed_laws.md`, Lean 4
Theorems field; the same text is in the copy under
`dag/derivations/tfqm/derivations/05_mssn_sn/`). It is a STATEMENT
module: the two laws are stated as named propositions over a declared
tower structure. The laws themselves are not proved here, and no
theorem in this module claims that an arbitrary tower satisfies them.
TFQ-0510 and `PGW-SN-TWO-BOXED-LAWS` read the laws as design
requirements on later work, not as theorems that force the next event;
that reading is preserved. What is proved here is finite and
checkable: one concrete model of both laws, one concrete violation of
each law, the independence of the two laws from each other, two
consequences that follow when both laws are taken as hypotheses, and
an exact bridge showing the provenance-list form already mechanized in
`AlephObligationBridges` (`boxed_law_two_scoped`) is the Law-1 instance
of this statement for a specific tower built from a provenance list.

## The statement the estate supplies

TFQ-0510, section 1: "The S(n) strand states two boxed laws: S(n+1) may
contain only structure forced by an unresolved Genesis obstruction at
S(n), and a mathematical realization R(S(n)) has no authority to extend
S(n)." Its governing obligation: "name the unresolved demand and the
licensed response before S(n+1) is taken up, and refuse any extension
of S(n) argued from a property of a realization alone" (paraphrased in
one word: the source's verb for taking up a stage is the one the
estate's 2026-11-17 wording decision, recorded in the repository
`AGENTS.md`, replaced with "on terms"). The ANA-057 contract `nf.epistemic.nar_nf`
records the same content as: all generative morphisms strictly
endogenous to S(n); every external realization R(S(n)) has zero
authority to extend S(n). `tfq_2407_gth_lang_core.md` repeats the two
laws in the same words and records that no deep embedding is given.
`atlas/ANA-300-TFQM/lean4/AdmitImport.lean` records the laws as an
import record (`snImport`, conservativity `openStatus`): "The two boxed
laws of TFQ-0510, as a record. Not a core rule."

## Priced terms

The estate gives no definition of "forced", "unresolved Genesis
obstruction", "realization", or "authority to extend" beyond the
sentences above, so each appears below as a declared field of
`SnTower` (a parameter), never as a concrete definition invented in
this module:

* `Elem n` — the structure elements of stage S(n);
* `Obstruction n` — the obstructions recorded at stage S(n);
* `unresolved n o` — obstruction `o` at S(n) is unresolved;
* `forces n o x` — obstruction `o` at S(n) forces element `x` at
  S(n+1). The forcing obstruction sits at the same stage S(n), which
  is the endogeneity the contract names: the ground for an element of
  S(n+1) is internal to S(n), not imported from a realization;
* `Realization n` — realizations of S(n);
* `proposes n R x` — realization `R` proposes `x` as an extension;
* `authorized n R x` — realization `R` holds authority to extend S(n)
  by `x`. This is a declared predicate, not defined to be empty:
  Law 2 is the proposition that it is empty for every realization,
  and the negative control below uses a tower where it is not.

AuthorityEffect: None. `certified_implies_authorized: false`.
-/

namespace NormalForms
namespace BoxedLawsStatement

/-- A stage-indexed S(n) tower with every notion the boxed laws use
declared as a parameter. See the module header for the source text and
for why each field is a parameter rather than a definition. -/
structure SnTower where
  /-- Structure elements of stage S(n). -/
  Elem : Nat → Type
  /-- Obstructions recorded at stage S(n). -/
  Obstruction : Nat → Type
  /-- Realizations of stage S(n). -/
  Realization : Nat → Type
  /-- `x` is present at stage S(n). -/
  present : ∀ n, Elem n → Prop
  /-- Obstruction `o` at stage S(n) is unresolved. -/
  unresolved : ∀ n, Obstruction n → Prop
  /-- Obstruction `o` at stage S(n) forces `x` at stage S(n+1). -/
  forces : ∀ n, Obstruction n → Elem (n + 1) → Prop
  /-- Realization `R` of S(n) proposes `x` as an extension. -/
  proposes : ∀ n, Realization n → Elem (n + 1) → Prop
  /-- Realization `R` of S(n) holds authority to extend S(n) by `x`. -/
  authorized : ∀ n, Realization n → Elem (n + 1) → Prop

/-- Boxed Law 1 (TFQ-0510): S(n+1) may contain only structure forced
by an unresolved Genesis obstruction at S(n). A proposition over a
tower, not a field of the tower: a tower may or may not satisfy it. -/
def BoxedLawOne (T : SnTower) : Prop :=
  ∀ n (x : T.Elem (n + 1)), T.present (n + 1) x →
    ∃ o : T.Obstruction n, T.unresolved n o ∧ T.forces n o x

/-- Boxed Law 2 (TFQ-0510): a mathematical realization R(S(n)) has no
authority to extend S(n). Stated against the declared `authorized`
parameter; nothing in the definition of `SnTower` makes it hold. -/
def BoxedLawTwo (T : SnTower) : Prop :=
  ∀ n (R : T.Realization n) (x : T.Elem (n + 1)), ¬ T.authorized n R x

/-- The two boxed laws together, as one named proposition. -/
def BoxedLaws (T : SnTower) : Prop :=
  BoxedLawOne T ∧ BoxedLawTwo T

/-! ## Consequences, proved from the laws as hypotheses -/

/-- If Law 1 holds and stage S(n) has no unresolved obstruction, then
S(n+1) contains nothing: growth at a stage requires a named unresolved
obstruction at the previous stage. -/
theorem no_unresolved_no_growth (T : SnTower) (h1 : BoxedLawOne T)
    (n : Nat) (h : ∀ o : T.Obstruction n, ¬ T.unresolved n o)
    (x : T.Elem (n + 1)) : ¬ T.present (n + 1) x := by
  intro hpres
  obtain ⟨o, huno, _⟩ := h1 n x hpres
  exact h o huno

/-- The governing obligation of TFQ-0510 as a consequence: when both
laws hold, an extension that a realization proposes and that is
present at S(n+1) must name a forcing unresolved obstruction at S(n),
and the realization itself holds no authority for it. An extension
argued from a property of a realization alone has no standing here. -/
theorem realization_alone_refused (T : SnTower) (h : BoxedLaws T)
    (n : Nat) (R : T.Realization n) (x : T.Elem (n + 1))
    (_hprop : T.proposes n R x) (hpres : T.present (n + 1) x) :
    (∃ o : T.Obstruction n, T.unresolved n o ∧ T.forces n o x) ∧
      ¬ T.authorized n R x :=
  ⟨h.1 n x hpres, h.2 n R x⟩

/-! ## Concrete models and countermodels over `Fin 2` stages -/

/-- A tower satisfying both laws: the only element present at any
stage is `0`, the only unresolved obstruction is `0`, and `0` forces
exactly `0`; no realization is authorized for anything. -/
def positiveTower : SnTower where
  Elem := fun _ => Fin 2
  Obstruction := fun _ => Fin 2
  Realization := fun _ => Fin 1
  present := fun _ x => x = 0
  unresolved := fun _ o => o = 0
  forces := fun _ o x => o = 0 ∧ x = 0
  proposes := fun _ _ _ => False
  authorized := fun _ _ _ => False

theorem positive_tower_boxed_law_one : BoxedLawOne positiveTower := by
  intro n x hx
  exact ⟨(0 : Fin 2), rfl, rfl, hx⟩

theorem positive_tower_boxed_law_two : BoxedLawTwo positiveTower := by
  intro n R x h
  exact h

theorem positive_tower_boxed_laws : BoxedLaws positiveTower :=
  ⟨positive_tower_boxed_law_one, positive_tower_boxed_law_two⟩

/-- A tower violating Law 1 while satisfying Law 2: every element is
present at every stage, and no obstruction is unresolved, so nothing
present is forced. No realization is authorized. -/
def lawOneViolatingTower : SnTower where
  Elem := fun _ => Fin 2
  Obstruction := fun _ => Fin 2
  Realization := fun _ => Fin 1
  present := fun _ _ => True
  unresolved := fun _ _ => False
  forces := fun _ _ _ => False
  proposes := fun _ _ _ => False
  authorized := fun _ _ _ => False

theorem law_one_violating_tower_not_law_one :
    ¬ BoxedLawOne lawOneViolatingTower := by
  intro h
  obtain ⟨o, huno, _⟩ := h 0 (0 : Fin 2) trivial
  exact huno

theorem law_one_violating_tower_law_two :
    BoxedLawTwo lawOneViolatingTower := by
  intro n R x h
  exact h

/-- A tower satisfying Law 1 while violating Law 2: presence and
forcing are as in `positiveTower`, but a realization is authorized
for every proposed extension. Law 2 is therefore not a consequence
of Law 1, and Law 1 is not a consequence of Law 2 (by the previous
tower): the two laws are independent as stated. -/
def lawTwoViolatingTower : SnTower where
  Elem := fun _ => Fin 2
  Obstruction := fun _ => Fin 2
  Realization := fun _ => Fin 1
  present := fun _ x => x = 0
  unresolved := fun _ o => o = 0
  forces := fun _ o x => o = 0 ∧ x = 0
  proposes := fun _ _ _ => True
  authorized := fun _ _ _ => True

theorem law_two_violating_tower_law_one :
    BoxedLawOne lawTwoViolatingTower := by
  intro n x hx
  exact ⟨(0 : Fin 2), rfl, rfl, hx⟩

theorem law_two_violating_tower_not_law_two :
    ¬ BoxedLawTwo lawTwoViolatingTower := by
  intro h
  exact h 0 (0 : Fin 1) (0 : Fin 2) trivial

/-! ## The provenance-list form is a Law-1 instance -/

/-- The tower built from a provenance list, in the sense of the
contract form mechanized in `AlephObligationBridges`: an element (a
source tag) is present when it occurs in the list, and it is forced
exactly when it occurs and is endogenous. -/
def provenanceTower (l : List AlephObligationBridges.SourceTag) : SnTower where
  Elem := fun _ => AlephObligationBridges.SourceTag
  Obstruction := fun _ => Unit
  Realization := fun _ => Unit
  present := fun _ t => t ∈ l
  unresolved := fun _ _ => True
  forces := fun _ _ t =>
    t ∈ l ∧ t = AlephObligationBridges.SourceTag.endogenous
  proposes := fun _ _ _ => False
  authorized := fun _ _ _ => False

/-- Law 1 for the provenance tower is exactly the contract form
`narForm`: every tag in the list is endogenous. This is the statement
of which `AlephObligationBridges.boxed_law_two_scoped` is the
recorded consequence (an external tag is absent from the list). -/
theorem provenance_boxed_law_one_iff (l : List AlephObligationBridges.SourceTag) :
    BoxedLawOne (provenanceTower l) ↔ AlephObligationBridges.narForm l := by
  constructor
  · intro h t ht
    obtain ⟨o, -, -, hendo⟩ := h 0 t ht
    exact hendo
  · intro h n x hx
    exact ⟨(), trivial, hx, h x hx⟩

/-- Law 2 holds for the provenance tower: its `authorized` parameter
is empty, matching the contract's zero-authority clause for external
realizations. -/
theorem provenance_boxed_law_two (l : List AlephObligationBridges.SourceTag) :
    BoxedLawTwo (provenanceTower l) := by
  intro n R x h
  exact h

end BoxedLawsStatement
end NormalForms

#print axioms NormalForms.BoxedLawsStatement.no_unresolved_no_growth
#print axioms NormalForms.BoxedLawsStatement.realization_alone_refused
#print axioms NormalForms.BoxedLawsStatement.positive_tower_boxed_law_one
#print axioms NormalForms.BoxedLawsStatement.positive_tower_boxed_law_two
#print axioms NormalForms.BoxedLawsStatement.positive_tower_boxed_laws
#print axioms NormalForms.BoxedLawsStatement.law_one_violating_tower_not_law_one
#print axioms NormalForms.BoxedLawsStatement.law_one_violating_tower_law_two
#print axioms NormalForms.BoxedLawsStatement.law_two_violating_tower_law_one
#print axioms NormalForms.BoxedLawsStatement.law_two_violating_tower_not_law_two
#print axioms NormalForms.BoxedLawsStatement.provenance_boxed_law_one_iff
#print axioms NormalForms.BoxedLawsStatement.provenance_boxed_law_two
