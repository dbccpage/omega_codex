import Init.Data.List.Count

namespace FiniteSupportGluing

structure Context (M O : Type) where
  scope : List M
  support : List (M → O)

structure Section (M O : Type) where
  scope : List M
  value : M → O

variable {M O : Type} [DecidableEq M] [DecidableEq O]

def Agrees (l r : Section M O) : Prop :=
  ∀ x ∈ l.scope, x ∈ r.scope → l.value x = r.value x

def overlapCost (l r : Section M O) : Nat :=
  l.scope.countP (fun x => decide (x ∈ r.scope ∧ l.value x ≠ r.value x))

def incidentCost (left : Section M O) : List (Section M O) → Nat
  | [] => 0
  | right :: rest => overlapCost left right + incidentCost left rest

def defect : List (Section M O) → Nat
  | [] => 0
  | left :: rest => incidentCost left rest + defect rest

omit [DecidableEq M] [DecidableEq O] in
-- Lean 4.33 port (omega_codex, 2026-11-17): a local choice-free form of
-- `List.countP_eq_zero`, whose core proof uses Classical.choice.
private theorem countP_eq_zero_local {A : Type} (p : A → Bool) :
    ∀ (xs : List A), xs.countP p = 0 ↔ ∀ x ∈ xs, ¬ p x = true
  | [] => ⟨fun _ _ m => (nomatch m), fun _ => rfl⟩
  | y :: ys => by
    rw [List.countP_cons]
    have ih := countP_eq_zero_local p ys
    cases hy : p y
    · simp only [Bool.false_eq_true, if_false, Nat.add_zero, ih]
      constructor
      · intro h x m
        cases m with
        | head => simp [hy]
        | tail _ m => exact h x m
      · intro h x m
        exact h x (List.Mem.tail _ m)
    · simp only [if_true]
      constructor
      · intro h; exact absurd h (Nat.succ_ne_zero _)
      · intro h; exact absurd hy (h y (List.Mem.head _))

theorem overlap_zero_iff (l r : Section M O) :
    overlapCost l r = 0 ↔ Agrees l r := by
  rw [overlapCost, countP_eq_zero_local]
  constructor
  · intro zero x left right
    by_cases same : l.value x = r.value x
    · exact same
    · have impossible := zero x left
      simp [right, same] at impossible
  · intro agree x left
    by_cases right : x ∈ r.scope
    · simp [right, agree x left right]
    · simp [right]

private theorem incident_zero_iff (left : Section M O) (rest : List (Section M O)) :
    incidentCost left rest = 0 ↔ ∀ right ∈ rest, Agrees left right := by
  induction rest with
  | nil => simp [incidentCost]
  | cons right rest ih =>
    rw [incidentCost, Nat.add_eq_zero_iff, overlap_zero_iff, ih]
    simp

theorem defect_zero_iff_pairwise (selected : List (Section M O)) :
    defect selected = 0 ↔ selected.Pairwise Agrees := by
  induction selected with
  | nil => simp [defect]
  | cons left rest ih =>
    rw [defect, Nat.add_eq_zero_iff, incident_zero_iff, ih, List.pairwise_cons]

def assemble (default : O) : List (Section M O) → M → O
  | [], _ => default
  | row :: rest, x => if x ∈ row.scope then row.value x else assemble default rest x

def Extends (global : M → O) (selected : List (Section M O)) : Prop :=
  ∀ row ∈ selected, ∀ x ∈ row.scope, row.value x = global x

omit [DecidableEq O] in
theorem pairwise_assembles (default : O) (selected : List (Section M O))
    (compatible : selected.Pairwise Agrees) :
    Extends (assemble default selected) selected := by
  induction selected with
  | nil => simp [Extends]
  | cons row rest ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp compatible
    intro chosen member x inScope
    rcases List.mem_cons.mp member with rfl | later
    · simp [assemble, inScope]
    · by_cases seen : x ∈ row.scope
      · simpa [assemble, seen] using (head chosen later x seen inScope).symm
      · simpa [assemble, seen] using ih tail chosen later x inScope

theorem common_extension_has_zero_defect (global : M → O) (selected : List (Section M O))
    (extension : Extends global selected) : defect selected = 0 := by
  apply (defect_zero_iff_pairwise selected).mpr
  induction selected with
  | nil => simp
  | cons row rest ih =>
    rw [List.pairwise_cons]
    refine ⟨?_, ih (fun other member => extension other (List.mem_cons_of_mem row member))⟩
    intro other member x first second
    exact (extension row List.mem_cons_self x first).trans
      (extension other (List.mem_cons_of_mem row member) x second).symm

omit [DecidableEq M] [DecidableEq O] in
theorem extension_unique_on_cover (f g : M → O) (selected : List (Section M O))
    (hf : Extends f selected) (hg : Extends g selected) (x : M)
    (covered : ∃ row ∈ selected, x ∈ row.scope) : f x = g x := by
  obtain ⟨row, member, present⟩ := covered
  exact (hf row member x present).symm.trans (hg row member x present)

def families : List (Context M O) → List (List (Section M O))
  | [] => [[]]
  | ctx :: rest => ctx.support.flatMap (fun f => (families rest).map (fun xs => ⟨ctx.scope, f⟩ :: xs))

def Supported (global : M → O) (contexts : List (Context M O)) : Prop :=
  ∀ ctx ∈ contexts, ∃ f ∈ ctx.support, ∀ x ∈ ctx.scope, f x = global x

def PartialSupport (scope : List M) (values : M → O) (contexts : List (Context M O)) : Prop :=
  ∀ ctx ∈ contexts, ∃ f ∈ ctx.support, ∀ x ∈ scope, x ∈ ctx.scope → f x = values x

def CompatibleProjections (contexts : List (Context M O)) : Prop :=
  ∀ l ∈ contexts, ∀ r ∈ contexts, ∀ f ∈ l.support,
    ∃ g ∈ r.support, Agrees ⟨l.scope, f⟩ ⟨r.scope, g⟩

omit [DecidableEq M] [DecidableEq O] in
theorem local_projection_iff_partial_support (contexts : List (Context M O))
    (scope : List M) (values : M → O) (compatible : CompatibleProjections contexts)
    (contained : ∃ ctx ∈ contexts, ∀ x ∈ scope, x ∈ ctx.scope) :
    (∃ ctx ∈ contexts, (∀ x ∈ scope, x ∈ ctx.scope) ∧
      ∃ f ∈ ctx.support, ∀ x ∈ scope, f x = values x) ↔
    PartialSupport scope values contexts := by
  constructor
  · rintro ⟨ctx, member, inside, f, allowed, restriction⟩ other otherMem
    obtain ⟨g, permitted, agree⟩ := compatible ctx member other otherMem f allowed
    exact ⟨g, permitted, fun x localMem otherScope =>
      (agree x (inside x localMem) otherScope).symm.trans (restriction x localMem)⟩
  · intro admitted
    obtain ⟨ctx, member, inside⟩ := contained
    obtain ⟨f, allowed, same⟩ := admitted ctx member
    exact ⟨ctx, member, inside, f, allowed, fun x hx => same x hx (inside x hx)⟩

omit [DecidableEq M] [DecidableEq O] in
theorem partial_support_on_cover_iff_global (contexts : List (Context M O))
    (scope : List M) (values : M → O)
    (covered : ∀ ctx ∈ contexts, ∀ x ∈ ctx.scope, x ∈ scope) :
    PartialSupport scope values contexts ↔ Supported values contexts := by
  constructor
  · intro valid ctx member
    obtain ⟨f, allowed, extendsOn⟩ := valid ctx member
    exact ⟨f, allowed, fun x hx => extendsOn x (covered ctx member x hx) hx⟩
  · intro valid ctx member
    obtain ⟨f, allowed, extendsOn⟩ := valid ctx member
    exact ⟨f, allowed, fun x _ hx => extendsOn x hx⟩

omit [DecidableEq M] [DecidableEq O] in
theorem support_product_nonempty_iff (contexts : List (Context M O)) :
    (∃ selected, selected ∈ families contexts) ↔
      ∀ ctx ∈ contexts, ∃ f, f ∈ ctx.support := by
  induction contexts with
  | nil => simp [families]
  | cons ctx rest ih =>
    constructor
    · rintro ⟨selected, member⟩
      obtain ⟨f, support, mapped⟩ := List.mem_flatMap.mp member
      obtain ⟨xs, family, _⟩ := List.mem_map.mp mapped
      intro other present
      rcases List.mem_cons.mp present with rfl | later
      · exact ⟨f, support⟩
      · exact ih.mp ⟨xs, family⟩ other later
    · intro all
      obtain ⟨f, permitted⟩ := all ctx List.mem_cons_self
      obtain ⟨xs, family⟩ := ih.mpr (fun c hc => all c (List.mem_cons_of_mem ctx hc))
      exact ⟨_, List.mem_flatMap.mpr ⟨f, permitted, List.mem_map.mpr ⟨xs, family, rfl⟩⟩⟩

omit [DecidableEq M] [DecidableEq O] in
theorem supported_iff_family_extension (global : M → O) (contexts : List (Context M O)) :
    Supported global contexts ↔ ∃ selected ∈ families contexts, Extends global selected := by
  induction contexts with
  | nil => simp [families, Supported, Extends]
  | cons ctx rest ih =>
    constructor
    · intro supported
      obtain ⟨f, included, restriction⟩ := supported ctx List.mem_cons_self
      obtain ⟨xs, member, valid⟩ := ih.mp
        (fun other later => supported other (List.mem_cons_of_mem ctx later))
      refine ⟨⟨ctx.scope, f⟩ :: xs,
        List.mem_flatMap.mpr ⟨f, included, List.mem_map.mpr ⟨xs, member, rfl⟩⟩, ?_⟩
      intro row rowMem
      rcases List.mem_cons.mp rowMem with rfl | later
      · exact restriction
      · exact valid row later
    · rintro ⟨selected, member, valid⟩
      obtain ⟨f, included, mapped⟩ := List.mem_flatMap.mp member
      obtain ⟨xs, tail, rfl⟩ := List.mem_map.mp mapped
      intro other otherMem
      rcases List.mem_cons.mp otherMem with rfl | later
      · exact ⟨f, included, valid _ List.mem_cons_self⟩
      · exact ih.mpr ⟨xs, tail, fun row rowMem => valid row (List.mem_cons_of_mem _ rowMem)⟩ other later

def cheapest {A : Type} (score : A → Nat) (start : A) (rest : List A) : A :=
  rest.foldl (fun best next => if score next < score best then next else best) start

private theorem cheapest_correct {A : Type} (score : A → Nat) (start : A) (rest : List A) :
    cheapest score start rest ∈ start :: rest ∧
    ∀ value ∈ start :: rest, score (cheapest score start rest) ≤ score value := by
  induction rest generalizing start with
  | nil => simp [cheapest]
  | cons next rest ih =>
    let pick := if score next < score start then next else start
    have boundStart : score pick ≤ score start := by dsimp [pick]; split <;> omega
    have boundNext : score pick ≤ score next := by dsimp [pick]; split <;> omega
    have picked : pick ∈ start :: next :: rest := by dsimp [pick]; split <;> simp
    have certificate := ih pick
    change cheapest score pick rest ∈ start :: next :: rest ∧
      ∀ value ∈ start :: next :: rest, score (cheapest score pick rest) ≤ score value
    constructor
    · rcases List.mem_cons.mp certificate.1 with same | later
      · rwa [same]
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ later)
    · intro value member
      have lePick := certificate.2 pick List.mem_cons_self
      rcases List.mem_cons.mp member with rfl | later
      · exact Nat.le_trans lePick boundStart
      · rcases List.mem_cons.mp later with rfl | inRest
        · exact Nat.le_trans lePick boundNext
        · exact certificate.2 value (List.mem_cons_of_mem _ inRest)

def solve (contexts : List (Context M O)) : Option (List (Section M O)) :=
  match families contexts with
  | [] => none
  | first :: rest => some (cheapest defect first rest)

theorem solver_none_iff (contexts : List (Context M O)) :
    solve contexts = none ↔ ¬ ∀ ctx ∈ contexts, ∃ f, f ∈ ctx.support := by
  rw [← support_product_nonempty_iff]
  unfold solve
  cases families contexts <;> simp

theorem solver_attains_minimum (contexts : List (Context M O)) (selected : List (Section M O))
    (found : solve contexts = some selected) :
    selected ∈ families contexts ∧ ∀ other ∈ families contexts, defect selected ≤ defect other := by
  unfold solve at found
  cases outcomes : families contexts with
  | nil => simp [outcomes] at found
  | cons first rest =>
    rw [outcomes, Option.some.injEq] at found
    rw [← found]
    exact cheapest_correct defect first rest

theorem minimum_zero_iff_global_support (default : O) (contexts : List (Context M O)) :
    (∃ selected, solve contexts = some selected ∧ defect selected = 0) ↔
      ∃ global, Supported global contexts := by
  constructor
  · rintro ⟨selected, found, zero⟩
    have legal := (solver_attains_minimum contexts selected found).1
    have compatible := (defect_zero_iff_pairwise selected).mp zero
    exact ⟨assemble default selected,
      (supported_iff_family_extension _ _).mpr
        ⟨selected, legal, pairwise_assembles default selected compatible⟩⟩
  · rintro ⟨global, supported⟩
    obtain ⟨candidate, family, extension⟩ := (supported_iff_family_extension _ _).mp supported
    have zero := common_extension_has_zero_defect global candidate extension
    cases found : solve contexts with
    | none =>
      have noFamily := (solver_none_iff contexts).mp found
      exact (noFamily ((support_product_nonempty_iff contexts).mp ⟨candidate, family⟩)).elim
    | some selected =>
      have bound := (solver_attains_minimum contexts selected found).2 candidate family
      exact ⟨selected, rfl, by omega⟩

theorem positive_minimum_iff_no_global (default : O) (contexts : List (Context M O))
    (selected : List (Section M O)) (found : solve contexts = some selected) :
    0 < defect selected ↔ ¬ ∃ global, Supported global contexts := by
  rw [← minimum_zero_iff_global_support default contexts]
  constructor
  · rintro positive ⟨other, otherFound, zero⟩
    have same := Option.some.inj (found.symm.trans otherFound)
    rw [← same] at zero
    omega
  · intro excluded
    have nonzero : defect selected ≠ 0 := fun zero => excluded ⟨selected, found, zero⟩
    omega

private def pairContext (a b : Nat) : Context Nat Bool :=
  ⟨[a,b], [fun _ => false, fun x => x == a, fun x => x == b, fun _ => true]⟩

theorem full_support_can_disagree :
    let contexts := [pairContext 0 1, pairContext 1 2]
    (∃ selected, solve contexts = some selected ∧ defect selected = 0) ∧
    ∃ selected ∈ families contexts, 0 < defect selected := by
  constructor
  · apply (minimum_zero_iff_global_support false _).mpr
    refine ⟨fun _ => false, ?_⟩
    intro ctx member
    rcases List.mem_cons.mp member with rfl | other
    · exact ⟨fun _ => false, List.mem_cons_self, fun _ _ => rfl⟩
    · have h : ctx = pairContext 1 2 := by simpa using other
      subst ctx
      exact ⟨fun _ => false, List.mem_cons_self, fun _ _ => rfl⟩
  · refine ⟨[⟨[0,1], fun _ => false⟩, ⟨[1,2], fun _ => true⟩], ?_, by decide⟩
    apply List.mem_flatMap.mpr
    refine ⟨fun _ => false, List.mem_cons_self, List.mem_map.mpr ⟨_, ?_, rfl⟩⟩
    apply List.mem_flatMap.mpr
    exact ⟨fun _ => true, by simp [pairContext], List.mem_map.mpr ⟨[], List.mem_cons_self, rfl⟩⟩

#print axioms overlap_zero_iff
#print axioms defect_zero_iff_pairwise
#print axioms pairwise_assembles
#print axioms common_extension_has_zero_defect
#print axioms extension_unique_on_cover
#print axioms local_projection_iff_partial_support
#print axioms partial_support_on_cover_iff_global
#print axioms support_product_nonempty_iff
#print axioms supported_iff_family_extension
#print axioms solver_none_iff
#print axioms solver_attains_minimum
#print axioms minimum_zero_iff_global_support
#print axioms positive_minimum_iff_no_global
#print axioms full_support_can_disagree

end FiniteSupportGluing

namespace RunningIntersection

open FiniteSupportGluing

variable {M O : Type} [DecidableEq M]

def Covered (earlier : List (Context M O)) (x : M) : Prop :=
  ∃ ctx ∈ earlier, x ∈ ctx.scope

def Transfers (parent child : Context M O) : Prop :=
  ∀ f ∈ parent.support, ∃ g ∈ child.support, Agrees ⟨parent.scope, f⟩ ⟨child.scope, g⟩

/-- The list is stored newest first. Each root is disjoint from earlier scopes. -/
inductive JoinReady : List (Context M O) → Prop where
  | empty : JoinReady []
  | root {earlier child} : JoinReady earlier →
      (∃ row, row ∈ child.support) →
      (∀ x ∈ child.scope, ¬ Covered earlier x) → JoinReady (child :: earlier)
  | attach {earlier parent child} : JoinReady earlier → parent ∈ earlier →
      (∀ x ∈ child.scope, Covered earlier x → x ∈ parent.scope) →
      Transfers parent child → JoinReady (child :: earlier)

theorem append_row {earlier : List (Context M O)} {child : Context M O}
    {global row : M → O} (old : Supported global earlier) (allowed : row ∈ child.support)
    (agrees : ∀ x ∈ child.scope, Covered earlier x → row x = global x) :
    ∃ extended, Supported extended (child :: earlier) ∧
      ∀ x, Covered earlier x → extended x = global x := by
  let extended := fun x => if x ∈ child.scope then row x else global x
  have preserves : ∀ x, Covered earlier x → extended x = global x := by
    intro x covered
    by_cases inside : x ∈ child.scope
    · simpa [extended, inside] using agrees x inside covered
    · simp [extended, inside]
  refine ⟨extended, ?_, preserves⟩
  intro ctx member
  rcases List.mem_cons.mp member with rfl | prior
  · exact ⟨row, allowed, fun x inside => by simp [extended, inside]⟩
  · obtain ⟨previous, permitted, restriction⟩ := old ctx prior
    exact ⟨previous, permitted, fun x inside =>
      (restriction x inside).trans (preserves x ⟨ctx, prior, inside⟩).symm⟩

theorem extend_child {earlier : List (Context M O)} {parent child : Context M O}
    {global : M → O} (old : Supported global earlier) (member : parent ∈ earlier)
    (separates : ∀ x ∈ child.scope, Covered earlier x → x ∈ parent.scope)
    (transfers : Transfers parent child) :
    ∃ extended, Supported extended (child :: earlier) ∧
      ∀ x, Covered earlier x → extended x = global x := by
  obtain ⟨f, allowed, restriction⟩ := old parent member
  obtain ⟨g, permitted, agrees⟩ := transfers f allowed
  apply append_row old permitted
  intro x inChild covered
  have inParent := separates x inChild covered
  exact (agrees x inParent inChild).symm.trans (restriction x inParent)

theorem join_supported (default : O) {contexts : List (Context M O)}
    (ready : JoinReady contexts) : ∃ global, Supported global contexts := by
  induction ready with
  | empty => exact ⟨fun _ => default, fun _ member => nomatch member⟩
  | root _ nonempty disjoint ih =>
    obtain ⟨global, supported⟩ := ih
    obtain ⟨row, allowed⟩ := nonempty
    obtain ⟨extended, valid, _⟩ := append_row supported allowed
      (fun x inChild covered => (disjoint x inChild covered).elim)
    exact ⟨extended, valid⟩
  | attach _ member separates transfers ih =>
    obtain ⟨global, supported⟩ := ih
    obtain ⟨extended, valid, _⟩ := extend_child supported member separates transfers
    exact ⟨extended, valid⟩

theorem join_minimum_zero [DecidableEq O] (default : O) {contexts : List (Context M O)}
    (ready : JoinReady contexts) : ∃ selected, solve contexts = some selected ∧ defect selected = 0 :=
  (minimum_zero_iff_global_support default contexts).mpr (join_supported default ready)

#print axioms append_row
#print axioms extend_child
#print axioms join_supported
#print axioms join_minimum_zero

end RunningIntersection
