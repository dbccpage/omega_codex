import FivePrinciples
import Lean4Lean.Theory.Meta
import Owe200.ForkDependentProduct
import WitnessedDifference.FiniteHostPrinciples

namespace Owe200.PublishedPrinciples.Fork

open Lean Lean4Lean Owe200.ForkPi Owe200.DeclarationBridge
open WitnessedDifference.FiniteHostPrinciples (World Access Atom Neg atom_monotone
  fork_root_em_fails fork_root_wlem_fails)

inductive Schema where | em | wlem | boolComp | uniqueBool | unique
  deriving DecidableEq

/-- Independent quotations tie the forcing cases to the entire source bodies,
    including the order of the premises and the scope of each witness. -/
def Schema.expr : Schema → VExpr
  | .em => vexpr(∀ p : Prop, p ∨ ¬p)
  | .wlem => vexpr(∀ p : Prop, ¬p ∨ ¬¬p)
  | .boolComp => vexpr(∀ (A : Type) (p : A → Prop), ∃ f : A → Bool, ∀ x, p x ↔ f x = true)
  | .uniqueBool => vexpr(∀ (A : Type) (r : A → Bool → Prop), (∀ x, ∃ b, r x b) →
      (∀ x b c, r x b → r x c → b = c) → ∃ f : A → Bool, ∀ x, r x (f x))
  | .unique => vexpr(∀ (A B : Type) (r : A → B → Prop), (∀ x, ∃ b, r x b) →
      (∀ x b c, r x b → r x c → b = c) → ∃ f : A → B, ∀ x, r x (f x))

def constant (A : Type) : Ctx.{0} := ⟨A, fun _ => A, fun _ a => a⟩

/-- Subobjects of X × Y are relations stable along both arrows. -/
structure Rel (X Y : Ctx.{0}) where
  root : X.root → Y.root → Prop
  leaf : (i : Bool) → X.leaf i → Y.leaf i → Prop
  stable : ∀ i x y, root x y → leaf i (X.go i x) (Y.go i y)

def AllTotal (r : A → B → Prop) := ∀ x, ∃ y, r x y
def Single (r : A → B → Prop) := ∀ x y z, r x y → r x z → y = z

def leafSection (X Y : Type) : Prop :=
  ∀ r : X → Y → Prop, AllTotal r → Single r → ∃ f : X → Y, ∀ x, r x (f x)

def rootSection (X Y : Ctx.{0}) : Prop :=
  ∀ r : Rel X Y,
    (AllTotal r.root ∧ ∀ i, AllTotal (r.leaf i)) →
    (Single r.root ∧ ∀ i, Single (r.leaf i)) →
    ∃ f : Sub X Y, (∀ x, r.root x (f.root x)) ∧ ∀ i x, r.leaf i x (f.leaf i x)

theorem leaf_section (X Y : Type) : leafSection X Y := by
  intro r total _
  exact ⟨fun x => Classical.choose (total x), fun x => Classical.choose_spec (total x)⟩

/-- Obtain the three functions separately. Single-valuedness at the leaves
    makes the squares commute, so gluing uses no further choice. -/
theorem section_from_components {X Y : Ctx.{0}} (here : leafSection X.root Y.root)
    (there : ∀ i, leafSection (X.leaf i) (Y.leaf i)) : rootSection X Y := by
  intro r total single
  obtain ⟨f, hf⟩ := here r.root total.1 single.1
  obtain ⟨g₀, h₀⟩ := there false (r.leaf false) (total.2 false) (single.2 false)
  obtain ⟨g₁, h₁⟩ := there true (r.leaf true) (total.2 true) (single.2 true)
  let g : (i : Bool) → X.leaf i → Y.leaf i
    | false => g₀
    | true => g₁
  have hg : ∀ i x, r.leaf i x (g i x) := by
    intro i; cases i
    · exact h₀
    · exact h₁
  exact ⟨⟨f, g, fun i x => single.2 i _ _ _ (r.stable i x _ (hf x)) (hg i _)⟩, hf, hg⟩

theorem root_section (X Y : Ctx.{0}) : rootSection X Y :=
  section_from_components (leaf_section _ _) (fun _ => leaf_section _ _)

structure Predicate (X : Ctx.{0}) where
  root : X.root → Prop
  leaf : (i : Bool) → X.leaf i → Prop
  stable : ∀ i x, root x → leaf i (X.go i x)

def rootComp (X : Ctx.{0}) : Prop :=
  ∀ p : Predicate X, ∃ f : Sub X (constant Bool),
    (∀ x, p.root x ↔ f.root x = true) ∧ ∀ i x, p.leaf i x ↔ f.leaf i x = true

private def leftOnly : Predicate (constant Unit) where
  root _ := False
  leaf i _ := i = true
  stable _ _ h := h.elim

theorem no_root_characteristic : ¬ rootComp (constant Unit) := by
  intro h
  obtain ⟨f, _, leaves⟩ := h leftOnly
  have left : f.leaf true () = true := (leaves true ()).mp rfl
  have rootTrue : f.root () = true := (f.comm true ()).trans left
  have right : f.leaf false () = true := (f.comm false ()).symm.trans rootTrue
  exact Bool.noConfusion ((leaves false ()).mpr right)

private def Mono (p : World → Prop) := ∀ w v, Access w v → p w → p v

/-- For a closed schematic quantifier at the root, test the whole fork
    and the two leaf stages. A root function is a natural map. At a leaf
    it is a set function. The two leaves have the same stage formula. -/
def Forces : Schema → Prop
  | .em => ∀ w p, Mono p → p w ∨ Neg p w
  | .wlem => ∀ w p, Mono p → Neg p w ∨ Neg (Neg p) w
  | .boolComp => (∀ X, rootComp X) ∧
      (∀ (A : Type) (p : A → Prop), ∃ f : A → Bool, ∀ x, p x ↔ f x = true)
  | .uniqueBool => (∀ X, rootSection X (constant Bool)) ∧ ∀ A, leafSection A Bool
  | .unique => (∀ X Y, rootSection X Y) ∧ ∀ A B, leafSection A B

theorem unique_iff_base : Forces .unique ↔ WitnessedDifference.PointingExtraction.UniqueChoice :=
  ⟨fun h => h.2, fun h => ⟨fun _ _ => section_from_components (h _ _) (fun _ => h _ _), h⟩⟩

theorem uniqueBool_iff_base : Forces .uniqueBool ↔ WitnessedDifference.LocatedCellPrices.UniqueChoiceBool :=
  ⟨fun h => h.2, fun h => ⟨fun _ => section_from_components (h _) (fun _ => h _), h⟩⟩

theorem negative_cases : ¬ Forces .em ∧ ¬ Forces .wlem ∧ ¬ Forces .boolComp :=
  ⟨fun h => fork_root_em_fails (h .root Atom fun _ _ => atom_monotone),
   fun h => fork_root_wlem_fails (h .root Atom fun _ _ => atom_monotone),
   fun h => no_root_characteristic (h.1 (constant Unit))⟩

theorem verdict (s : Schema) : Forces s ↔ s = .uniqueBool ∨ s = .unique := by
  cases s with
  | em => exact ⟨fun h => (negative_cases.1 h).elim, by simp⟩
  | wlem => exact ⟨fun h => (negative_cases.2.1 h).elim, by simp⟩
  | boolComp => exact ⟨fun h => (negative_cases.2.2 h).elim, by simp⟩
  | uniqueBool =>
    exact ⟨fun _ => .inl rfl, fun _ => ⟨fun X => root_section X _, fun A => leaf_section A _⟩⟩
  | unique =>
    exact ⟨fun _ => .inr rfl, fun _ => ⟨root_section, leaf_section⟩⟩

def named (s : Schema) : Declaration :=
  match s with
  | .em => sourceDecl% WitnessedDifference.LocatedCellPrices.EM
  | .wlem => sourceDecl% WitnessedDifference.ApartnessSchemaPrices.WLEM
  | .boolComp => sourceDecl% WitnessedDifference.LocatedCellPrices.BoolComp
  | .uniqueBool => sourceDecl% WitnessedDifference.LocatedCellPrices.UniqueChoiceBool
  | .unique => sourceDecl% WitnessedDifference.PointingExtraction.UniqueChoice

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

theorem source_meaning (s : Schema) : ((read (named s)).map (·.val.value)) = some s.expr := by
  cases s <;> rfl

/-- Connect the actual named definition, its typed unfolding, and the forcing
    verdict for the same quoted formula. -/
theorem published_verdict (s : Schema) :
    ∃ e, read (named s) = some e ∧ e.val.value = s.expr ∧
      formulaEnv.IsDefEq 0 [] (.const e.val.name []) s.expr (.sort .zero) ∧
      (Forces s ↔ s = .uniqueBool ∨ s = .unique) := by
  have mem : named s ∈ principles := by
    cases s <;> simp [named, principles]
  obtain ⟨e, parsed, _, _, eq⟩ := five_typed_unfoldings (named s) mem
  have matched := source_meaning s
  rw [parsed] at matched
  have body : e.val.value = s.expr := Option.some.inj matched
  exact ⟨e, parsed, body, body ▸ eq, verdict s⟩

#print axioms section_from_components
#print axioms unique_iff_base
#print axioms uniqueBool_iff_base
#print axioms negative_cases
#print axioms leaf_section
#print axioms root_section
#print axioms no_root_characteristic
#print axioms verdict
#print axioms source_meaning
#print axioms published_verdict

end Owe200.PublishedPrinciples.Fork
