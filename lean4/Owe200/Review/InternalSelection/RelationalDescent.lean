import Init

namespace Owe200.RelationalDescent

universe u v

structure Category (O : Type u) where
  Hom : O → O → Type v
  ident (X : O) : Hom X X
  comp {X Y Z : O} : Hom X Y → Hom Y Z → Hom X Z
  left_id {X Y} (f : Hom X Y) : comp (ident X) f = f
  right_id {X Y} (f : Hom X Y) : comp f (ident Y) = f
  assoc {X Y Z W} (f : Hom X Y) (g : Hom Y Z) (h : Hom Z W) : comp (comp f g) h = comp f (comp g h)

variable {O : Type u} (C : Category.{u,v} O)
local infixr:80 " ≫ " => C.comp

def Mono {R I} (p : C.Hom R I) := ∀ {Z} (a b : C.Hom Z R), a ≫ p = b ≫ p → a = b
def Epi {R I} (p : C.Hom R I) := ∀ {Z} (f g : C.Hom I Z), p ≫ f = p ≫ g → f = g

/-- Totality of a relation in regular-category semantics says that its
    first projection is a regular epimorphism. -/
def RegularEpi {R I} (p : C.Hom R I) : Prop :=
  ∃ K, ∃ a b : C.Hom K R, a ≫ p = b ≫ p ∧
    ∀ (Z : O) (q : C.Hom R Z), a ≫ q = b ≫ q →
      ∃ f : C.Hom I Z, p ≫ f = q ∧ ∀ g, p ≫ g = q → g = f

/-- Single-valuedness tested at all generalized elements. -/
def SingleValued {R I Y} (p : C.Hom R I) (q : C.Hom R Y) :=
  ∀ {Z} (a b : C.Hom Z R), a ≫ p = b ≫ p → a ≫ q = b ≫ q

theorem regular_epi_is_epi {R I} {p : C.Hom R I} (total : RegularEpi C p) : Epi C p := by
  obtain ⟨K,a,b,ab,descend⟩ := total
  intro Z f g same
  have coeq : a ≫ (p ≫ f) = b ≫ (p ≫ f) := by rw [← C.assoc,← C.assoc,ab]
  obtain ⟨s,_,unique⟩ := descend Z (p ≫ f) coeq
  exact (unique f rfl).trans (unique g same.symm).symm

/-- No choice of individual witnesses is needed. The universal property
    supplies exactly the map representing the single-valued relation. -/
theorem unique_descent {R I Y} (p : C.Hom R I) (q : C.Hom R Y)
    (total : RegularEpi C p) (single : SingleValued C p q) :
    ∃ f : C.Hom I Y, p ≫ f = q ∧ ∀ g, p ≫ g = q → g = f := by
  obtain ⟨_,a,b,ab,descend⟩ := total
  exact descend Y q (single a b ab)

theorem mono_regular_epi_invertible {R I} (p : C.Hom R I) (total : RegularEpi C p) (mono : Mono C p) :
    ∃ s : C.Hom I R, p ≫ s = C.ident R ∧ s ≫ p = C.ident I := by
  have single : SingleValued C p (C.ident R) := fun _ _ h => congrArg (fun a => a ≫ C.ident R) (mono _ _ h)
  obtain ⟨s,left,_⟩ := unique_descent C p (C.ident R) total single
  refine ⟨s,left,regular_epi_is_epi C total _ _ ?_⟩
  rw [← C.assoc,left,C.left_id,C.right_id]

/-- Joint monicity expresses that the span presents a subobject of I × Y.
    Unique descent then gives a graph isomorphism over I. -/
theorem graph_of_relation {R I Y} (p : C.Hom R I) (q : C.Hom R Y)
    (joint : ∀ {Z} (a b : C.Hom Z R), a ≫ p = b ≫ p → a ≫ q = b ≫ q → a = b)
    (total : RegularEpi C p) (single : SingleValued C p q) :
    ∃ s : C.Hom I R, p ≫ s = C.ident R ∧ s ≫ p = C.ident I ∧
      p ≫ (s ≫ q) = q ∧ ∀ g, p ≫ g = q → g = s ≫ q := by
  obtain ⟨s,left,right⟩ := mono_regular_epi_invertible C p total (fun a b h => joint a b h (single a b h))
  have square : p ≫ (s ≫ q) = q := by rw [← C.assoc,left,C.left_id]
  exact ⟨s,left,right,square,fun _ h => regular_epi_is_epi C total _ _ (h.trans square.symm)⟩

#print axioms unique_descent
#print axioms mono_regular_epi_invertible
#print axioms graph_of_relation

end Owe200.RelationalDescent
