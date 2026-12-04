import Owe200.ForkQuotient

namespace Owe200.ForkConversion

universe u v w u' w'

/-- The object-language judgment. The body uses kernel quotient computation
    in type position, without an explicit cast. -/
def kernelConversion {X : Sort u} {R : X → X → Prop} (P : X → Sort v)
    (respects : ∀ x y, R x y → P x = P y) (a : X) (t : P a) :
    Quot.lift P respects (Quot.mk R a) := t

/-- A code at the root of the split small-set universe. Restriction to a leaf
    selects its type; decoding the element action uses the corresponding map. -/
structure RootCode where
  root : Type u
  left : Type u
  right : Type u
  toLeft : root → left
  toRight : root → right

/-- A proposition at the root records the upward-closed truth set above it. -/
structure RootProp where
  root : Prop
  left : Prop
  right : Prop
  toLeft : root → left
  toRight : root → right

/-- Forcing of the biconditional at the root checks every future world. -/
theorem rootPropext (P Q : RootProp)
    (hr : P.root ↔ Q.root) (hl : P.left ↔ Q.left) (hh : P.right ↔ Q.right) : P = Q := by
  obtain ⟨p, l, r, _, _⟩ := P
  obtain ⟨q, m, n, _, _⟩ := Q
  cases propext hr
  cases propext hl
  cases propext hh
  rfl

theorem rootTruthAloneInsufficient :
    ∃ P Q : RootProp, (P.root ↔ Q.root) ∧ P ≠ Q := by
  let P : RootProp := ⟨False, True, False, False.elim, id⟩
  let Q : RootProp := ⟨False, False, False, id, id⟩
  refine ⟨P, Q, Iff.rfl, ?_⟩
  intro eq
  exact cast (congrArg RootProp.left eq) True.intro

/-- At a constructor, any value of the packet's lift graph equals the branch
    code. That equality transports an element of the decoded type. -/
def modelConversion {X : Type u} {K : Type v} {R : X → X → Prop}
    (El : K → Sort w) (f : X → K) (respects : ∀ x y, R x y → f x = f y)
    (a : X) (k : K) (entry : ForkQuotient.Lift f (ForkQuotient.ClassOf R a) k)
    (t : El (f a)) : El k :=
  cast (congrArg El ((ForkQuotient.compute f respects a k).mp entry)) t

theorem modelConversion_beta {X : Type u} {K : Type v} {R : X → X → Prop}
    (El : K → Sort w) (f : X → K) (h : ∀ x y, R x y → f x = f y)
    (a : X) (t : El (f a)) :
    modelConversion El f h a (f a) ⟨a, .refl a, rfl⟩ t = t := rfl

/-- Constructor conversion in a context with varying carriers and code families. -/
def conversionAt {Γ : Type u'} {X : Γ → Type u} {K : Γ → Type v}
    {R : (γ : Γ) → X γ → X γ → Prop} (El : (γ : Γ) → K γ → Sort w)
    (f : (γ : Γ) → X γ → K γ) (h : ∀ γ x y, R γ x y → f γ x = f γ y) (γ : Γ) :=
  modelConversion (El γ) (f γ) (h γ)

theorem modelConversion_substitution {Γ : Type u'} {Δ : Type w'} {X : Γ → Type u}
    {K : Γ → Type v} {R : (γ : Γ) → X γ → X γ → Prop} (σ : Δ → Γ)
    (El : (γ : Γ) → K γ → Sort w) (f : (γ : Γ) → X γ → K γ)
    (h : ∀ γ x y, R γ x y → f γ x = f γ y) (δ : Δ) :
    conversionAt (R := fun d => R (σ d)) (fun d => El (σ d))
      (fun d => f (σ d)) (fun d => h (σ d)) δ =
      conversionAt El f h (σ δ) := rfl

/-- Sort 0 has canonical proof fibers. Quotienting a subterminal fiber leaves
    its truth set unchanged, even if its generating relation is empty. -/
def propQuot (p : Prop) (_ : p → p → Prop) : Prop := p

theorem propQuot_sound {p : Prop} (r : p → p → Prop) (a b : p) (_ : r a b) :
    (show propQuot p r from a) = b := rfl

def propQuot_lift {p : Prop} (r : p → p → Prop) {Y : Sort w} (f : p → Y) :
    propQuot p r → Y := f

theorem propQuot_beta {p : Prop} (r : p → p → Prop) {Y : Sort w} (f : p → Y) (a : p) :
    propQuot_lift r f a = f a := rfl

/-- Transport of elements commutes with a map of decoded families.
    Instantiate e with the code equality supplied by the quotient graph. -/
theorem decode_natural {K : Type v} {L : Type u'} (F : K → L)
    (El : K → Sort w) (El' : L → Sort w')
    (push : (k : K) → El k → El' (F k)) {a b : K} (e : a = b) (t : El a) :
    push b (cast (congrArg El e) t) =
      cast (congrArg El' (congrArg F e)) (push a t) := by
  cases e
  rfl

#print axioms kernelConversion
#print axioms rootPropext
#print axioms rootTruthAloneInsufficient
#print axioms modelConversion
#print axioms modelConversion_beta
#print axioms modelConversion_substitution
#print axioms propQuot_sound
#print axioms propQuot_lift
#print axioms propQuot_beta
#print axioms decode_natural

end Owe200.ForkConversion
