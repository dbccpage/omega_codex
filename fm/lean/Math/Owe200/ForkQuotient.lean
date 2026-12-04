import Init

/- External calculation for the two nonidentity arrows of the fork.
   Classes and lifts are predicates and functional graphs in the metatheory.
   No quotient eliminator or choice of representatives is used here. -/
namespace ForkQuotient

universe u v w s

inductive Closure {X : Type u} (R : X → X → Prop) : X → X → Prop where
  | gen {a b} : R a b → Closure R a b
  | refl (a) : Closure R a a
  | symm {a b} : Closure R a b → Closure R b a
  | trans {a b c} : Closure R a b → Closure R b c → Closure R a c

theorem closure_map {X : Type u} {Z : Type v} {R : X → X → Prop} {S : Z → Z → Prop}
    (h : X → Z) (pres : ∀ a b, R a b → S (h a) (h b))
    {a b} (p : Closure R a b) : Closure S (h a) (h b) := by
  induction p with
  | gen r => exact .gen (pres _ _ r)
  | refl _ => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih jh => exact .trans ih jh

def ClassOf {X : Type u} (R : X → X → Prop) (a : X) : X → Prop := Closure R a

def IsClass {X : Type u} (R : X → X → Prop) (C : X → Prop) : Prop :=
  ∃ a, ∀ x, C x ↔ ClassOf R a x

theorem sound {X : Type u} {R : X → X → Prop} {a b} (p : R a b) (x : X) :
    ClassOf R a x ↔ ClassOf R b x :=
  ⟨fun q => .trans (.symm (.gen p)) q, fun q => .trans (.gen p) q⟩

def Lift {X : Type u} {Y : Type v} (f : X → Y) (C : X → Prop) (y : Y) : Prop :=
  ∃ x, C x ∧ f x = y

theorem compute {X : Type u} {Y : Type v} {R : X → X → Prop}
    (f : X → Y) (inv : ∀ a b, R a b → f a = f b) (a : X) (y : Y) :
    Lift f (ClassOf R a) y ↔ f a = y := by
  have respects {b c} (p : Closure R b c) : f b = f c := by
    induction p with
    | gen r => exact inv _ _ r
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih jh => exact ih.trans jh
  exact ⟨fun ⟨_, hc, eq⟩ => (respects hc).trans eq, fun eq => ⟨a, .refl a, eq⟩⟩

theorem lift_total_unique {X : Type u} {Y : Type v} {R : X → X → Prop}
    (f : X → Y) (inv : ∀ a b, R a b → f a = f b) {C : X → Prop} (c : IsClass R C) :
    ∃ y, Lift f C y ∧ ∀ z, Lift f C z → z = y := by
  obtain ⟨a, h⟩ := c
  refine ⟨f a, ⟨a, (h a).2 (.refl a), rfl⟩, ?_⟩
  intro z hz
  obtain ⟨b, hb, eq⟩ := hz
  exact ((compute f inv a z).1 ⟨b, (h b).1 hb, eq⟩).symm

-- Prop-valued elimination over represented classes. Extensionality is
-- required of the motive on class predicates representing the same set.
theorem ind_prop {X : Type u} (R : X → X → Prop) (P : (X → Prop) → Prop)
    (ext : ∀ C D, (∀ x, C x ↔ D x) → P C → P D)
    (onCtor : ∀ x, P (ClassOf R x)) {C : X → Prop} (c : IsClass R C) : P C := by
  obtain ⟨a, ha⟩ := c
  exact ext _ C (fun x => (ha x).symm) (onCtor a)

-- The image class is saturated under the target equivalence closure.
def Along {X : Type u} {Z : Type v} (S : Z → Z → Prop) (h : X → Z)
    (C : X → Prop) (z : Z) : Prop := ∃ x, C x ∧ Closure S (h x) z

theorem along_class {X : Type u} {Z : Type v} {R : X → X → Prop} {S : Z → Z → Prop}
    (h : X → Z) (pres : ∀ a b, R a b → S (h a) (h b))
    (a : X) (z : Z) : Along S h (ClassOf R a) z ↔ ClassOf S (h a) z :=
  ⟨fun ⟨_, p, q⟩ => .trans (closure_map h pres p) q,
   fun q => ⟨a, .refl a, q⟩⟩

theorem natural {X : Type u} {Z : Type v} {Y : Type w} {V : Type s}
    {S : Z → Z → Prop} (h : X → Z) (k : Y → V) (f : X → Y) (g : Z → V)
    (inv : ∀ a b, S a b → g a = g b) (square : ∀ x, k (f x) = g (h x))
    (C : X → Prop) (v' : V) :
    Lift g (Along S h C) v' ↔ ∃ y, Lift f C y ∧ k y = v' := by
  constructor
  · rintro ⟨z, ⟨x, hx, rel⟩, eq⟩
    exact ⟨f x, ⟨x, hx, rfl⟩, (square x).trans ((compute g inv (h x) v').1 ⟨z, rel, eq⟩)⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, eq⟩
    exact ⟨h x, ⟨x, hx, .refl _⟩, (square x).symm.trans eq⟩

-- Split substitution is precomposition on indexed families.
def atContext {Γ : Type u} {X : Γ → Type v} {Y : Γ → Type w}
    (f : ∀ γ, X γ → Y γ) (γ : Γ) := Lift (f γ)

theorem lift_substitution {Γ : Type u} {Δ : Type s} {X : Γ → Type v} {Y : Γ → Type w}
    (σ : Δ → Γ) (f : ∀ γ, X γ → Y γ) (δ : Δ) :
    atContext (fun d => f (σ d)) δ = atContext f (σ δ) := rfl

-- On an arrow the two indices agree by the naturality of the context map.
-- Transport the entire class predicate to the target fibre along that equality.
theorem along_substitution {X : Type u} {Γ : Type v} {Z : Γ → Type w}
    (S : ∀ i, Z i → Z i → Prop) {i j : Γ} (commutes : i = j)
    (h : X → Z i) (C : X → Prop) :
    Along (S j) (fun x => commutes ▸ h x) C =
      (commutes ▸ Along (S i) h C : Z j → Prop) := by
  cases commutes
  rfl

-- The constant Boolean diagram sends the root bit unchanged to both leaves.
theorem no_left_only_classifier (root left right : Bool)
    (l : root = left) (r : root = right) (atLeft : left = true) (atRight : right = false) :
    False := Bool.noConfusion ((l.trans atLeft).symm.trans (r.trans atRight))

end ForkQuotient

#print axioms ForkQuotient.closure_map
#print axioms ForkQuotient.sound
#print axioms ForkQuotient.compute
#print axioms ForkQuotient.lift_total_unique
#print axioms ForkQuotient.ind_prop
#print axioms ForkQuotient.along_class
#print axioms ForkQuotient.natural
#print axioms ForkQuotient.lift_substitution
#print axioms ForkQuotient.along_substitution
#print axioms ForkQuotient.no_left_only_classifier
