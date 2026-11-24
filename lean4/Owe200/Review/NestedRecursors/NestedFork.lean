import NativeRuleReplay
import Owe200.ForkDependentProduct

namespace Owe200.NestedFork
open Owe200.ConstructorRules.Examples
open ForkPi (Ctx Ty Fam Body)

universe u v w z s
noncomputable section

variable {A B : Type u} {C D : Type w}

/-- The arguments common to the two native recursors, after their motives. -/
structure Methods {A B : Type u} (M : Thicket A B → Sort v) (N : List (Thicket A B) → Sort v) where
  leaf : ∀ a b, M (.leaf a b)
  grove : ∀ ts, N ts → M (.grove ts)
  nil : N []
  cons : ∀ h t, M h → N t → N (h :: t)

variable {M : Thicket A B → Sort v} {N : List (Thicket A B) → Sort v}

def tree (p : Methods M N) : (x : Thicket A B) → M x :=
  @Thicket.rec A B M N p.leaf p.grove p.nil p.cons

def forest (p : Methods M N) : (xs : List (Thicket A B)) → N xs :=
  @Thicket.rec_1 A B M N p.leaf p.grove p.nil p.cons

theorem tree_leaf (p : Methods M N) (a : A) (b : B) : tree p (.leaf a b) = p.leaf a b := rfl
theorem tree_grove (p : Methods M N) (ts) : tree p (.grove ts) = p.grove ts (forest p ts) := rfl
theorem forest_nil (p : Methods M N) : forest p [] = p.nil := rfl
theorem forest_cons (p : Methods M N) (h t) :
    forest p (h :: t) = p.cons h t (tree p h) (forest p t) := rfl

private def mapMethods (f : A → C) (g : B → D) :
    Methods (fun _ : Thicket A B => Thicket C D) (fun _ => List (Thicket C D)) where
  leaf a b := .leaf (f a) (g b)
  grove _ := .grove
  nil := []
  cons _ _ := List.cons

def mapTree (f : A → C) (g : B → D) := tree (mapMethods f g)
def mapForest (f : A → C) (g : B → D) := forest (mapMethods f g)

theorem mapForest_eq (f : A → C) (g : B → D) (ts) :
    mapForest f g ts = ts.map (mapTree f g) := by
  induction ts with
  | nil => rfl
  | cons h t ih => exact congrArg (List.cons (mapTree f g h)) ih

variable {P : Thicket C D → Sort z} {Q : List (Thicket C D) → Sort z}

/-- The four naturality squares for the minor premises along one arrow. -/
structure Compatible (f : A → C) (g : B → D) (p : Methods M N) (q : Methods P Q)
    (α : ∀ x, M x → P (mapTree f g x)) (β : ∀ xs, N xs → Q (mapForest f g xs)) : Prop where
  leaf : ∀ a b, α (.leaf a b) (p.leaf a b) = q.leaf (f a) (g b)
  grove : ∀ ts y, α (.grove ts) (p.grove ts y) = q.grove (mapForest f g ts) (β ts y)
  nil : β [] p.nil = q.nil
  cons : ∀ h t x y, β (h::t) (p.cons h t x y) = q.cons (mapTree f g h) (mapForest f g t) (α h x) (β t y)

/-- Simultaneous induction proves naturality for arbitrary data- or
    proof-valued motives. The cons branch uses both induction hypotheses. -/
theorem natural {f : A → C} {g : B → D} {p : Methods M N} {q : Methods P Q}
    {α : ∀ x, M x → P (mapTree f g x)} {β : ∀ xs, N xs → Q (mapForest f g xs)}
    (square : Compatible f g p q α β) :
    (∀ t, α t (tree p t) = tree q (mapTree f g t)) ∧
    (∀ ts, β ts (forest p ts) = forest q (mapForest f g ts)) := by
  let inductionMethods : Methods
      (fun t => α t (tree p t) = tree q (mapTree f g t))
      (fun ts => β ts (forest p ts) = forest q (mapForest f g ts)) := {
    leaf := square.leaf
    nil := square.nil
    grove := fun ts ih => (square.grove ts (forest p ts)).trans (congrArg (q.grove _) ih)
    cons := fun h t ih it => (square.cons h t (tree p h) (forest p t)).trans (by rw [ih,it]; rfl)
  }
  exact ⟨tree inductionMethods,forest inductionMethods⟩

variable {Γ : Ctx.{s}} (X Y : Ty.{s,u+1} Γ)

def treeTy : Ty Γ where
  root γ := Thicket (X.root γ) (Y.root γ)
  leaf i δ := Thicket (X.leaf i δ) (Y.leaf i δ)
  go i γ := mapTree (X.go i γ) (Y.go i γ)

def forestTy : Ty Γ where
  root γ := List (Thicket (X.root γ) (Y.root γ))
  leaf i δ := List (Thicket (X.leaf i δ) (Y.leaf i δ))
  go i γ := mapForest (X.go i γ) (Y.go i γ)

/-- Transporting both label restrictions along a context equality transports
    the tree and forest built from them. -/
private theorem transport_maps {I : Type z} (P Q : I → Type w) {i j : I} (p : i = j)
    (f : A → P i) (g : B → Q i) :
    (∀ t, ForkPi.shift (fun k => Thicket (P k) (Q k)) p (mapTree f g t) =
      mapTree (fun a => ForkPi.shift P p (f a)) (fun b => ForkPi.shift Q p (g b)) t) ∧
    (∀ ts, ForkPi.shift (fun k => List (Thicket (P k) (Q k))) p (mapForest f g ts) =
      mapForest (fun a => ForkPi.shift P p (f a)) (fun b => ForkPi.shift Q p (g b)) ts) := by
  cases p
  exact ⟨fun _ => rfl,fun _ => rfl⟩

/-- Formation commutes pointwise with every substitution of fork contexts;
    the context square need only commute propositionally. -/
theorem formation_substitution {Δ : Ctx.{z}} (σ : ForkPi.Sub Δ Γ) (i : Bool) (δ : Δ.root) :
    (∀ t, ((treeTy X Y).reindex σ).go i δ t =
      (treeTy (X.reindex σ) (Y.reindex σ)).go i δ t) ∧
    (∀ ts, ((forestTy X Y).reindex σ).go i δ ts =
      (forestTy (X.reindex σ) (Y.reindex σ)).go i δ ts) :=
  transport_maps (X.leaf i) (Y.leaf i) (σ.comm i δ) (X.go i (σ.root δ)) (Y.go i (σ.root δ))

variable {X Y} (F : Fam.{v,s,u+1} (treeTy X Y)) (G : Fam.{v,s,u+1} (forestTy X Y))

/-- At each leaf methods are defined on its whole fibres, including elements
    without a root preimage. The only coherence terms concern actual restrictions. -/
structure ForkMethods where
  root : ∀ γ, Methods (F.root γ) (G.root γ)
  leaf : ∀ i δ, Methods (F.leaf i δ) (G.leaf i δ)
  comm : ∀ i γ, Compatible (X.go i γ) (Y.go i γ) (root γ) (leaf i (Γ.go i γ)) (F.go i γ) (G.go i γ)

variable {F G}

def treeElim (p : ForkMethods F G) : Body F where
  root γ := tree (p.root γ)
  leaf i δ := tree (p.leaf i δ)
  comm i γ := (natural (p.comm i γ)).1

def forestElim (p : ForkMethods F G) : Body G where
  root γ := forest (p.root γ)
  leaf i δ := forest (p.leaf i δ)
  comm i γ := (natural (p.comm i γ)).2

/-- A leaf can gain a labelled tree, and a singleton forest containing it,
    even though the root already has the empty grove. -/
theorem gained_tree :
    (∀ t : Thicket Empty Unit, mapTree Empty.elim id t ≠ Thicket.leaf () ()) ∧
    (∀ ts : List (Thicket Empty Unit), mapForest Empty.elim id ts ≠ [Thicket.leaf () ()]) := by
  let excluded : Methods (fun t : Thicket Empty Unit => mapTree Empty.elim id t ≠ Thicket.leaf () ())
      (fun ts => mapForest Empty.elim id ts ≠ [Thicket.leaf () ()]) := {
    leaf := fun a => nomatch a
    grove := fun ts _ => by intro h; change Thicket.grove (mapForest Empty.elim id ts) = Thicket.leaf () () at h; cases h
    nil := by intro h; cases h
    cons := fun _ _ ih _ h => ih (List.cons.inj h).1
  }
  exact ⟨tree excluded,forest excluded⟩

#print axioms tree_leaf
#print axioms tree_grove
#print axioms forest_nil
#print axioms forest_cons
#print axioms mapForest_eq
#print axioms formation_substitution
#print axioms natural
#print axioms treeElim
#print axioms forestElim
#print axioms gained_tree

end
end Owe200.NestedFork
