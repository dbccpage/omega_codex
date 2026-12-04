import Owe200.IndexedW
import Owe200.ForkPiCodes

namespace Owe200.ForkIndexedW

open ForkPi ForkPi.Codes
universe u v w z

/-- The indices, shapes, positions and child indices of a small polynomial. -/
structure Signature where
  Index : Type u
  Shape : Index → Type u
  Pos : (i : Index) → Shape i → Type u
  next : (i : Index) → (s : Shape i) → Pos i s → Index

abbrev W (A : Signature) := IndexedW.Tree A.Index A.Shape A.Pos A.next

structure Restriction (A B : Signature.{u}) where
  index : A.Index → B.Index
  shape : (i : A.Index) → A.Shape i → B.Shape (index i)
  position : (i : A.Index) → (s : A.Shape i) → A.Pos i s → B.Pos (index i) (shape i s)
  square : ∀ i s p, index (A.next i s p) = B.next (index i) (shape i s) (position i s p)

structure Diagram where
  root : Signature.{u}
  leaf : Bool → Signature.{u}
  down : (b : Bool) → Restriction root (leaf b)

variable {F : Diagram.{u}}

abbrev Boundary (F : Diagram) (i : F.root.Index) :=
  (b : Bool) → W (F.leaf b) ((F.down b).index i)

abbrev Future (F : Diagram) (i : F.root.Index) (s : F.root.Shape i) :=
  (b : Bool) → (q : (F.leaf b).Pos ((F.down b).index i) ((F.down b).shape i s)) →
    W (F.leaf b) ((F.leaf b).next _ _ q)

def moveTree {B : Signature} {i j : B.Index} (h : i = j) (t : W B i) : W B j :=
  h ▸ t

def childBoundary {i s} (k : Future F i s) (p : F.root.Pos i s) :
    Boundary F (F.root.next i s p) :=
  fun b => moveTree ((F.down b).square i s p).symm (k b ((F.down b).position i s p))

def nodeBoundary {i s} (k : Future F i s) : Boundary F i :=
  fun b => .sup ((F.down b).index i) ((F.down b).shape i s) (k b)

/-- A root tree lies over specified leaf trees. At a root position its
    recursive subtree has exactly the restrictions chosen for that position. -/
inductive RootTree (F : Diagram.{u}) : (i : F.root.Index) → Boundary F i → Type u where
  | sup (i : F.root.Index) (s : F.root.Shape i) (k : Future F i s)
      (r : (p : F.root.Pos i s) → RootTree F (F.root.next i s p) (childBoundary k p)) :
      RootTree F i (nodeBoundary k)

abbrev Root (F : Diagram) (i : F.root.Index) := (t : Boundary F i) × RootTree F i t

def indexCtx (F : Diagram) : Ctx where
  root := F.root.Index
  leaf b := (F.leaf b).Index
  go b := (F.down b).index

def fiber (F : Diagram) : Ty (indexCtx F) where
  root := Root F
  leaf b := W (F.leaf b)
  go b _ t := t.1 b

/-- Natural constructor arguments as root children and all future children. -/
structure Children (F : Diagram) (i : F.root.Index) (s : F.root.Shape i) where
  future : Future F i s
  here : (p : F.root.Pos i s) → Root F (F.root.next i s p)
  square : ∀ p, (here p).1 = childBoundary future p

/-- Transport the root child's witness along its commuting square. -/
def Children.align {i s} (k : Children F i s) (p : F.root.Pos i s) :
    RootTree F (F.root.next i s p) (childBoundary k.future p) :=
  k.square p ▸ (k.here p).2

def fromAligned {i s} (k : Future F i s)
    (r : (p : F.root.Pos i s) → RootTree F _ (childBoundary k p)) : Children F i s :=
  ⟨k, fun p => ⟨_, r p⟩, fun _ => rfl⟩

private theorem pair_cast {A : Type u} {B : A → Type v} {a b : A} (h : a = b) (x : B a) :
    (⟨b, h ▸ x⟩ : Sigma B) = ⟨a, x⟩ := by cases h; rfl

theorem recover_children {i s} (k : Children F i s) : fromAligned k.future k.align = k := by
  cases k with
  | mk future here square =>
    have h : (fun p => (⟨childBoundary future p, square p ▸ (here p).2⟩ :
        Root F _)) = here := funext fun p => pair_cast (square p) (here p).2
    change Children.mk future _ _ = Children.mk future here square
    congr 1

theorem align_children {i s} (k : Future F i s)
    (r : (p : F.root.Pos i s) → RootTree F _ (childBoundary k p)) :
    (fromAligned k r).align = r := rfl

def rootSup {i s} (k : Children F i s) : Root F i :=
  ⟨nodeBoundary k.future, .sup i s k.future k.align⟩

theorem constructor_restrict {i s} (k : Children F i s) (b : Bool) :
    (fiber F).go b i (rootSup k) =
      .sup ((F.down b).index i) ((F.down b).shape i s) (k.future b) := rfl

/-- A signature and index can both vary over an external context. -/
def indexedSignatures : Ctx.{u+1} where
  root := (F : Diagram.{u}) × F.root.Index
  leaf _ := (S : Signature.{u}) × S.Index
  go b x := ⟨x.1.leaf b, (x.1.down b).index x.2⟩

def treeUniverse : Code.{u+1,u} indexedSignatures where
  root x := ⟨Root x.1 x.2, fun b => W (x.1.leaf b) ((x.1.down b).index x.2), fun b t => t.1 b⟩
  leaf _ x := W x.1 x.2
  comm _ _ := rfl

def formation {Γ : Ctx.{v}} (input : Sub Γ indexedSignatures.{u}) : Code.{v,u} Γ :=
  comp input treeUniverse

theorem formation_substitution {Γ : Ctx.{v}} {Δ : Ctx.{w}}
    (input : Sub Γ indexedSignatures.{u}) (σ : Sub Δ Γ) :
    formation (comp σ input) = comp σ (formation input) := rfl

#print axioms recover_children
#print axioms align_children
#print axioms constructor_restrict
#print axioms formation_substitution

end Owe200.ForkIndexedW
