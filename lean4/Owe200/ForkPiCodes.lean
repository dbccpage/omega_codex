import Owe200.ForkDependentProduct
import Owe200.ForkQuotientConversion

/- A split universe of local set diagrams on the fork. Restriction of a root
   code is its *actual* chosen leaf type, even for arrows that add arguments. -/
namespace Owe200.ForkPi.Codes
universe u v w s t

def universeCode : Ctx.{v+1} where
  root := Ctx.{v}
  leaf _ := Type v
  go i D := D.leaf i

abbrev Code (Γ : Ctx.{u}) := Sub Γ universeCode.{v}

def comp {Θ : Ctx.{t}} {Δ : Ctx.{s}} {Γ : Ctx.{u}} (τ : Sub Θ Δ) (σ : Sub Δ Γ) : Sub Θ Γ where
  root θ := σ.root (τ.root θ)
  leaf i e := σ.leaf i (τ.leaf i e)
  comm i θ := (σ.comm i (τ.root θ)).trans (congrArg (σ.leaf i) (τ.comm i θ))

def decode {Γ : Ctx.{u}} (A : Code.{u,v} Γ) : Ty.{u,v+1} Γ where
  root γ := (A.root γ).root
  leaf := A.leaf
  go i γ a := cast (A.comm i γ) ((A.root γ).go i a)

/- The small domain and codomain may be at different levels, both contributing
    to the size of the set of telescope codes. -/
set_option linter.checkUnivs false in
abbrev LeafTelescope := (X : Type v) × (X → Type w)

/-- B over A is one local displayed family per root environment and one
    ordinary dependent family per leaf environment. Its restrictions agree
    as pairs of a leaf type and a family on that type. -/
structure Displayed {Γ : Ctx.{u}} (A : Code.{u,v} Γ) where
  root : (γ : Γ.root) → Ty.{v,w+1} (A.root γ)
  leaf : (i : Bool) → (e : Γ.leaf i) → A.leaf i e → Type w
  comm : ∀ i γ, (⟨(A.root γ).leaf i, (root γ).leaf i⟩ : LeafTelescope.{v,w}) =
    ⟨A.leaf i (Γ.go i γ), leaf i (Γ.go i γ)⟩

/-- A transported input and its output respect equality of whole leaf telescopes. -/
private def moveOutput {p q : LeafTelescope.{v,w}} (h : p = q) {x : p.1}
    (y : p.2 x) : q.2 (cast (congrArg Sigma.fst h) x) := by cases h; exact y

def decodeDisplayed {Γ : Ctx.{u}} {A : Code.{u,v} Γ} (B : Displayed.{u,v,w} A) :
    Fam (decode A) where
  root γ := (B.root γ).root
  leaf := B.leaf
  go i γ a b := moveOutput (B.comm i γ) ((B.root γ).go i a b)

def Displayed.reindex {Γ : Ctx.{u}} {Δ : Ctx.{s}} {A : Code.{u,v} Γ}
    (σ : Sub Δ Γ) (B : Displayed.{u,v,w} A) : Displayed (comp σ A) where
  root δ := B.root (σ.root δ)
  leaf i e := B.leaf i (σ.leaf i e)
  comm i δ := (B.comm i (σ.root δ)).trans
    (congrArg (fun e => (⟨A.leaf i e, B.leaf i e⟩ : LeafTelescope)) (σ.comm i δ))

def leafPi (t : LeafTelescope.{v,w}) := (a : t.1) → t.2 a

def rootPi (D : Ctx.{v}) (E : Ty.{v,w+1} D) : Ctx.{max v w} where
  root := Tm E
  leaf i := leafPi ⟨D.leaf i, E.leaf i⟩
  go i f := f.leaf i

theorem restrict_rootPi (D : Ctx.{v}) (E : Ty.{v,w+1} D) (i : Bool) :
    universeCode.go i (rootPi D E) = leafPi ⟨D.leaf i, E.leaf i⟩ := rfl

/-- Product formation is an operation on the actual codes themselves. -/
def product {Γ : Ctx.{u}} (A : Code.{u,v} Γ) (B : Displayed.{u,v,w} A) :
    Code.{u,max v w} Γ where
  root γ := rootPi (A.root γ) (B.root γ)
  leaf i e := leafPi ⟨A.leaf i e, B.leaf i e⟩
  comm i γ := congrArg leafPi (B.comm i γ)

theorem product_substitution {Γ : Ctx.{u}} {Δ : Ctx.{s}} (σ : Sub Δ Γ)
    (A : Code.{u,v} Γ) (B : Displayed.{u,v,w} A) :
    comp σ (product A B) = product (comp σ A) (B.reindex σ) := rfl

/-- Decoding equal code assignments preserves strict product substitution. -/
theorem decode_product_substitution {Γ : Ctx.{u}} {Δ : Ctx.{s}} (σ : Sub Δ Γ)
    (A : Code.{u,v} Γ) (B : Displayed.{u,v,w} A) :
    decode (comp σ (product A B)) = decode (product (comp σ A) (B.reindex σ)) := rfl

private theorem shift_cast {I : Type u} (T : I → Type v) {i j : I} (h : i = j)
    {X : Type v} (e : X = T i) (x : X) :
    cast (e.trans (congrArg T h)) x = shift T h (cast e x) := by cases h; rfl

/-- Reindexing a decoded type by the previous CwF operation gives the same
    displayed type as decoding the precomposed assignment. -/
theorem decode_reindex {Γ : Ctx.{u}} {Δ : Ctx.{s}} (σ : Sub Δ Γ) (A : Code.{u,v} Γ) :
    decode (comp σ A) = (decode A).reindex σ := by
  have h : (decode (comp σ A)).go = ((decode A).reindex σ).go := by
    funext i δ a
    exact shift_cast (A.leaf i) (σ.comm i δ) (A.comm i (σ.root δ)) _
  exact congrArg (Ty.mk (fun δ => (A.root (σ.root δ)).root)
                         (fun i e => A.leaf i (σ.leaf i e))) h

/-- Every earlier split displayed type supplies a code, including its two leaf fibers. -/
def encode {Γ : Ctx.{u}} (A : Ty.{u,v+1} Γ) : Code.{u,v} Γ where
  root γ := ⟨A.root γ, fun i => A.leaf i (Γ.go i γ), fun i => A.go i γ⟩
  leaf := A.leaf
  comm _ _ := rfl

theorem decode_encode {Γ : Ctx.{u}} (A : Ty.{u,v+1} Γ) : decode (encode A) = A := rfl

def encodeDisplayed {Γ : Ctx.{u}} {A : Ty.{u,v+1} Γ} (B : Fam.{w+1,u,v+1} A) :
    Displayed (encode A) where
  root γ := ⟨B.root γ, fun i => B.leaf i (Γ.go i γ), fun i => B.go i γ⟩
  leaf := B.leaf
  comm _ _ := rfl

theorem decodeDisplayed_encode {Γ : Ctx.{u}} {A : Ty.{u,v+1} Γ} (B : Fam.{w+1,u,v+1} A) :
    decodeDisplayed (encodeDisplayed B) = B := rfl

section
variable {Γ : Ctx.{u}} {A : Ty.{u,v+1} Γ} (B : Fam.{w+1,u,v+1} A)
local notation "Πcode" => product (encode A) (encodeDisplayed B)

/-- Root terms of the decoded code and the compatible triples used for λ/β/η
    have the same three functions and the same coherence equations. -/
def asTriple (γ : Γ.root) (f : (decode Πcode).root γ) : RootFn B γ :=
  ⟨f.root, f.leaf, f.comm⟩

def fromTriple (γ : Γ.root) (f : RootFn B γ) : (decode Πcode).root γ :=
  ⟨f.here, f.future, f.comm⟩

theorem as_from (γ : Γ.root) (f : RootFn B γ) : asTriple B γ (fromTriple B γ f) = f := rfl
theorem from_as (γ : Γ.root) (f : (decode Πcode).root γ) :
    fromTriple B γ (asTriple B γ f) = f := rfl

theorem restriction_asTriple (γ : Γ.root) (i : Bool) (f : (decode Πcode).root γ) :
    (decode Πcode).go i γ f = (piTy B).go i γ (asTriple B γ f) := rfl
end

/-- The code of an impredicative product records its truth at every future world. -/
def allRootCode {Γ : Ctx.{u}} {A : Ty.{u,v+1} Γ} (P : Fam.{0,u,v+1} A)
    (γ : Γ.root) : Owe200.ForkConversion.RootProp :=
  ⟨(All P).root γ, (All P).leaf false (Γ.go false γ), (All P).leaf true (Γ.go true γ),
   (All P).go false γ, (All P).go true γ⟩

theorem allRootCode_substitution {Γ : Ctx.{u}} {Δ : Ctx.{s}} {A : Ty.{u,v+1} Γ}
    (σ : Sub Δ Γ) (P : Fam.{0,u,v+1} A) (δ : Δ.root) :
    allRootCode P (σ.root δ) = allRootCode (P.reindex σ) δ := by
  apply Owe200.ForkConversion.rootPropext
  · exact all_substitution σ P δ
  · exact Iff.of_eq (congrArg ((All P).leaf false) (σ.comm false δ))
  · exact Iff.of_eq (congrArg ((All P).leaf true) (σ.comm true δ))

#print axioms allRootCode_substitution
#print axioms restrict_rootPi
#print axioms product_substitution
#print axioms decode_product_substitution
#print axioms decode_reindex
#print axioms decodeDisplayed
#print axioms decodeDisplayed_encode
#print axioms decode_encode
#print axioms as_from
#print axioms from_as
#print axioms restriction_asTriple
end Owe200.ForkPi.Codes
