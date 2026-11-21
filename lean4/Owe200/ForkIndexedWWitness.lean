import Owe200.ForkIndexedWElimination

namespace Owe200.ForkIndexedW

/-- The ordinary tree at the root signature discards positions present only at
    later stages. This map records precisely what that pointwise construction sees. -/
noncomputable def forgetFuture {F : Diagram} {i : F.root.Index} (t : Root F i) : W F.root i :=
  RootTree.rec (motive := fun i _ _ => W F.root i)
    (fun i s _ _ ih => .sup i s ih) t.2

namespace LeafOnly

inductive Label where | branch | tip (value : Bool)

def rootSignature : Signature where
  Index := Bool
  Shape _ := Unit
  Pos _ _ := Empty
  next i _ _ := !i

def leafSignature : Signature where
  Index := Bool
  Shape _ := Label
  Pos _ s := match s with | .branch => Unit | .tip _ => Empty
  next i _ _ := !i

def diagram : Diagram where
  root := rootSignature
  leaf _ := leafSignature
  down _ := {
    index := id
    shape := fun _ _ => .branch
    position := fun _ _ p => nomatch p
    square := fun _ _ p => nomatch p }

/-- A child visible only at a leaf has the opposite index to its parent. -/
def children (i : Bool) (signal : Bool → Bool) : Future diagram i () :=
  fun l _ => .sup (!i) (.tip (signal l)) (fun p => nomatch p)

def sample (i : Bool) (signal : Bool → Bool) : Root diagram i :=
  rootSup (fromAligned (children i signal) (fun p => nomatch p))

def readMotive : Motive diagram where
  leaf _ _ _ := Bool
  root _ _ := Bool → Bool
  go l _ _ value := value l

def branch : Branch readMotive where
  leaf _ _ s _ ih := match s with
    | .branch => ih ()
    | .tip value => value
  root _ _ _ _ _ future _ l := future l ()
  comm _ _ _ _ _ _ _ _ := rfl

theorem read_signal (i : Bool) (signal : Bool → Bool) (l : Bool) :
    rootElim branch (sample i signal) l = signal l := rfl

theorem same_pointwise_tree (i : Bool) (a b : Bool → Bool) :
    forgetFuture (sample i a) = forgetFuture (sample i b) := by
  apply congrArg (@IndexedW.Tree.sup rootSignature.Index rootSignature.Shape
    rootSignature.Pos rootSignature.next i ())
  funext p
  exact nomatch p

/-- No observer on the pointwise tree can give this dependent fold's
    value at a chosen leaf for every root term. -/
theorem no_pointwise_fold (i l : Bool) :
    ¬ ∃ g : W rootSignature i → Bool, ∀ t : Root diagram i, g (forgetFuture t) = rootElim branch t l := by
  rintro ⟨g, h⟩
  have clash := (h (sample i (fun _ => false))).symm.trans
    ((congrArg g (same_pointwise_tree i (fun _ => false) (fun _ => true))).trans
      (h (sample i (fun _ => true))))
  exact Bool.noConfusion (show false = true from clash)

#print axioms read_signal
#print axioms same_pointwise_tree
#print axioms no_pointwise_fold

end LeafOnly
end Owe200.ForkIndexedW
