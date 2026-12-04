import Owe200.ForkIndexedW

namespace Owe200.ForkIndexedW

open ForkPi ForkPi.Codes
universe u v w z

abbrev LeafMotive (S : Signature.{u}) := (i : S.Index) → W S i → Sort v

structure Motive (F : Diagram.{u}) where
  leaf : (b : Bool) → LeafMotive.{u,v} (F.leaf b)
  root : (i : F.root.Index) → Root F i → Sort v
  go : (b : Bool) → (i : F.root.Index) → (t : Root F i) →
    root i t → leaf b ((F.down b).index i) (t.1 b)

variable {F : Diagram.{u}} {M : Motive.{u,v} F}

abbrev LeafBranch {S : Signature.{u}} (C : LeafMotive.{u,v} S) :=
  (i : S.Index) → (s : S.Shape i) → (k : (p : S.Pos i s) → W S (S.next i s p)) →
    ((p : S.Pos i s) → C (S.next i s p) (k p)) → C i (.sup i s k)

noncomputable def leafElim {S : Signature.{u}} {C : LeafMotive.{u,v} S} (branch : LeafBranch C)
    {i : S.Index} (t : W S i) : C i t :=
  IndexedW.Tree.rec (motive := C) branch t

theorem leaf_beta {S : Signature.{u}} {C : LeafMotive.{u,v} S} (branch : LeafBranch C)
    (i : S.Index) (s : S.Shape i) (k : (p : S.Pos i s) → W S (S.next i s p)) :
    leafElim branch (.sup i s k) = branch i s k (fun p => leafElim branch (k p)) := rfl

def moveOutput {S : Signature.{u}} (C : LeafMotive.{u,v} S) {i j : S.Index}
    (h : i = j) {t : W S i} (x : C i t) : C j (moveTree h t) := by cases h; exact x

private theorem move_elim {S : Signature.{u}} {C : LeafMotive.{u,v} S} (branch : LeafBranch C)
    {i j : S.Index} (h : i = j) (t : W S i) :
    leafElim branch (moveTree h t) = moveOutput C h (leafElim branch t) := by cases h; rfl

abbrev Aligned {i s} (k : Future F i s) :=
  (p : F.root.Pos i s) → RootTree F (F.root.next i s p) (childBoundary k p)

abbrev FutureIH (M : Motive.{u,v} F) {i s} (k : Future F i s) :=
  (b : Bool) → (q : (F.leaf b).Pos ((F.down b).index i) ((F.down b).shape i s)) →
    M.leaf b ((F.leaf b).next _ _ q) (k b q)

abbrev HereIH (M : Motive.{u,v} F) {i s} (k : Future F i s) (r : Aligned k) :=
  (p : F.root.Pos i s) → M.root (F.root.next i s p) ⟨_, r p⟩

def CompatibleIH {i s} {k : Future F i s} {r : Aligned k}
    (h : HereIH M k r) (f : FutureIH M k) : Prop :=
  ∀ b p, M.go b _ ⟨_, r p⟩ (h p) =
    moveOutput (M.leaf b) ((F.down b).square i s p).symm (f b ((F.down b).position i s p))

/-- The minor premise acts on the full recursive function, including its
    future part. The minor's output commutes with each restriction. -/
structure Branch (M : Motive.{u,v} F) where
  leaf : (b : Bool) → LeafBranch (M.leaf b)
  root : (i : F.root.Index) → (s : F.root.Shape i) → (k : Future F i s) → (r : Aligned k) →
    (h : HereIH M k r) → (f : FutureIH M k) → CompatibleIH h f →
      M.root i ⟨_, .sup i s k r⟩
  comm : ∀ i s k r h f ok b, M.go b i ⟨_, .sup i s k r⟩ (root i s k r h f ok) =
    leaf b ((F.down b).index i) ((F.down b).shape i s) (k b) (f b)

private noncomputable def futureElim (b : Branch M) {i s} (k : Future F i s) : FutureIH M k :=
  fun l p => leafElim (b.leaf l) (k l p)

private def Result (b : Branch M) {i t} (r : RootTree F i t) :=
  {x : M.root i ⟨t, r⟩ // ∀ l, M.go l i ⟨t, r⟩ x = leafElim (b.leaf l) (t l)}

/-- Each recursive root result comes with the naturality square for its two
    leaf evaluations. The square for the node follows from the minor premise. -/
private noncomputable def evaluate (b : Branch M) {i t} (r : RootTree F i t) : Result b r :=
  RootTree.rec (motive := fun _ _ r => Result b r) (fun i s k r ih => by
    let h : HereIH M k r := fun p => (ih p).val
    let f := futureElim b k
    have ok : CompatibleIH h f := fun l p =>
      ((ih p).property l).trans (move_elim (b.leaf l) ((F.down l).square i s p).symm _)
    exact ⟨b.root i s k r h f ok, fun l => b.comm i s k r h f ok l⟩) r

noncomputable def rootElim (b : Branch M) {i} (t : Root F i) : M.root i t := (evaluate b t.2).val

theorem elim_restrict (b : Branch M) {i} (t : Root F i) (l : Bool) :
    M.go l i t (rootElim b t) = leafElim (b.leaf l) (t.1 l) := (evaluate b t.2).property l

theorem hypotheses_restrict (b : Branch M) {i s} (k : Future F i s) (r : Aligned k) :
    CompatibleIH (M := M) (fun p => rootElim b ⟨_, r p⟩)
      (fun l q => leafElim (b.leaf l) (k l q)) := fun l p =>
  (elim_restrict b ⟨_, r p⟩ l).trans (move_elim (b.leaf l) ((F.down l).square i s p).symm _)

theorem root_beta (b : Branch M) (i : F.root.Index) (s : F.root.Shape i) (k : Future F i s)
    (r : Aligned k) : rootElim b ⟨_, .sup i s k r⟩ =
      b.root i s k r (fun p => rootElim b ⟨_, r p⟩) (fun l q => leafElim (b.leaf l) (k l q))
        (hypotheses_restrict b k r) := rfl

theorem constructor_beta (b : Branch M) (i : F.root.Index) (s : F.root.Shape i)
    (kids : Children F i s) : rootElim b (rootSup kids) =
      b.root i s kids.future kids.align (fun p => rootElim b ⟨_, kids.align p⟩)
        (fun l q => leafElim (b.leaf l) (kids.future l q))
        (hypotheses_restrict b kids.future kids.align) := rfl

/-- A dependent fold is determined at leaves by its constructor equation. -/
theorem leaf_unique {S : Signature.{u}} {C : LeafMotive.{u,v} S} (b : LeafBranch C)
    (g : (i : S.Index) → (t : W S i) → C i t)
    (step : ∀ i s k, g i (.sup i s k) = b i s k (fun p => g _ (k p))) {i} (t : W S i) :
    g i t = leafElim b t := by
  induction t with
  | sup i s k ih => exact (step i s k).trans (congrArg (b i s k) (funext ih))

private theorem compatible_of_natural (b : Branch M) (g : (i : F.root.Index) → (t : Root F i) → M.root i t)
    (h : ∀ l i t, M.go l i t (g i t) = leafElim (b.leaf l) (t.1 l)) {i s} (k : Future F i s)
    (r : Aligned k) : CompatibleIH (M := M) (fun p => g _ ⟨_, r p⟩) (futureElim b k) :=
  fun l p => (h l _ _).trans (move_elim (b.leaf l) ((F.down l).square i s p).symm _)

/-- After the leaf folds are fixed, the natural root fold is determined by
    its constructor equation on the whole aligned family. -/
theorem root_unique (b : Branch M) (g : (i : F.root.Index) → (t : Root F i) → M.root i t)
    (naturality : ∀ l i t, M.go l i t (g i t) = leafElim (b.leaf l) (t.1 l))
    (step : ∀ i s (k : Future F i s) (r : Aligned k),
      g i ⟨_, .sup i s k r⟩ = b.root i s k r (fun p => g _ ⟨_, r p⟩)
        (futureElim b k) (compatible_of_natural b g naturality k r)) {i} (t : Root F i) :
    g i t = rootElim b t := by
  obtain ⟨boundary, tree⟩ := t
  induction tree with
  | sup i s k r ih =>
    rw [step, root_beta]
    congr 1
    funext p
    exact ih p

/- The signature universe and motive sort vary independently. Their maximum
   is the size of the combined problem and answer contexts. -/
set_option linter.checkUnivs false in
structure LeafProblem where
  sig : Signature.{u}
  motive : LeafMotive.{u,v} sig
  minor : LeafBranch motive
  index : sig.Index
  tree : W sig index

set_option linter.checkUnivs false in
structure RootProblem where
  sig : Diagram.{u}
  motive : Motive.{u,v} sig
  minor : Branch motive
  index : sig.root.Index
  tree : Root sig index

def RootProblem.restrict (p : RootProblem.{u,v}) (l : Bool) : LeafProblem.{u,v} :=
  ⟨p.sig.leaf l, p.motive.leaf l, p.minor.leaf l, (p.sig.down l).index p.index, p.tree.1 l⟩

set_option linter.checkUnivs false in
def problems : Ctx.{max (u+1) v} :=
  ⟨RootProblem.{u,v}, fun _ => LeafProblem.{u,v}, fun l p => p.restrict l⟩

def resultType : Ty.{_,v} problems.{u,v} where
  root p := p.motive.root p.index p.tree
  leaf _ p := p.motive p.index p.tree
  go l p x := p.motive.go l p.index p.tree x

noncomputable def eliminator : Tm resultType.{u,v} where
  root p := rootElim p.minor p.tree
  leaf _ p := leafElim p.minor p.tree
  comm l p := elim_restrict p.minor p.tree l

set_option linter.checkUnivs false in
/-- Recording the problem together with the answer compares the two typed
    substitutions as full natural maps, including the changing motive. -/
def answers : Ctx.{max (u+1) v} where
  root := (p : problems.{u,v}.root) ×' resultType.root p
  leaf l := (p : problems.{u,v}.leaf l) ×' resultType.leaf l p
  go l x := ⟨problems.go l x.1, resultType.go l x.1 x.2⟩

noncomputable def solve : Sub problems.{u,v} answers.{u,v} where
  root p := ⟨p, eliminator.root p⟩
  leaf l p := ⟨p, eliminator.leaf l p⟩
  comm l p := congrArg (fun x => PSigma.mk (p.restrict l) x) (eliminator.comm l p)

noncomputable def solveAt {Γ : Ctx.{w}} (p : Sub Γ problems.{u,v}) : Sub Γ answers.{u,v} := comp p solve

theorem elimination_substitution {Γ : Ctx.{w}} {Δ : Ctx.{z}} (p : Sub Γ problems.{u,v}) (σ : Sub Δ Γ) :
    solveAt (comp σ p) = comp σ (solveAt p) := rfl

#print axioms leaf_unique
#print axioms root_unique
#print axioms elimination_substitution
#print axioms leaf_beta
#print axioms elim_restrict
#print axioms hypotheses_restrict
#print axioms root_beta
#print axioms constructor_beta

end Owe200.ForkIndexedW
