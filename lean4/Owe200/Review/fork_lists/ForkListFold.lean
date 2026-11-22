import ForkListCarrier

namespace Owe200.ForkSets.Lists

open ConLeche ConLeche.SetTheory ConLeche.SetModel
universe u v w

/-- Structural recursion retains the tail itself for a dependent minor premise. -/
def foldOn {X : Type u} {L : Type v} {Y : Type w} (code : List X → L) (z : Y) (step : X → L → Y → Y) : List X → Y
  | [] => z
  | x::xs => step x (code xs) (foldOn code z step xs)

theorem fold_induction {X : Type u} {L : Type v} {Y : Type w} {code : List X → L} {z : Y} {step : X → L → Y → Y}
    {good : X → Prop} {P : L → Y → Prop} (nilCase : P (code []) z)
    (consCase : ∀ x xs y, good x → (∀ t ∈ xs, good t) → P (code xs) y → P (code (x::xs)) (step x (code xs) y))
    (xs : List X) (all : ∀ t ∈ xs, good t) : P (code xs) (foldOn code z step xs) := by
  induction xs with
  | nil => exact nilCase
  | cons x xs ih =>
    have tail : ∀ t ∈ xs, good t := fun t ht => all t (List.mem_cons_of_mem _ ht)
    exact consCase x xs _ (all x (by simp)) tail (ih tail)

variable {V : Type u} [SetTheory V]
noncomputable section

def stepRoot (s a t h : Value V) := applyFn (applyFn (applyFn s a) t) h
def stepLeaf (s a t h : V) := app (app (app s a) t) h
def rootFold (z s : Value V) (xs : List (Value V)) := foldOn represent z (stepRoot s) xs
def leafFold (z s : V) (xs : List V) := foldOn encode z (stepLeaf s) xs

theorem fold_restrict (i : Bool) (z s : Value V) (xs : List (Value V)) :
    (rootFold z s xs).leaf i = leafFold (z.leaf i) (s.leaf i) (xs.map (fun x => x.leaf i)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases i <;> exact congrArg (fun y => stepLeaf _ _ _ y) ih

def readRoot (q : Value V) : List (Value V) := open Classical in
  if h : ∃ xs, represent xs = q then choose h else []

theorem read_represent (xs : List (Value V)) : readRoot (represent xs) = xs := by
  have e : ∃ ys, represent ys = represent xs := ⟨xs,rfl⟩
  rw [readRoot,dif_pos e]
  exact represent_injective (Classical.choose_spec e)

def runLeaf (z s q : V) := leafFold z s (readWord q)
def run (z s q : Value V) : Value V :=
  ⟨runLeaf z.left s.left q.left,runLeaf z.right s.right q.right,(rootFold z s (readRoot q)).witness⟩

theorem run_represent (z s : Value V) (xs : List (Value V)) : run z s (represent xs) = rootFold z s xs := by
  apply Value.ext
  · change leafFold _ _ (readWord (encode (xs.map Value.left))) = _
    rw [read_encode]; exact (fold_restrict false z s xs).symm
  · change leafFold _ _ (readWord (encode (xs.map Value.right))) = _
    rw [read_encode]; exact (fold_restrict true z s xs).symm
  · change (rootFold _ _ (readRoot (represent xs))).witness = _
    rw [read_represent]

theorem run_nil (z s : Value V) : run z s nilValue = z := run_represent z s []
theorem run_cons {A t : Value V} (z s a : Value V) (ht : Member t (carrier A)) :
    run z s (consValue a t) = stepRoot s a t (run z s t) := by
  obtain ⟨xs,_,rfl⟩ := has_list ht
  rw [← represent_cons,run_represent,run_represent]; rfl

theorem leaf_run_nil (z s : V) : runLeaf z s emptyCode = z := by
  change leafFold _ _ (readWord (encode [])) = z
  rw [read_encode]; rfl
theorem leaf_run_cons {A t : V} (z s a : V) (ht : t ∈ˢ words A) :
    runLeaf z s (prepend a t) = stepLeaf s a t (runLeaf z s t) := by
  obtain ⟨xs,_,rfl⟩ := mem_words.mp ht
  change leafFold _ _ (readWord (encode (a::xs))) = stepLeaf _ _ _ (leafFold _ _ (readWord (encode xs)))
  rw [read_encode,read_encode]; rfl

theorem run_typed {A m z s q : Value V} (hq : Member q (carrier A)) (base : Member z (applyFn m nilValue))
    (step : ∀ a t ih, Member a A → Member t (carrier A) → Member ih (applyFn m t) →
      Member (stepRoot s a t ih) (applyFn m (consValue a t))) : Member (run z s q) (applyFn m q) := by
  obtain ⟨xs,all,rfl⟩ := has_list hq
  rw [run_represent]
  exact fold_induction (good := fun x => Member x A) (P := fun t y => Member y (applyFn m t)) base
    (fun x ts y hx ht h => step x (represent ts) y hx (represented ht) h) xs all

theorem leaf_run_typed {A m z s q : V} (hq : q ∈ˢ words A) (base : z ∈ˢ app m emptyCode)
    (step : ∀ a t ih, a ∈ˢ A → t ∈ˢ words A → ih ∈ˢ app m t → stepLeaf s a t ih ∈ˢ app m (prepend a t)) :
    runLeaf z s q ∈ˢ app m q := by
  obtain ⟨xs,all,rfl⟩ := mem_words.mp hq
  unfold runLeaf; rw [read_encode]
  exact fold_induction (good := fun x => x ∈ˢ A) (P := fun t y => y ∈ˢ app m t) base
    (fun x ts y hx ht h => step x (encode ts) y hx (mem_words.mpr ⟨ts,ht,rfl⟩) h) xs all

#print axioms fold_induction
#print axioms fold_restrict
#print axioms run_cons
#print axioms run_typed
#print axioms leaf_run_typed

end
end Owe200.ForkSets.Lists
