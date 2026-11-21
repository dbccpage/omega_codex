import Init

namespace Owe200.IndexedW

universe u v

/-- Each position of a constructor chooses the index of its recursive subtree. -/
inductive Tree (I : Type u) (S : I → Type u) (P : (i : I) → S i → Type u)
    (next : (i : I) → (s : S i) → P i s → I) : I → Type u where
  | sup (i : I) (s : S i) (kids : (p : P i s) → Tree I S P next (next i s p)) :
      Tree I S P next i

variable (I : Type u) (S : I → Type u) (P : (i : I) → S i → Type u)
  (next : (i : I) → (s : S i) → P i s → I)
  (M : (i : I) → Tree I S P next i → Sort v)
  (branch : (i : I) → (s : S i) → (kids : (p : P i s) → Tree I S P next (next i s p)) →
    ((p : P i s) → M (next i s p) (kids p)) → M i (.sup i s kids))
  (i : I) (s : S i) (kids : (p : P i s) → Tree I S P next (next i s p))

noncomputable def onConstructor : M i (.sup i s kids) :=
  Tree.rec (motive := M) branch (.sup i s kids)

noncomputable def branchWithIH : M i (.sup i s kids) :=
  branch i s kids (fun p => Tree.rec (motive := M) branch (kids p))

theorem constructor_beta : onConstructor I S P next M branch i s kids =
    branchWithIH I S P next M branch i s kids := rfl

#print axioms constructor_beta

end Owe200.IndexedW
