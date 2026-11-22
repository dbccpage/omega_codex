import PrimitiveRules

namespace Owe200.ForkSets.Primitives

open Lean Lean4Lean ConLeche ConLeche.SetTheory ConLeche.SetModel Owe200.CoreModel Owe200.DeclarationBridge
universe u
variable {V : Type u} [SetTheory V]

structure SameAt (C : Symbols (Value V)) (vs : List Nat) (Γ : List VExpr) (l r : VExpr) : Prop where
  root : ∀ ρ, Fits operations C vs Γ ρ → eval operations C vs ρ l = eval operations C vs ρ r
  leaf : ∀ i τ, Fits ClassicalSets.operations (leafSymbols i C) vs Γ τ →
    eval ClassicalSets.operations (leafSymbols i C) vs τ l = eval ClassicalSets.operations (leafSymbols i C) vs τ r

theorem SameAt.lam {C : Symbols (Value V)} {vs Γ A l r} (h : SameAt C vs (A::Γ) l r) :
    SameAt C vs Γ (.lam A l) (.lam A r) where
  root ρ fits := by
    apply abstraction_congr (A := eval operations C vs ρ A) (F := body C vs ρ l) (G := body C vs ρ r)
    have leaf (i : Bool) (x : V) (hx : x ∈ˢ (eval operations C vs ρ A).leaf i) :
        (body C vs ρ l).leaf i x = (body C vs ρ r).leaf i x := by
      rw [eval_leaf] at hx
      simp only [body_leaf]
      exact h.leaf i _ ((fits_leaf i fits).extend _ _ hx)
    exact ⟨leaf false, leaf true, fun x hx => by simp only [body_value]; exact h.root _ (fits.extend _ _ hx)⟩
  leaf i τ fits := lamV_congr (fun x hx => h.leaf i _ (fits.extend _ _ hx))

set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

theorem eq_computation (V : Type u) [SetTheory V] (vs : List Nat) : SameAt (withRecs V) vs [] eqRule.lhs eqRule.rhs := by
  iterate 4 apply SameAt.lam
  constructor
  · intro ρ h
    let v := (VLevel.param 0).eval vs
    let n := (VLevel.param 1).eval vs
    let A := ρ 3
    let a := ρ 2
    let m := ρ 1
    let d := ρ 0
    let major := applyFn (applyFn point A) a
    have hA : Member A (sort n) := h.1.1.1.2
    have ha : Member a A := h.1.1.2
    have r : Member major (applyFn (applyFn (applyFn (eqValue (Logic.symbols V) [n]) A) a) a) := by
      rw [eq_apply _ hA ha ha]
      simpa [major, point_apply] using (identity_forced a a).mpr rfl
    exact transport_value (withExt V) (vs := [v,n]) (A := A) (a := a) (m := m) (d := d) (b := a) (h := major)
      (.cons hA (.cons ha (.cons h.1.2 (.cons h.2 (.cons ha (.cons r .nil))))))
  · intro i τ h
    let v := (VLevel.param 0).eval vs
    let n := (VLevel.param 1).eval vs
    let A := τ 3
    let a := τ 2
    let m := τ 1
    let d := τ 0
    let major := app (app ((point (V := V)).leaf i) A) a
    have hA : A ∈ˢ univ n := h.1.1.1.2
    have ha : a ∈ˢ A := h.1.1.2
    have ptLeaf : (point (V := V)).leaf i = pt := by cases i <;> rfl
    have r : major ∈ˢ app (app (app ((eqValue (Logic.symbols V) [n]).leaf i) A) a) a := by
      rw [eq_leaf_apply _ i hA ha ha]
      simpa [major, ptLeaf, app_pt] using (pt_mem_truthVal (rfl : a = a) : (pt : V) ∈ˢ truthVal (a = a))
    exact transport_leaf (withExt V) (vs := [v,n]) (i := i) (A := A) (a := a) (m := m) (d := d) (b := a) (h := major)
      (.cons hA (.cons ha (.cons h.1.2 (.cons h.2 (.cons ha (.cons r .nil))))))

theorem iff_computation (V : Type u) [SetTheory V] (vs : List Nat) : SameAt (withRecs V) vs [] iffRule.lhs iffRule.rhs := by
  iterate 6 apply SameAt.lam
  constructor
  · intro ρ h
    let v := (VLevel.param 0).eval vs
    let p := ρ 5
    let q := ρ 4
    let m := ρ 3
    let d := ρ 2
    let f := ρ 1
    let g := ρ 0
    let major := [p,q,f,g].foldl applyFn point
    have hp : Member p (sort 0) := h.1.1.1.1.1.2
    have hq : Member q (sort 0) := h.1.1.1.1.2
    have hf : Member f (arrow p q) := h.1.2
    have hg : Member g (arrow q p) := h.2
    have ctr : Member major (applyFn (applyFn (iffValue (withRefl V) []) p) q) := by
      rw [iff_apply _ hp hq]
      change Member (applyFn (applyFn (applyFn (applyFn point p) q) f) g) _
      simp only [point_apply]
      exact (point_in_prop _ _ _).mpr ⟨⟨leaf_map hq.left hf.left, leaf_map hp.left hg.left⟩,
        ⟨leaf_map hq.right hf.right, leaf_map hp.right hg.right⟩, ⟨root_map hq hf, root_map hp hg⟩⟩
    have reduced := iff_eliminate (withEqRec V) (vs := [v]) (P := p) (Q := q) (m := m) (d := d) (h := major)
      (.cons hp (.cons hq (.cons h.1.1.1.2 (.cons h.1.1.2 (.cons ctr .nil)))))
    change _ = applyFn (applyFn d f) g
    rw [proof_point (arrow_small hp hq) hf, proof_point (arrow_small hq hp) hg]
    exact reduced
  · intro i τ h
    let v := (VLevel.param 0).eval vs
    let p := τ 5
    let q := τ 4
    let m := τ 3
    let d := τ 2
    let f := τ 1
    let g := τ 0
    let major := [p,q,f,g].foldl app ((point (V := V)).leaf i)
    have hp : p ∈ˢ univ 0 := h.1.1.1.1.1.2
    have hq : q ∈ˢ univ 0 := h.1.1.1.1.2
    have hf : f ∈ˢ piV p (fun _ => q) := h.1.2
    have hg : g ∈ˢ piV q (fun _ => p) := h.2
    have ptLeaf : (point (V := V)).leaf i = pt := by cases i <;> rfl
    have ctr : major ∈ˢ app (app ((iffValue (withRefl V) []).leaf i) p) q := by
      rw [iff_leaf_apply _ i hp hq]
      change app (app (app (app ((point (V := V)).leaf i) p) q) f) g ∈ˢ _
      rw [ptLeaf]; simp only [app_pt]
      exact pt_mem_truthVal ⟨leaf_map hq hf, leaf_map hp hg⟩
    have reduced := iff_eliminate_leaf (withEqRec V) (vs := [v]) (i := i) (P := p) (Q := q) (m := m) (d := d) (h := major)
      (.cons hp (.cons hq (.cons h.1.1.1.2 (.cons h.1.1.2 (.cons ctr .nil)))))
    change _ = app (app d f) g
    rw [eq_pt_of_mem_piV (fun _ _ => univ_zero (V := V) ▸ hq) hf,
      eq_pt_of_mem_piV (fun _ _ => univ_zero (V := V) ▸ hp) hg]
    exact reduced

theorem rules_model (V : Type u) [SetTheory V] : Satisfies operations (withRecs V) rulesEnv := by
  have model := recs_model V
  refine ⟨model.header, ?_⟩
  intro d includes vs arity
  rcases includes with rfl | rfl | earlier
  · exact (iff_computation V vs).root _ trivial
  · exact (eq_computation V vs).root _ trivial
  · exact model.equation earlier vs arity

#print axioms eq_computation
#print axioms iff_computation
#print axioms rules_model

end Owe200.ForkSets.Primitives
