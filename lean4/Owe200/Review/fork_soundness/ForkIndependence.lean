import ForkRecursorRules

namespace Owe200.ForkSets.Logic

open Lean Lean4Lean ConLeche ConLeche.SetTheory ConLeche.SetModel Owe200.CoreModel Owe200.DeclarationBridge
universe u
variable {V : Type u} [SetTheory V]

private theorem leaf_decides (i : Bool) {p : Value V} (hp : Member p (sort 0)) :
    pt ∈ˢ (orCode p (neg p)).leaf i := by
  have decideAt {P : V} (small : P ∈ˢ univ 0) :
      pt ∈ˢ P ∨ pt ∈ˢ piV P (fun _ => (truthVal False : V)) := by
    by_cases proof : pt ∈ˢ P
    · exact Or.inl proof
    · right
      have empty : ∀ x, ¬ x ∈ˢ P := by
        intro x hx
        rw [univ_zero] at small
        exact proof (eq_pt_of_mem_univZero small hx ▸ hx)
      rw [piV_of_empty empty]
      exact pt_mem_unitSet
  cases i
  · exact pt_mem_truthVal (decideAt hp.left)
  · exact pt_mem_truthVal (decideAt hp.right)

/-- Each terminal world forces each *whole* universally quantified named
    principle, even though the root forces neither. All small leaf
    proposition codes occur among the arguments to the universal. -/
theorem terminal_truth {F : VEnv} {C : Symbols (Value V)} (model : Satisfies operations C F)
    (falsity : C ``False [] = bottom) (disj : C ``Or [] = disjunction)
    (weak i : Bool)
    (unfoldNot : F.defeqs (equation ``Not vexpr(fun p : Prop => p → False) vexpr(Prop → Prop)))
    (unfoldFormula : F.defeqs (equation (name weak) (.forallE (.sort .zero) (instanceBody weak)) (.sort .zero))) :
    pt ∈ˢ (C (name weak) []).leaf i := by
  let ρ : Values (Value V) := fun _ => sort 0
  let B := body C [] ρ (instanceBody weak)
  have named : C (name weak) [] = product (sort 0) B := model.equation unfoldFormula [] rfl
  have notEq : C ``Not [] = operations.lam (sort 0) (fun p => arrow p (C ``False [])) :=
    model.equation unfoldNot [] rfl
  rw [falsity] at notEq
  have notVal (p : Value V) (hp : Member p (sort 0)) : applyFn (C ``Not []) p = neg p := by
    rw [notEq]; exact beta (capture neg) hp
  have smallNeg (p : Value V) (hp : Member p (sort 0)) : Member (neg p) (sort 0) :=
    arrow_small hp (prop_small False False False)
  have full (p : Value V) (hp : Member p (sort 0)) :
      ∃ q : Value V, Member q (sort 0) ∧ B.val p = orCode q (neg q) := by
    dsimp only [B]
    rw [body_value]
    cases weak
    · refine ⟨p, hp, ?_⟩
      change applyFn (applyFn (C ``Or []) p) (applyFn (C ``Not []) p) = _
      rw [disj, notVal p hp, or_apply hp (smallNeg p hp)]
    · refine ⟨neg p, smallNeg p hp, ?_⟩
      change applyFn (applyFn (C ``Or []) (applyFn (C ``Not []) p)) (applyFn (C ``Not []) (applyFn (C ``Not []) p)) = _
      rw [disj, notVal p hp, notVal (neg p) (smallNeg p hp), or_apply (smallNeg p hp) (smallNeg _ (smallNeg p hp))]
  have each (x : V) (hx : x ∈ˢ univ 0) : IsTy (B.leaf i x) ∧ pt ∈ˢ B.leaf i x := by
    obtain ⟨q, hq, eq⟩ := full (liftType x) (lift_small hx)
    have restrict : B.leaf i x = (orCode q (neg q)).leaf i := by
      cases i
      · have h := congrArg Value.left eq
        exact h
      · have h := congrArg Value.right eq
        exact h
    rw [restrict]
    have small : Member (orCode q (neg q)) (sort 0) := prop_small _ _ _
    cases i
    · exact ⟨IsTy_of_mem_univ small.left, leaf_decides false hq⟩
    · exact ⟨IsTy_of_mem_univ small.right, leaf_decides true hq⟩
  rw [named]
  have result := (pt_mem_piV_iff (fun x hx => (each x hx).1)).mpr (fun x hx => (each x hx).2)
  cases i <;> exact result

/-- Relative two-sided independence for the two published names in the
    same reference environments, with object negation under its actual name. -/
theorem independence (V : Type u) [SetTheory V] {F ds} (s : Stream replayed ds F)
    (weak : Bool) (U : Nat) :
    (¬ ∃ t, F.HasType U [] t (.const (name weak) [])) ∧
    (¬ ∃ t, F.HasType U [] t (.app (.const ``Not []) (.const (name weak) []))) := by
  refine ⟨no_proof_with_recursors V s weak U, ?_⟩
  obtain ⟨C, model, bot, disj⟩ := replayed_meaning V s
  have ord := s.ordered replayed_ordered
  have nEq := s.extends.defeqs replayed_not
  have fEq := s.extends.defeqs (replayed_formula weak)
  have typedFormula : F.HasType 0 [] (.const (name weak) []) (.sort .zero) := (ord.defEqWF fEq).1
  let ρ : Values (Value V) := fun _ => sort 0
  have formed : Member (C (name weak) []) (sort 0) :=
    ForkSets.typing_sound (Γ := []) ord model trivial typedFormula [] (ρ := ρ) trivial
  have notEq : C ``Not [] = operations.lam (sort 0) (fun p => arrow p (C ``False [])) :=
    model.equation nEq [] rfl
  rw [bot] at notEq
  rintro ⟨t, deriv⟩
  have hn := ForkSets.typing_sound (Γ := []) ord model trivial deriv [] (ρ := ρ) trivial
  change Member _ (applyFn (C ``Not []) (C (name weak) [])) at hn
  have negated : applyFn (C ``Not []) (C (name weak) []) = neg (C (name weak) []) := by
    rw [notEq]
    exact beta (capture neg) formed
  rw [negated] at hn
  have witness := terminal_truth model bot disj weak false nEq fEq
  exact of_mem_truthVal (app_mem_piV (B := fun _ => (bottom (V := V)).left) hn.left witness)

#print axioms terminal_truth
#print axioms independence

end Owe200.ForkSets.Logic
