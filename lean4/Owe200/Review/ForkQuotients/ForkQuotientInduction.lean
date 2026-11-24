import ForkQuotientSound

namespace Owe200.ForkSets.Quotients

open Lean Lean4Lean ConLeche ConLeche.SetTheory ConLeche.SetModel Owe200.CoreModel Owe200.DeclarationBridge
open Primitives
universe u
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 1800000

def indEnv := insertH soundEnv indH
def withInd (V : Type u) [SetTheory V] := replace (withSound V) indH (fun _ => point)
theorem ind_ordered : indEnv.Ordered := addHeader_ordered (ci := indH) sound_ordered rfl

theorem ind_model (V : Type u) [SetTheory V] : Satisfies operations (withInd V) indEnv := by
  apply install_value sound_ordered (sound_model V) (h := indH) (by rfl)
  intro vs _
  suffices h : PointAt (withSound V) vs [] indH.type from h.root _ trivial
  iterate 5 apply checked_forall sound_ordered (sound_model V) 1 rfl rfl
  constructor
  · intro ρ fits
    let n := level vs
    let A := ρ 4
    let R := ρ 3
    let P := ρ 2
    let Q := applyFn (applyFn (quotientValue (withRecs V) [n]) A) R
    have small : Member A (sort n) := fits.1.1.1.1.2
    have rel : Member R (relationType A) := fits.1.1.1.2
    have pred : Member P (arrow Q (sort 0)) := fits.1.1.2
    have q : Member (ρ 0) Q := fits.2
    have formed : Member (applyFn P (ρ 0)) (sort 0) := apply_member (B := constant _) pred q
    have eq : Q = carrier n A R := quotient_apply _ small rel
    obtain ⟨a,ha,same⟩ := make_surj (eq ▸ q : Member (ρ 0) (carrier n A R))
    let σ (j : Nat) := ρ (j+2)
    have branch := consume (C := withSound V) (vs := vs) (ρ := σ) (T := domain (afterBinders 3 indH.type))
      (f := ρ 1) (xs := [a]) fits.1.2 (.cons ha .nil)
    change Member (applyFn (ρ 1) a) (applyFn P (applyFn (applyFn (applyFn (classValue _ [n]) A) R) a)) at branch
    rw [class_apply _ small rel ha, same] at branch
    exact proof_point formed branch ▸ branch
  · intro i τ fits
    let n := level vs
    let A := τ 4
    let R := τ 3
    let P := τ 2
    let Q := app (app ((quotientValue (withRecs V) [n]).leaf i) A) R
    have small : A ∈ˢ univ n := fits.1.1.1.1.2
    have rel : R ∈ˢ leafRelationType A := fits.1.1.1.2
    have pred : P ∈ˢ piV Q (fun _ => univ 0) := fits.1.1.2
    have q : τ 0 ∈ˢ Q := fits.2
    have formed : app P (τ 0) ∈ˢ univ 0 := app_mem_piV (B := fun _ => univ 0) pred q
    have eq : Q = quotSet n A R := quotient_leaf _ i small rel
    obtain ⟨a,ha,same⟩ := quotClass_surj (eq ▸ q : τ 0 ∈ˢ quotSet n A R)
    let σ (j : Nat) := τ (j+2)
    have branch := consume_leaf (C := withSound V) (vs := vs) (i := i) (τ := σ) (T := domain (afterBinders 3 indH.type))
      (f := τ 1) (xs := [a]) fits.1.2 (.cons ha .nil)
    change app (τ 1) a ∈ˢ app P (app (app (app ((classValue _ [n]).leaf i) A) R) a) at branch
    rw [class_leaf _ i small rel ha, ← same] at branch
    rw [univ_zero] at formed
    exact eq_pt_of_mem_univZero formed branch ▸ branch

#print axioms ind_model

end
end Owe200.ForkSets.Quotients
