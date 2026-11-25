import LogicalBasis
import ForkTelescope
import EmptyElimination

namespace Owe200.ForkSets.Logic

open Lean Lean4Lean ConLeche ConLeche.SetTheory ConLeche.SetModel Owe200.CoreModel Owe200.DeclarationBridge

def falseHeader := CoreModel.EmptyElimination.recursorHeader
def orHeader : VConstVal := ⟨⟨0, vexpr(∀ (p q : Prop) (m : (p ∨ q) → Prop),
  (∀ h : p, m (@Or.inl p q h)) → (∀ h : q, m (@Or.inr p q h)) → ∀ h : p ∨ q, m h)⟩, ``Or.rec⟩
def withFalse := (addHeader basis falseHeader).getD .empty
def withOr := (addHeader withFalse orHeader).getD .empty

theorem false_ordered : withFalse.Ordered := addHeader_ordered (ci := falseHeader) basis_ordered rfl
theorem or_ordered : withOr.Ordered := addHeader_ordered (ci := orHeader) false_ordered rfl

universe u
variable (V : Type u) [SetTheory V]

theorem false_meaning : Satisfies operations (symbols V) withFalse := by
  apply (basis_meaning V).add_header (name := ``False.rec) (ci := falseHeader.toVConstant) (by rfl)
  intro vs _
  suffices proof : PointAt (symbols V) vs [] falseHeader.type from proof.root _ trivial
  apply checked_forall basis_ordered (basis_meaning V) 1 rfl rfl
  apply checked_forall basis_ordered (basis_meaning V) 1 rfl rfl
  constructor
  · intro ρ h
    exact (of_mem_truthVal (p := False) h.2.left).elim
  · intro i τ h
    cases i <;> exact (of_mem_truthVal (p := False) h.2).elim

private theorem case_root {p q m f g z : Value V}
    (hm : Member m (arrow (orCode p q) (sort 0)))
    (hf : Member f (arrow p (applyFn m point))) (hg : Member g (arrow q (applyFn m point)))
    (hz : Member z (orCode p q)) : Member point (applyFn m z) := by
  cases proof_point (prop_small _ _ _) hz
  have formed : Member (applyFn m point) (sort 0) := apply_member hm hz
  rcases (or_truth p q).mp hz with a | b
  · have value : Member (applyFn f point) (applyFn m point) := apply_member hf a
    exact (congrArg (fun t => Member t (applyFn m point)) (proof_point formed value)).mp value
  · have value : Member (applyFn g point) (applyFn m point) := apply_member hg b
    exact (congrArg (fun t => Member t (applyFn m point)) (proof_point formed value)).mp value

private theorem leaf_or (i : Bool) {p q : V} (hp : p ∈ˢ univ 0) (hq : q ∈ˢ univ 0) :
    app (app ((disjunction (V := V)).leaf i) p) q = truthVal (pt ∈ˢ p ∨ pt ∈ˢ q) := by
  cases i <;> change app (app (lamV (univ 0) (fun a : V => lamV (univ 0)
    (fun b => truthVal (pt ∈ˢ a ∨ pt ∈ˢ b)))) p) q = _ <;> rw [app_lamV hp, app_lamV hq]

private theorem case_leaf {p q m f g z : V}
    (hm : m ∈ˢ piV (truthVal (pt ∈ˢ p ∨ pt ∈ˢ q)) (fun _ => univ 0))
    (hf : f ∈ˢ piV p (fun _ => app m pt)) (hg : g ∈ˢ piV q (fun _ => app m pt))
    (hz : z ∈ˢ truthVal (pt ∈ˢ p ∨ pt ∈ˢ q)) : pt ∈ˢ app m z := by
  cases eq_pt_of_mem_truthVal hz
  have hTy : app m pt ∈ˢ univ 0 := app_mem_piV hm hz
  rw [univ_zero] at hTy
  rcases of_mem_truthVal hz with a | b
  · have h : app f pt ∈ˢ app m pt := app_mem_piV (B := fun _ => app m pt) hf a
    exact (congrArg (fun y => y ∈ˢ app m pt) (eq_pt_of_mem_univZero hTy h)).mp h
  · have h : app g pt ∈ˢ app m pt := app_mem_piV (B := fun _ => app m pt) hg b
    exact (congrArg (fun y => y ∈ˢ app m pt) (eq_pt_of_mem_univZero hTy h)).mp h

theorem or_meaning : Satisfies operations (symbols V) withOr := by
  apply (false_meaning V).add_header (name := ``Or.rec) (ci := orHeader.toVConstant) (by rfl)
  intro vs _
  suffices proof : PointAt (symbols V) vs [] orHeader.type from proof.root _ trivial
  iterate 6 apply checked_forall false_ordered (false_meaning V) 0 rfl rfl
  constructor
  · intro ρ h
    let p := ρ 5
    let q := ρ 4
    let m := ρ 3
    have hp : Member p (sort 0) := h.1.1.1.1.1.2
    have hq : Member q (sort 0) := h.1.1.1.1.2
    have hm : Member m (arrow (applyFn (applyFn disjunction p) q) (sort 0)) := h.1.1.1.2
    have hf : Member (ρ 2) (operations.pi p (fun a => applyFn m (applyFn (applyFn (applyFn point p) q) a))) := h.1.1.2
    have hg : Member (ρ 1) (operations.pi q (fun b => applyFn m (applyFn (applyFn (applyFn point p) q) b))) := h.1.2
    have hz : Member (ρ 0) (applyFn (applyFn disjunction p) q) := h.2
    rw [or_apply hp hq] at hz hm
    simp only [point_apply] at hf hg
    exact case_root V hm hf hg hz
  · intro i τ h
    let p := τ 5
    let q := τ 4
    let m := τ 3
    have hp : p ∈ˢ univ 0 := h.1.1.1.1.1.2
    have hq : q ∈ˢ univ 0 := h.1.1.1.1.2
    have hm : m ∈ˢ piV (app (app (disjunction.leaf i) p) q) (fun _ => univ 0) := h.1.1.1.2
    have leftPoint : (symbols V ``Or.inl []).leaf i = pt := by cases i <;> rfl
    have rightPoint : (symbols V ``Or.inr []).leaf i = pt := by cases i <;> rfl
    have hf : τ 2 ∈ˢ piV p (fun a => app m (app (app (app ((symbols V ``Or.inl []).leaf i) p) q) a)) := h.1.1.2
    have hg : τ 1 ∈ˢ piV q (fun b => app m (app (app (app ((symbols V ``Or.inr []).leaf i) p) q) b)) := h.1.2
    have hz : τ 0 ∈ˢ app (app (disjunction.leaf i) p) q := h.2
    rw [leaf_or V i hp hq] at hm hz
    simp only [leftPoint, rightPoint, app_pt] at hf hg
    exact case_leaf V hm hf hg hz

#print axioms false_meaning
#print axioms or_meaning

end Owe200.ForkSets.Logic
