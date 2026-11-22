import ClassicalSets

namespace Owe200.ForkSets

open ConLeche ConLeche.SetTheory ConLeche.SetModel
universe u

/-- A root element has two restrictions and a witness in their common fibre. -/
@[ext] structure Value (V : Type u) where
  left : V
  right : V
  witness : V

variable {V : Type u} [SetTheory V]
noncomputable section

def pairSpace (L R : V) (B : V → V → V) : V := piV L fun l => piV R (B l)
def pairLam (L R : V) (F : V → V → V) : V := lamV L fun l => lamV R (F l)
def pairApp (f l r : V) : V := app (app f l) r

theorem pair_beta {L R : V} {F : V → V → V} {l r} (hl : l ∈ˢ L) (hr : r ∈ˢ R) :
    pairApp (pairLam L R F) l r = F l r := by simp only [pairApp, pairLam, app_lamV hl, app_lamV hr]

theorem pair_intro {L R : V} {F B : V → V → V}
    (h : ∀ l, l ∈ˢ L → ∀ r, r ∈ˢ R → F l r ∈ˢ B l r)
    (formed : ∀ l, l ∈ˢ L → ∀ r, r ∈ˢ R → IsTy (B l r)) :
    pairLam L R F ∈ˢ pairSpace L R B :=
  lamV_mem (fun l hl => lamV_mem (h l hl) (formed l hl)) (fun _ _ => IsTy_piV)

theorem pair_apply {L R : V} {B : V → V → V} {f l r}
    (hf : f ∈ˢ pairSpace L R B) (hl : l ∈ˢ L) (hr : r ∈ˢ R) : pairApp f l r ∈ˢ B l r :=
  app_mem_piV (app_mem_piV hf hl) hr

def fibre (A : Value V) (l r : V) : V := pairApp A.witness l r

structure Member (x A : Value V) : Prop where
  left : x.left ∈ˢ A.left
  right : x.right ∈ˢ A.right
  witness : x.witness ∈ˢ fibre A x.left x.right

/-- Codes in a universe have two leaf types and a small family over every
    pair of leaf elements. Its elements distinguish root sections with the
    same restrictions. The two leaves may also have elements with no section. -/
def sort (n : Nat) : Value V :=
  ⟨univ n, univ n, pairLam (univ n) (univ n) (fun L R => pairSpace L R fun _ _ => univ n)⟩

theorem fibre_sort {n : Nat} {L R : V} (hL : L ∈ˢ univ n) (hR : R ∈ˢ univ n) :
    fibre (sort n) L R = pairSpace L R (fun _ _ => univ n) := pair_beta hL hR

theorem small_fibre {A : Value V} {n} (small : Member A (sort n)) {l r}
    (hl : l ∈ˢ A.left) (hr : r ∈ˢ A.right) : fibre A l r ∈ˢ univ n := by
  have code := small.witness
  rw [fibre_sort small.left small.right] at code
  exact pair_apply code hl hr

theorem sort_member (n : Nat) : Member (sort (V := V) n) (sort (n+1)) := by
  have hu : (univ n : V) ∈ˢ univ (n+1) := univ_mem_univ n
  refine ⟨hu, hu, ?_⟩
  change (sort n).witness ∈ˢ fibre (sort (n+1)) (univ n) (univ n)
  rw [fibre_sort hu hu]
  apply pair_intro _ (fun _ _ _ _ => IsTy_univ _)
  intro L hL R hR
  have inner : piV R (fun _ => univ n) ∈ˢ univ (n+1) := by
    simpa [Nat.max_eq_right (Nat.le_succ n)] using piV_mem_univ hR (fun _ _ => hu)
  simpa [pairSpace, Nat.max_eq_right (Nat.le_succ n)] using piV_mem_univ hL (fun _ _ => inner)

theorem irrelevant {p a b : Value V} (hp : Member p (sort 0)) (ha : Member a p) (hb : Member b p) :
    a = b := by
  have unique {P x y : V} (hP : P ∈ˢ univ 0) (hx : x ∈ˢ P) (hy : y ∈ˢ P) : x = y :=
    Owe200.CoreModel.ClassicalSets.laws.irrelevant hP hx hy
  have l := unique hp.left ha.left hb.left
  have r := unique hp.right ha.right hb.right
  have typed := small_fibre hp ha.left ha.right
  have right := hb.witness
  rw [← l, ← r] at right
  exact Value.ext l r (unique typed ha.witness right)

/-- The root part of a dependent function takes two restricted arguments
    followed by their actual root witness. -/
def rootSpace (A : Value V) (B : Value V → V) : V :=
  pairSpace A.left A.right fun l r => piV (fibre A l r) (fun w => B ⟨l,r,w⟩)
def rootLam (A : Value V) (F : Value V → V) : V :=
  pairLam A.left A.right fun l r => lamV (fibre A l r) (fun w => F ⟨l,r,w⟩)
def rootApp (f : V) (a : Value V) : V := app (pairApp f a.left a.right) a.witness

theorem root_beta {A a : Value V} {F : Value V → V} (ha : Member a A) :
    rootApp (rootLam A F) a = F a := by simp only [rootApp, rootLam, pair_beta ha.left ha.right, app_lamV ha.witness]

theorem root_intro {A : Value V} {F B : Value V → V}
    (h : ∀ x, Member x A → F x ∈ˢ B x) (formed : ∀ x, Member x A → IsTy (B x)) :
    rootLam A F ∈ˢ rootSpace A B :=
  pair_intro (fun l hl r hr => lamV_mem (fun w hw => h ⟨l,r,w⟩ ⟨hl,hr,hw⟩)
    (fun w hw => formed ⟨l,r,w⟩ ⟨hl,hr,hw⟩)) (fun _ _ _ _ => IsTy_piV)

theorem root_apply {A a : Value V} {B : Value V → V} {f} (hf : f ∈ˢ rootSpace A B) (ha : Member a A) :
    rootApp f a ∈ˢ B a := by
  have atPair : pairApp f a.left a.right ∈ˢ piV (fibre A a.left a.right) (fun w => B ⟨a.left,a.right,w⟩) :=
    pair_apply (B := fun l r => piV (fibre A l r) (fun w => B ⟨l,r,w⟩)) hf ha.left ha.right
  exact app_mem_piV atPair ha.witness

theorem root_eta {A : Value V} {B : Value V → V} {f : V}
    (hf : f ∈ˢ rootSpace A B) (formed : ∀ x, Member x A → IsTy (B x)) :
    rootLam A (rootApp f) = f := by
  apply Eq.trans _ (lamV_eta hf (fun _ _ => IsTy_piV))
  apply lamV_congr
  intro l hl
  have atLeft : app f l ∈ˢ piV A.right (fun r => piV (fibre A l r) (fun w => B ⟨l,r,w⟩)) :=
    app_mem_piV (B := fun l => piV A.right (fun r => piV (fibre A l r) (fun w => B ⟨l,r,w⟩))) hf hl
  apply Eq.trans _ (lamV_eta atLeft (fun _ _ => IsTy_piV))
  apply lamV_congr
  intro r hr
  have atPair : pairApp f l r ∈ˢ piV (fibre A l r) (fun w => B ⟨l,r,w⟩) := app_mem_piV atLeft hr
  exact lamV_eta atPair (fun w hw => formed ⟨l,r,w⟩ ⟨hl,hr,hw⟩)

theorem root_pi_congr {A : Value V} {B B' : Value V → V}
    (h : ∀ x, Member x A → B x = B' x) : rootSpace A B = rootSpace A B' :=
  piV_congr fun l hl => piV_congr fun r hr => piV_congr fun w hw => h ⟨l,r,w⟩ ⟨hl,hr,hw⟩

theorem root_lam_congr {A : Value V} {F G : Value V → V}
    (h : ∀ x, Member x A → F x = G x) : rootLam A F = rootLam A G :=
  lamV_congr fun l hl => lamV_congr fun r hr => lamV_congr fun w hw => h ⟨l,r,w⟩ ⟨hl,hr,hw⟩

theorem root_small {A : Value V} {B : Value V → V} {u v} (hA : Member A (sort u))
    (hB : ∀ x, Member x A → B x ∈ˢ univ v) : rootSpace A B ∈ˢ univ (Lean.Nat.imax u v) := by
  have nested : Lean.Nat.imax u (Lean.Nat.imax u v) = Lean.Nat.imax u v := by
    by_cases zero : v = 0
    · simp [Lean.Nat.imax, zero]
    · have pos : u.max v ≠ 0 := fun eq => zero (Nat.le_zero.mp (eq ▸ Nat.le_max_right u v))
      simp [Lean.Nat.imax, zero, pos, ← Nat.max_assoc]
  have inner l (hl : l ∈ˢ A.left) r (hr : r ∈ˢ A.right) :
      piV (fibre A l r) (fun w => B ⟨l,r,w⟩) ∈ˢ univ (Lean.Nat.imax u v) :=
    piV_mem_univ (small_fibre hA hl hr) (fun w hw => hB ⟨l,r,w⟩ ⟨hl,hr,hw⟩)
  have middle l (hl : l ∈ˢ A.left) : piV A.right (fun r => piV (fibre A l r)
      (fun w => B ⟨l,r,w⟩)) ∈ˢ univ (Lean.Nat.imax u v) :=
    nested ▸ (piV_mem_univ hA.right (inner l hl) : _ ∈ˢ univ (Lean.Nat.imax u (Lean.Nat.imax u v)))
  exact nested ▸ (piV_mem_univ hA.left middle : _ ∈ˢ univ (Lean.Nat.imax u (Lean.Nat.imax u v)))

#print axioms sort_member
#print axioms irrelevant
#print axioms small_fibre
#print axioms root_beta
#print axioms root_eta
#print axioms root_small

end
end Owe200.ForkSets
