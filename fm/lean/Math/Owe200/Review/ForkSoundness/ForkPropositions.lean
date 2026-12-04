import ForkSoundness

namespace Owe200.ForkSets

open ConLeche ConLeche.SetTheory ConLeche.SetModel Owe200.CoreModel
universe u
variable {V : Type u} [SetTheory V]
noncomputable section

def point : Value V := ⟨pt, pt, pt⟩

def proposition (L R H : Prop) : Value V :=
  ⟨truthVal L, truthVal R, pairLam (truthVal L) (truthVal R) (fun _ _ => truthVal H)⟩

private theorem truth_small (P : Prop) : (truthVal P : V) ∈ˢ univ 0 := by
  rw [univ_zero]; exact truthVal_mem_univZero _

theorem prop_small (L R H : Prop) : Member (proposition (V := V) L R H) (sort 0) := by
  refine ⟨truth_small L, truth_small R, ?_⟩
  change pairLam _ _ _ ∈ˢ fibre (sort 0) (truthVal L) (truthVal R)
  rw [fibre_sort (truth_small L) (truth_small R)]
  exact pair_intro (fun _ _ _ _ => truth_small H) (fun _ _ _ _ => IsTy_univ 0)

theorem point_in_prop (L R H : Prop) : Member (point (V := V)) (proposition L R H) ↔ L ∧ R ∧ H := by
  constructor
  · intro h
    have hw := h.witness
    change pt ∈ˢ pairApp (pairLam _ _ (fun _ _ => truthVal H)) pt pt at hw
    have hl : (pt : V) ∈ˢ truthVal L := h.left
    have hr : (pt : V) ∈ˢ truthVal R := h.right
    rw [pair_beta hl hr] at hw
    exact ⟨of_mem_truthVal h.left, of_mem_truthVal h.right, of_mem_truthVal hw⟩
  · rintro ⟨l,r,w⟩
    refine ⟨pt_mem_truthVal l, pt_mem_truthVal r, ?_⟩
    change pt ∈ˢ pairApp (pairLam _ _ (fun _ _ => truthVal H)) pt pt
    rw [pair_beta (pt_mem_truthVal l) (pt_mem_truthVal r)]
    exact pt_mem_truthVal w

theorem proof_point {A x : Value V} (hA : Member A (sort 0)) (hx : Member x A) : x = point := by
  have single {T y : V} (hT : T ∈ˢ univ 0) (hy : y ∈ˢ T) : y = pt := by
    rw [univ_zero] at hT
    exact eq_pt_of_mem_univZero hT hy
  exact Value.ext (single hA.left hx.left) (single hA.right hx.right)
    (single (small_fibre hA hx.left hx.right) hx.witness)

theorem constant_in {A x B : Value V} (h : Member x B) : InFamily A (constant x) (constant B) :=
  ⟨fun _ _ => h.left, fun _ _ => h.right, fun _ _ => h⟩

theorem abstract_point (A : Value V) : abstractFn A (constant point) = point := by
  apply Value.ext (lamV_eq_pt (fun _ _ => rfl)) (lamV_eq_pt (fun _ _ => rfl))
  exact lamV_eq_pt fun _ _ => lamV_eq_pt fun _ _ => lamV_eq_pt (fun _ _ => rfl)

theorem point_forall {A : Value V} {B : Family V} {j} (formed : InFamily A B (constant (sort j)))
    (h : InFamily A (constant point) B) : Member point (product A B) :=
  abstract_point A ▸ abstract_member h formed

theorem point_apply (x : Value V) : applyFn point x = point := by
  exact Value.ext (app_pt _) (app_pt _) (by simp only [applyFn, point, rootApp, pairApp, app_pt])

private theorem eta_pair {A B f : V} {T : V → V → V} (h : f ∈ˢ pairSpace A B T)
    (types : ∀ a, a ∈ˢ A → ∀ b, b ∈ˢ B → IsTy (T a b)) :
    pairLam A B (pairApp f) = f := by
  apply Eq.trans _ (lamV_eta h (fun _ _ => IsTy_piV))
  apply lamV_congr
  intro a ha
  have atA : app f a ∈ˢ piV B (T a) := app_mem_piV (B := fun a => piV B (T a)) h ha
  exact lamV_eta atA (types a ha)

/-- Strict equality of codes for logically equivalent propositions requires
    agreement of truth at the root and at both leaves. -/
theorem prop_ext {P Q : Value V} (hP : Member P (sort 0)) (hQ : Member Q (sort 0))
    (left : (pt ∈ˢ P.left) ↔ (pt ∈ˢ Q.left)) (right : (pt ∈ˢ P.right) ↔ (pt ∈ˢ Q.right))
    (root : Member point P ↔ Member point Q) : P = Q := by
  have extT {A B : V} (a : A ∈ˢ univ 0) (b : B ∈ˢ univ 0) (h : (pt ∈ˢ A) ↔ (pt ∈ˢ B)) : A = B := by
    rw [univ_zero] at a b
    exact univZero_ext a b h.mp h.mpr
  have l := extT hP.left hQ.left left
  have r := extT hP.right hQ.right right
  apply Value.ext l r
  have pc := hP.witness
  have qc := hQ.witness
  rw [fibre_sort hP.left hP.right] at pc
  rw [fibre_sort hQ.left hQ.right] at qc
  have peta := eta_pair pc (fun _ _ _ _ => IsTy_univ 0)
  have qeta := eta_pair qc (fun _ _ _ _ => IsTy_univ 0)
  apply peta.symm.trans (Eq.trans _ qeta)
  rw [← l, ← r]
  apply lamV_congr
  intro a ha
  apply lamV_congr
  intro b hb
  have atP := small_fibre hP ha hb
  have atQ := small_fibre hQ (l ▸ ha) (r ▸ hb)
  have only {T z : V} (hT : T ∈ˢ univ 0) (hz : z ∈ˢ T) : z = pt := by
    rw [univ_zero] at hT; exact eq_pt_of_mem_univZero hT hz
  cases only hP.left ha
  cases only hP.right hb
  apply extT atP atQ
  exact ⟨fun hw => (root.mp ⟨ha,hb,hw⟩).witness, fun hw => (root.mpr ⟨l ▸ ha,r ▸ hb,hw⟩).witness⟩

def bottom : Value V := proposition False False False
def atom : Value V := proposition True False False
def arrow (P Q : Value V) : Value V := product P (constant Q)
def neg (P : Value V) : Value V := arrow P bottom

theorem atom_unforced : ¬ Member (point (V := V)) atom := fun h => of_mem_truthVal h.right
theorem neg_atom_unforced : ¬ Member (point (V := V)) (neg atom) := by
  intro h
  exact of_mem_truthVal (app_mem_piV (A := (atom (V := V)).left) (B := fun _ => bottom.left)
    h.left (pt_mem_truthVal trivial))
theorem double_neg_atom_unforced : ¬ Member (point (V := V)) (neg (neg atom)) := by
  intro h
  have right : (pt : V) ∈ˢ (neg atom).right := by
    change pt ∈ˢ piV (truthVal False) (fun _ => (bottom (V := V)).right)
    rw [piV_of_empty (fun _ h => of_mem_truthVal h)]
    exact pt_mem_unitSet
  exact of_mem_truthVal (app_mem_piV (B := fun _ => (bottom (V := V)).right) h.right right)

def orCode (P Q : Value V) : Value V := proposition
  (pt ∈ˢ P.left ∨ pt ∈ˢ Q.left) (pt ∈ˢ P.right ∨ pt ∈ˢ Q.right) (Member point P ∨ Member point Q)

theorem or_truth (P Q : Value V) : Member point (orCode P Q) ↔ Member point P ∨ Member point Q := by
  rw [orCode, point_in_prop]
  exact ⟨fun h => h.2.2, fun h => ⟨h.imp (·.left) (·.left), h.imp (·.right) (·.right), h⟩⟩

#print axioms prop_small
#print axioms point_in_prop
#print axioms point_forall
#print axioms prop_ext
#print axioms or_truth
#print axioms atom_unforced
#print axioms neg_atom_unforced
#print axioms double_neg_atom_unforced

end
end Owe200.ForkSets
