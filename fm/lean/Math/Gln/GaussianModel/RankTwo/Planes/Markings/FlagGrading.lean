import Gln.GaussianModel.Foundations.Motives.FlagAutomorphisms
import Gln.GaussianModel.Foundations.Flag.Opposite
import Gln.GaussianModel.MaassForms.AnchoredMultipliers.Sheaves.Subsystems

noncomputable section
namespace RankTwoForms.Planes.Marks
open GaussianFoundations GaussianFoundations.Flag Lin.Sub Filter Topology
variable {L : Lin} [World L] {α ι : Type} [Finite ι] (F : α → L.Map ι Unit) {X X₀ X₁ : Finset α} {Y : α → L.Sub Unit} {A B C : L.Sub Unit}

def sol (X : Finset α) (Y : α → L.Sub Unit) : L.Sub ι := X.inf fun a => (F a).preimage (Y a)

theorem exc_sol_le_sum (Y Y' : α → L.Sub Unit) : exc (sol F X Y) (sol F X Y') ≤ ∑ a ∈ X, exc (Y a) (Y' a) := by
  induction X using Finset.cons_induction with
  | empty => simp [sol]
  | cons a X _ h => simp only [sol, Finset.inf_cons, Finset.sum_cons] at *; grw [excess_inf_inf, h, Lin.Map.excess_preimage_le₄]

section
variable (o : ∀ a, On ∅ (F a).graph)
include o

theorem indep_sol : Indep (sol F X fun _ => ⊥) C :=
  On.indep_compl (S := ∅) (Class.finsetInf _ fun a _ => by have := o a; sites) (by simp)

theorem sol_const : (sol F X fun _ => C) = (sol F X fun _ => ⊥) ⊔ C.pow ι := by
  induction X using Finset.cons_induction with
  | empty => simp [sol]
  | cons a X _ h =>
    have i X := indep_sol F o (X := X) (C := C)
    simp only [sol, Finset.inf_cons] at *
    rw [inf_sup_pow (by simpa using i {a}) (i X), h, ← Maass.Anchored.preimage_pow (On.indep_compl (o a) (by simp))]
    congr; ext; simp [Unique.forall_iff]

theorem exc_slab_le_rk_sol_mul {N} (n : N ≤ sol F X Y) (h : ∀ a ∈ X, B ⊓ Y a ≤ C) (l : A ≤ C ⊓ B) :
    exc (N ⊓ B.pow ι) ((C ⊓ B).pow ι) ≤ rk (sol F X fun _ => (⊥ : L.Sub Unit)) * (rk B - rk A) := by
  have m : (C ⊓ B).pow ι ≤ B.pow ι := fun x h => by simp_all
  have s : N ⊓ B.pow ι ≤ sol F X fun _ => C ⊓ B := fun x k => by
    have a := n k.1
    have b := (le_sup_right.trans (sol_const F o (X := X) (C := B)).ge) k.2
    simp only [sol, mem_finsetInf, Lin.Map.mem_preimage] at a b ⊢
    exact fun i m => ⟨h i m ⟨b i m, a i m⟩, b i m⟩
  replace s := le_inf s inf_le_right
  rw [sol_const F o, sup_comm, sup_inf_assoc_of_le _ m] at s
  grw [s, excess_of_ge₂ le_sup_left, rk_layer_pow (indep_sol F o) (indep_sol F o) inf_le_right, rk_pow, add_sub_cancel_left]
  exact mul_le_mul_of_nonneg_left (by gcongr) (rk_nonneg _)

theorem rk_le_graded {κ : Type} [Fintype κ] {N} {ρ : L.SubspaceFlag} {h : ℝ} (p : 0 < h) {X : κ → Finset α} {U : κ → L.Sub Unit} {V} (n : ∀ e, N ≤ sol F (X e) Y)
    (k : ∀ e t, ∀ a ∈ X e, ρ t ⊓ Y a ≤ ρ (t + h) ⊔ U e) (d : ∀ t, Finset.univ.inf (ρ t ⊔ U ·) ≤ ρ t ⊔ V) :
    rk N ≤ rk V * Nat.card ι + ∑ e, rk (sol F (X e) fun _ => (⊥ : L.Sub Unit)) := by
  let g (B : L.Sub Unit) := rk (N ⊓ B.pow ι) - rk (V ⊓ B) * Nat.card ι - (∑ e, rk (sol F (X e) fun _ => (⊥ : L.Sub Unit))) * rk B
  have mono {A B : L.Sub Unit} (l : A ≤ B) : A.pow ι ≤ B.pow ι := fun x h => mem_pow.2 fun i => l (mem_pow.1 h i)
  have step t : g (ρ t) ≤ g (ρ (t + h)) := by
    have l : ρ (t + h) ≤ ρ t := ρ.antitone (by linarith)
    have a e := exc_slab_le_rk_sol_mul F o (n e) (k e t) (le_inf le_sup_left l)
    specialize d (t + h)
    generalize ρ (t + h) = A at *; generalize ρ t = B at *
    have c (s : Finset κ) : exc (N ⊓ B.pow ι) ((s.inf (A ⊔ U ·) ⊓ B).pow ι) ≤ (∑ e ∈ s, rk (sol F (X e) fun _ => (⊥ : L.Sub Unit))) * (rk B - rk A) := by
      induction s using Finset.cons_induction with
      | empty => simp [excess_eq_rank_sub_rank_inf₂]
      | cons e s _ h =>
        grw [Finset.sum_cons, add_mul, ← h, ← a, ← excess_inf_le₂, Finset.inf_cons]
        exact excess_mono₃ le_rfl fun x k => mem_pow.2 fun i => ⟨⟨(mem_pow.1 k.1 i).1, (mem_pow.1 k.2 i).1⟩, (mem_pow.1 k.2 i).2⟩
    replace c := (excess_mono₃ le_rfl (mono ((inf_le_inf_right B d).trans (sup_inf_assoc_of_le V l).le))).trans (c _)
    have e := excess_triangle₄ (N ⊓ B.pow ι) ((A ⊔ V ⊓ B).pow ι) (A.pow ι)
    have f := rk_sup_add_inf A (V ⊓ B)
    rw [inf_left_comm, inf_of_le_left l] at f
    rw [excess_of_ge₂ (mono le_sup_left), excess_eq_rank_sub_rank_inf₂ _ (A.pow ι), inf_assoc, inf_of_le_right (mono l), rk_pow, rk_pow] at e
    simp only [g]; linear_combination c + e + Nat.card ι * f
  have c : Continuous g := by
    have : Continuous fun B : L.Sub Unit => B.pow ι := .finset_inf_apply fun _ _ => by fun_prop
    fun_prop
  have m : Monotone fun n : ℤ => g (ρ (n * h)) := monotone_int_of_le_succ fun n => by simpa [add_mul] using step (n * h)
  have := (m.le_of_tendsto ((c.tendsto _).comp (ρ.tendsto_atBot.comp ((tendsto_intCast_atBot_iff.2 tendsto_id).atBot_mul_const p))) 0).trans
    (m.ge_of_tendsto ((c.tendsto _).comp (ρ.tendsto_atTop.comp (tendsto_intCast_atTop_atTop.atTop_mul_const p))) 0)
  simp only [g, show (⊤ : L.Sub Unit).pow ι = ⊤ by ext; simp, show (⊥ : L.Sub Unit).pow ι = ⊥ by ext; simp [funext_iff]] at this
  simp [rk_bot] at this; linarith

end

def Splits (A B V : L.Sub Unit) : Prop := Disjoint A B ∧ V ≤ V ⊓ A ⊔ V ⊓ B

theorem Splits.distrib {U : α → L.Sub Unit} (u : ∀ a, Splits A B (U a)) : X.inf (A ⊔ U ·) ≤ A ⊔ X.inf U := by
  obtain rfl | n := X.eq_empty_or_nonempty; · simp
  have e a : A ⊔ U a ≤ A ⊔ U a ⊓ B := sup_le le_sup_left ((u a).2.trans (sup_le_sup_right inf_le_right _))
  refine le_trans ?_ (sup_le_sup_left (inf_le_left (b := B)) _)
  induction n using Finset.Nonempty.cons_induction with
  | singleton a => simpa using e a
  | cons a X _ _ h =>
    grw [Finset.inf_cons, Finset.inf_cons, h, e a]
    rw [sup_inf_assoc_of_le _ le_sup_left, inf_assoc, ← inf_sup_assoc_of_le _ inf_le_right, (u a).1.symm.eq_bot, bot_sup_eq, inf_assoc]

variable {U V : L.Sub Unit} (u : Splits A B U) (v : Splits A B V)
include u v

theorem Splits.sup : Splits A B (U ⊔ V) := ⟨u.1, sup_le (u.2.trans (by gcongr <;> simp)) (v.2.trans (by gcongr <;> simp))⟩

theorem Splits.inf_sup : A ⊓ (U ⊔ V) ≤ A ⊓ U ⊔ V := calc
  _ ≤ ((U ⊓ A ⊔ V ⊓ A) ⊔ B) ⊓ A := by have := u.2; have := v.2; order
  _ ≤ _ := by rw [sup_inf_assoc_of_le _ (by simp), u.1.symm.eq_bot, sup_bot_eq]; order

end RankTwoForms.Planes.Marks
