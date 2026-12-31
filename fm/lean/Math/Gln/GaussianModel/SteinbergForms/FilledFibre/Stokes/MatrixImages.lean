import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.Defs
import Gln.GaussianModel.SteinbergRankThree.Adic.Lattice.BlockMatrices

noncomputable section
namespace SteinbergForms.Filling.Stokes
open GaussianFoundations Maass RankTwoForms ValuedField Lin.Sub Finset
open SteinbergRankThree (Bop)
variable {K : Lin} [Tensor K] [ValuedField K] {ι κ : Type} [Fintype ι] [Fintype κ] {M N : ι → K.Mod Unit}

def directSum₄ (M : ι → K.Mod Unit) : K.Mod ι := inter fun i => (M i).comap (.pull fun _ => i)

@[simp] theorem mem_directSum_mod {x} : x ∈ directSum₄ M ↔ ∀ i, (fun _ => x i) ∈ M i := by simp [directSum₄]
@[gcongr] theorem directSum_mod_mono (h : ∀ i, M i ≤ N i) : directSum₄ M ≤ directSum₄ N := fun _ m => mem_directSum_mod.2 fun i => h i (mem_directSum_mod.1 m i)
theorem directSum_within_directSum (h : ∀ i, M i ≲ N i) : directSum₄ M ≲ directSum₄ N := .inter fun i => (h i).comap _
@[simp] theorem directSum_ball (t) : directSum₄ (fun _ : ι => (ball t : K.Mod Unit)) = ball t := ball_pow t
theorem directSum_bounded (h : ∀ i, M i ≲ ball 0) : directSum₄ M ≲ ball 0 := by simpa using directSum_within_directSum h
theorem twist_directSum (t) (M : ι → K.Mod Unit) : twist t (directSum₄ M) = directSum₄ fun i => twist t (M i) := by simp [directSum₄]
theorem directSum_mod_inf (M N : ι → K.Mod Unit) : directSum₄ (fun i => M i ⊓ N i) = directSum₄ M ⊓ directSum₄ N := by ext; simp [forall_and]

theorem directSum_mod_sup (M N : ι → K.Mod Unit) : directSum₄ (fun i => M i ⊔ N i) = directSum₄ M ⊔ directSum₄ N := by
  refine le_antisymm (fun x m => ?_) (sup_le (directSum_mod_mono fun _ => le_sup_left) (directSum_mod_mono fun _ => le_sup_right))
  choose a p b q e using fun i => Lin.Sub.mem_sup.1 (mem_directSum_mod.1 m i)
  exact Lin.Sub.mem_sup.2 ⟨(a · ()), mem_directSum_mod.2 p, (b · ()), mem_directSum_mod.2 q, funext fun i => congrFun (e i) ()⟩

theorem len_directSum (w : ∀ i, M i ≲ N i) : len (directSum₄ M) (directSum₄ N) = ∑ i, len (M i) (N i) :=
  len_sum (Mat.isSum_pull (fun i (_ : Unit) => i) (Equiv.sigmaPUnit ι).bijective) w

variable [SteinbergRankThree.Datum]

open Classical in
def each (ι : Type) [Fintype ι] (π : Bop K) : K.Map ι ι := Bop.toMap (.diagonal fun _ => π)

theorem each_apply (π : Bop K) (x i) : sub.onMap (each ι π) x i = sub.onMap (Bop.val π) (fun _ => x i) () := by
  rw [each, Bop.onMap_toMap_apply, sum_eq_single i] <;> simp +contextual [Matrix.diagonal_apply, eq_comm]

theorem preact_each (π : Bop K) (M : ι → K.Mod Unit) : (each ι π).submodulePreimage (directSum₄ M) = directSum₄ fun i => (Bop.val π).submodulePreimage (M i) := by
  ext; simp only [mem_preact, mem_directSum_mod, each_apply]

theorem act_each (π : Bop K) (M : ι → K.Mod Unit) : (each ι π).act (directSum₄ M) = directSum₄ fun i => (Bop.val π).act (M i) := by
  refine le_antisymm (act_le_iff.2 (by rw [preact_each]; exact directSum_mod_mono fun _ => act_le_iff.1 le_rfl)) fun x m => ?_
  choose a p e using fun i => (mem_act _).1 (mem_directSum_mod.1 m i)
  exact (mem_act _).2 ⟨(a · ()), mem_directSum_mod.2 p, funext fun i => (each_apply ..).trans (congrFun (e i) ())⟩

theorem len_preact (a : K.Map ι κ) (X : K.Mod ι) (Z : K.Mod κ) (w : a.act X ≲ Z) : len X (a.submodulePreimage Z) = len (a.act X) Z := by
  have u : X ≲ a.submodulePreimage Z := let ⟨t, h⟩ := w; ⟨t, act_le_iff.1 (by simpa)⟩
  have k : sub a.ker ≤ a.submodulePreimage Z := by simpa [preact_act] using (le_sup_right.trans (preact_act a ⊥).ge).trans (preact_mono a (by simp : a.act ⊥ ≤ Z))
  rw [← len_inf (a.act X), ← act_inf_preact, len_act_act a X (X ⊓ a.submodulePreimage Z)]
  exact len_congr_right (le_antisymm (le_inf inf_le_left le_sup_left) (inf_le_inf_left _ (sup_le inf_le_right k)))

theorem len_eq_sum (X : K.Mod ι) {F : ℕ → K.Mod ι} (h : Antitone F) (l : X ≤ F 0) (w : ∀ k, X ≲ F k) (L : ℕ) :
    len X (F L) = ∑ k ∈ range L, len (X ⊓ F k) (F (k + 1)) := by
  induction L with
  | zero => simp [len_of_le l]
  | succ L e => rw [sum_range_succ, ← e, len_eq_of_le_right X (h L.le_succ) (w _)]

namespace Ring.Matrix
variable {n : ℕ} {A : Stokes.Ring n} (a : A.Matrix) (v : A.B →+* Bop K) {M N : Divisor n → K.Mod Unit}

def divisors : Set (Divisor n) := Set.range a.source ∪ Set.range a.target

theorem finite_divisors : a.divisors.Finite := (Set.finite_range _).union (Set.finite_range _)

def size : ℝ := ∑ j, (a.source j).volume + ∑ i, (a.target i).volume

theorem _root_.SteinbergForms.Filling.Stokes.volume_nonneg (D : Divisor n) : 0 ≤ D.volume := by unfold Divisor.volume; positivity
theorem size_nonneg : 0 ≤ a.size := add_nonneg (sum_nonneg fun _ _ => volume_nonneg _) (sum_nonneg fun _ _ => volume_nonneg _)

def goal (M : Divisor n → K.Mod Unit) : K.Mod a.ι := directSum₄ fun i => M (a.target i)

def image (M : Divisor n → K.Mod Unit) : K.Mod a.ι := (Bop.toMap (a.entry.map v)).act (directSum₄ fun j => M (a.source j))

theorem goal_mono (h : ∀ D ∈ a.divisors, M D ≤ N D) : a.goal M ≤ a.goal N := directSum_mod_mono fun i => h _ (.inr ⟨i, rfl⟩)
theorem image_mono (h : ∀ D ∈ a.divisors, M D ≤ N D) : a.image v M ≤ a.image v N := act_mono _ (directSum_mod_mono fun i => h _ (.inl ⟨i, rfl⟩))

theorem image_congr (h : ∀ D ∈ a.divisors, M D = N D) : a.image v M = a.image v N :=
  (a.image_mono v fun D m => (h D m).le).antisymm (a.image_mono v fun D m => (h D m).ge)

theorem goal_bounded (h : ∀ D, M D ≲ ball 0) : a.goal M ≲ ball 0 := directSum_bounded fun _ => h _
theorem image_bounded (h : ∀ D, M D ≲ ball 0) : a.image v M ≲ ball 0 := ((directSum_bounded fun _ => h _).act _).trans (Bop.act_toMap_within _)

theorem goal_sup (M N : Divisor n → K.Mod Unit) : a.goal (M ⊔ N) = a.goal M ⊔ a.goal N := directSum_mod_sup ..
theorem goal_inf (M N : Divisor n → K.Mod Unit) : a.goal (M ⊓ N) = a.goal M ⊓ a.goal N := directSum_mod_inf ..
@[simp] theorem goal_ball (t) : a.goal (fun _ => (ball t : K.Mod Unit)) = ball t := directSum_ball t
theorem image_sup (M N) : a.image v (M ⊔ N) = a.image v M ⊔ a.image v N := by simp [image, directSum_mod_sup, act_sup]
theorem goal_twist (t) (M : Divisor n → K.Mod Unit) : a.goal (fun D => twist t (M D)) = twist t (a.goal M) := (twist_directSum ..).symm
theorem image_twist (t M) : a.image v (fun D => twist t (M D)) = twist t (a.image v M) := by simp [image, ← twist_directSum]

theorem goal_act (π : Bop K) (M : Divisor n → K.Mod Unit) : a.goal (fun D => (Bop.val π).act (M D)) = (each _ π).act (a.goal M) := (act_each ..).symm

theorem image_act {π : Bop K} (h : ∀ b, Commute π (v b)) (M) : a.image v (fun D => (Bop.val π).act (M D)) = (each _ π).act (a.image v M) := by
  simp only [image, ← act_each, ← act_comp, each, ← Bop.toMap_mul]
  congr 2; ext i j : 1; simpa using (h _).symm.eq

def _root_.SteinbergForms.Filling.Stokes.Ring.Keeps (A : Stokes.Ring n) (v : A.B →+* Bop K) (M : Divisor n → K.Mod Unit) : Prop :=
  ∀ {D E a}, a ∈ A.sec (E - D) → (Bop.val (v a)).act (M D) ≤ M E

theorem image_le_goal (h : A.Keeps v M) : a.image v M ≤ a.goal M := fun _ k => by
  obtain ⟨x, m, rfl⟩ := (mem_act _).1 k
  refine mem_directSum_mod.2 fun i => ?_
  convert sum_mem (t := univ) (f := fun j => sub.onMap (Bop.val (v (a.entry i j))) fun _ => x j) fun j _ =>
    h (a.mem i j) ((mem_act _).2 ⟨_, mem_directSum_mod.1 m j, rfl⟩)
  simp [Bop.onMap_toMap_apply]

variable {c θ : ℝ}

theorem len_goal_le (p : 0 ≤ c) (w : ∀ D, M D ≲ ball 0) (h : ∀ D ∈ a.divisors, len (M D) (N D ⊔ ball θ) ≤ c * D.volume) :
    len (a.goal M) (a.goal N ⊔ ball θ) ≤ c * a.size := by
  rw [goal, goal, ← directSum_ball, ← directSum_mod_sup, len_directSum (by within), size, mul_add, mul_sum _ _ c, mul_sum]
  exact le_add_of_nonneg_of_le (sum_nonneg fun _ _ => mul_nonneg p (volume_nonneg _)) (sum_le_sum fun i _ => h _ (.inr ⟨i, rfl⟩))

theorem len_image_le (b : A.Keeps v fun _ => ball 0) (p : 0 ≤ c) (w : ∀ D, M D ≲ ball 0)
    (h : ∀ D ∈ a.divisors, len (M D) (N D ⊔ ball θ) ≤ c * D.volume) : len (a.image v M) (a.image v N ⊔ ball θ) ≤ c * a.size := by
  have l : a.image v (fun _ => ball θ) ≤ ball θ := by simpa [← image_twist] using (twist θ).mono (a.image_le_goal v b)
  have u : directSum₄ (fun j => M (a.source j)) ≲ directSum₄ fun j => N (a.source j) ⊔ ball θ := directSum_within_directSum (by within)
  refine (len_mono_right _ ((a.image_sup v N fun _ => ball θ).trans_le (sup_le_sup_left l _)) (u.act _)).trans ((len_act_le _ _ _ u).trans ?_)
  rw [len_directSum (by within), size, mul_add, mul_sum, mul_sum]
  exact le_add_of_le_of_nonneg (sum_le_sum fun i _ => h _ (.inl ⟨i, rfl⟩)) (sum_nonneg fun _ _ => mul_nonneg p (volume_nonneg _))

end Ring.Matrix
end SteinbergForms.Filling.Stokes
