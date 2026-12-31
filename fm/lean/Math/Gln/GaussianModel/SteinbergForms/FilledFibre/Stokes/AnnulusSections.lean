import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.ApproximateIndependence

noncomputable section
namespace SteinbergForms.Filling.Stokes
open GaussianFoundations Maass RankTwoForms ValuedField Lin.Sub Finset Matrix
open SteinbergRankThree (Bop)
variable [SteinbergRankThree.Datum] {n : ℕ}

structure BaseWeightSlopes (w : ℝ) where
  (lo hi : Fin 2 → ℝ)
  mem (i) : 0 ≤ lo i ∧ lo i < hi i ∧ hi i ≤ w

structure AnnulusSectionReading (A : Stokes.Ring n) (H : Matrix (Fin 2) (Fin 2) ℝ) (w : ℝ) where
  K : Lin
  [tensor : Tensor K]
  [valued : ValuedField K]
  value : A.B →+* Bop K
  value_power (t) : value (A.pw t) = (Bop.power K t).1
  π : Fin 2 → Bop K
  commute (i b) : Commute (π i) (value b)
  T : BaseWeightSlopes w → Divisor n → K.Mod Unit
  keeps (β) : A.Keeps value (T β)
  bounded (β D) : T β D ≲ ball 0

namespace AnnulusSectionReading
attribute [instance] tensor valued
variable {A : Stokes.Ring n} {H : Matrix (Fin 2) (Fin 2) ℝ} {w : ℝ} (X : AnnulusSectionReading A H w) (β : BaseWeightSlopes w) (a : A.Matrix) {s s' : Fin 2 → ℝ} {θ : ℝ}

def read (i : Fin 2) (β : BaseWeightSlopes w) (D : Divisor n) : X.K.Mod Unit := twist (-(H *ᵥ β.hi) i) ((Bop.val (X.π i)).act (X.T β D))

def cut (s : Fin 2 → ℝ) (D : Divisor n) : X.K.Mod Unit := X.T β D ⊓ inter fun i => (Bop.val (X.π i)).submodulePreimage (ball ((H *ᵥ β.hi) i + s i))

theorem le_cut {M D} : M ≤ X.cut β s D ↔ M ≤ X.T β D ∧ ∀ i, (Bop.val (X.π i)).act M ≤ ball ((H *ᵥ β.hi) i + s i) := by
  simp only [cut, le_inf_iff, act_le_iff]
  exact and_congr_right' ⟨fun h i _ m => Lin.Sub.mem_inter.1 (h m) i, fun h _ m => Lin.Sub.mem_inter.2 (h · m)⟩

theorem cut_le (s D) : X.cut β s D ≤ X.T β D := inf_le_left
theorem act_cut (s D i) : (Bop.val (X.π i)).act (X.cut β s D) ≤ ball ((H *ᵥ β.hi) i + s i) := ((X.le_cut β).1 le_rfl).2 i

theorem twist_cut_le (p : 0 ≤ θ) (l : ∀ i, s' i ≤ s i + θ) (D) : twist θ (X.cut β s D) ≤ X.cut β s' D :=
  (X.le_cut β).2 ⟨(twist_le _ p).trans (X.cut_le ..), fun i => by grw [act_twist, X.act_cut, twist_ball]; exact ball_le_ball (by linarith [l i])⟩

theorem cut_anti (l : s' ≤ s) (D) : X.cut β s D ≤ X.cut β s' D := by simpa using X.twist_cut_le β (s := s) (s' := s') le_rfl (fun i => by simpa using l i) D

theorem keeps_cut (b : A.Keeps X.value fun _ => ball 0) (s) : A.Keeps X.value (X.cut β s) := fun m =>
  (X.le_cut β).2 ⟨(act_mono _ (X.cut_le ..)).trans (X.keeps β m), fun i => by
    grw [← act_mul, ← _root_.map_mul, (X.commute ..).eq, _root_.map_mul, act_mul, X.act_cut, act_ball]
    simpa using (twist _).mono (b m)⟩

def view (i : Fin 2) (t : ℝ) (Z : X.K.Mod a.ι) : X.K.Mod a.ι := twist (-((H *ᵥ β.hi) i + t)) ((each _ (X.π i)).act Z)

theorem view_bounded {Z : X.K.Mod a.ι} (l : Z ≤ a.goal (X.cut β s)) (i t) : X.view β a i t Z ≲ ball 0 := twist_within_iff.2 <|
  ((l.trans_within (a.goal_bounded fun D => (X.cut_le β s D).trans_within (X.bounded ..))).act _).trans (Bop.act_toMap_within _)

theorem view_mono (i t) : Monotone (X.view β a i t) := fun _ _ l => (twist _).mono (act_mono _ l)

theorem cut_within (s s') : a.goal (X.cut β s) ≲ a.goal (X.cut β s') :=
  let ⟨t, h⟩ := Finite.exists_le (s' - s)
  directSum_within_directSum fun _ => ⟨_, X.twist_cut_le β (abs_nonneg t) (fun i => sub_le_iff_le_add'.1 ((h i).trans (le_abs_self t))) _⟩

theorem len_layer {Z : X.K.Mod a.ι} (l : Z ≤ a.goal (X.cut β s)) (i) :
    len Z (a.goal (X.cut β (s + Pi.single i θ))) = len (X.view β a i (s i) Z) (ball θ) := by
  have z := twist_within_iff.1 (X.view_bounded β a l i 0)
  rw [view, len_twist_left _ _ _ (z.trans (ball_within_ball 0 θ)), neg_neg, twist_ball, add_assoc, ← len_preact _ _ _ (by within), ← directSum_ball, preact_each]
  refine len_congr_right (Lin.Sub.ext fun x => and_congr_right fun m => ?_)
  have := l m
  change x ∈ directSum₄ _ ↔ x ∈ directSum₄ _
  simp only [Ring.Matrix.goal, cut, mem_directSum_mod, Lin.Sub.mem_inf, Lin.Sub.mem_inter] at this ⊢
  refine forall_congr' fun u => ⟨fun h => by simpa using h.2 i, fun h => ⟨(this u).1, fun j => ?_⟩⟩
  obtain rfl | e := eq_or_ne j i
  exacts [by simpa using h, by simpa [e] using (this u).2 j]

theorem len_layer_sup {Z M : X.K.Mod a.ι} (l : Z ≤ a.goal (X.cut β s)) (m : M ≤ a.goal (X.cut β s)) (i) :
    len Z (M ⊔ a.goal (X.cut β (s + Pi.single i θ))) = len (X.view β a i (s i) Z) (X.view β a i (s i) M ⊔ ball θ) := by
  have e := len_sup_eq Z M _ ((sup_le l m).trans_within (X.cut_within β a s (s + Pi.single i θ)))
  have := X.view_bounded β a l i (s i); have := X.view_bounded β a m i (s i)
  rw [X.len_layer β a m, X.len_layer β a (sup_le l m), show X.view β a i (s i) (Z ⊔ M) = X.view β a i (s i) Z ⊔ X.view β a i (s i) M by
    simp [view, act_sup]] at e
  linarith [len_sup_eq (X.view β a i (s i) Z) (X.view β a i (s i) M) (ball θ)]

structure Lowers (s : Fin 2 → ℝ) (γ : BaseWeightSlopes w) : Prop where
  height : H *ᵥ γ.hi = H *ᵥ β.hi + s
  cut_eq : ∀ D ∈ a.divisors, X.cut β s D = X.T γ D

theorem image_read (i) : a.image X.value (X.read i β) = twist (-(H *ᵥ β.hi) i) ((each _ (X.π i)).act (a.image X.value (X.T β))) := by
  rw [← a.image_act _ (X.commute i), ← a.image_twist]; rfl

variable {X β a} in
theorem Lowers.image {γ} (h : X.Lowers β a s γ) (i) : a.image X.value (X.read i γ) = X.view β a i (s i) (a.image X.value (X.cut β s)) := by
  rw [image_read, h.height, a.image_congr _ h.cut_eq]; rfl

variable {X β a} in
theorem Lowers.goal {γ} (h : X.Lowers β a s γ) (i) : a.goal (X.read i γ) = X.view β a i (s i) (a.goal (X.cut β s)) := by
  rw [view, ← a.goal_act, ← a.goal_twist]
  exact congrArg directSum₄ (funext fun j => by rw [read, h.height, ← h.cut_eq _ (.inr ⟨j, rfl⟩)]; rfl)

variable (b : A.Keeps X.value fun _ => ball 0) (L : ℕ) (pos : 0 ≤ θ)

def module : A.Module where
  K := X.K
  value := X.value
  value_power := X.value_power
  steps := L
  step p k := X.cut β (Pi.single p (k * θ)) ⊔ X.cut β (Pi.single (1 - p) (L * θ))
  antitone _ _ _ _ := sup_le_sup_right (X.cut_anti β (Pi.single_le_single.2 (by gcongr))) _
  top := by funext D; simp only [Nat.cast_zero, zero_mul, Pi.single_zero, Pi.sup_apply,
    sup_of_le_left (X.cut_anti β (Pi.single_nonneg.2 (by positivity : 0 ≤ L * θ)) D)]
  bot := sup_comm ..
  bounded _ _ _ := (sup_le (X.cut_le ..) (X.cut_le ..)).trans_within (X.bounded ..)
  act_le _ _ m := (act_sup ..).trans_le (sup_le_sup (X.keeps_cut β b _ m) (X.keeps_cut β b _ m))

theorem len_module (p k l) : (X.module β b L pos).len a p k l =
    len (a.image X.value (X.cut β (Pi.single p (k * θ)))) (a.goal (X.cut β (Pi.single (1 - p) (L * θ))) ⊔ a.goal (X.cut β (Pi.single p (l * θ)))) := by
  change len (a.image X.value (_ ⊔ _)) (a.goal (_ ⊔ _)) = _
  rw [a.image_sup, a.goal_sup, len_sup_of_le (le_sup_of_le_right (a.image_le_goal _ (X.keeps_cut β b _))), sup_comm]

variable {X β a L} {p : Fin 2}

theorem len_step {γ γ'} {k : ℕ} (h : X.Lowers β a (Pi.single p (k * θ)) γ) (h' : X.Lowers β a (Pi.single p (k * θ) + Pi.single (1 - p) (L * θ)) γ') :
    (X.module β b L pos).len a p k (k + 1) = len (a.image X.value (X.read p γ)) (a.goal (X.read p γ') ⊔ ball θ) := by
  have l := a.image_le_goal _ (X.keeps_cut β b (Pi.single p (k * θ)))
  have z (i) (k : ℕ) : (0 : Fin 2 → ℝ) ≤ Pi.single i (k * θ) := Pi.single_nonneg.2 (by positivity)
  have e : X.cut β (Pi.single p (k * θ) + Pi.single (1 - p) (L * θ)) = X.cut β (Pi.single p (k * θ)) ⊓ X.cut β (Pi.single (1 - p) (L * θ)) :=
    le_antisymm (le_inf (X.cut_anti β (le_add_of_nonneg_right (z _ _))) (X.cut_anti β (le_add_of_nonneg_left (z _ _)))) fun D =>
      (X.le_cut β).2 ⟨inf_le_left.trans (X.cut_le ..), fun i => by
        by_cases e : i = p
        exacts [(act_mono _ inf_le_left).trans ((X.act_cut ..).trans (by fin_cases p <;> simp [e])),
          (act_mono _ inf_le_right).trans ((X.act_cut ..).trans (by simp [e]))]⟩
  rw [len_module, h.image, h'.goal, Pi.add_apply, Pi.single_eq_of_ne (by fin_cases p <;> simp : p ≠ 1 - p), add_zero, e, a.goal_inf,
    ← X.len_layer_sup β a l inf_le_left, inf_sup_assoc_of_le _ (a.goal_mono fun _ _ => X.cut_anti β (by simpa) _), inf_comm, len_inf_of_le l,
    ← Pi.single_add, Nat.cast_succ, add_one_mul]

theorem len_total {γ γ' : ℕ → BaseWeightSlopes w} (h : ∀ k < L, X.Lowers β a (Pi.single p (k * θ)) (γ k))
    (h' : ∀ k < L, X.Lowers β a (Pi.single p (k * θ) + Pi.single (1 - p) (L * θ)) (γ' k)) : (X.module β b L pos).len a p 0 L ≤
      ∑ k ∈ range L, (len (twist (-(k * θ)) (a.image X.value (X.read p β)) ⊓ a.goal (X.read p (γ k))) (ball θ) -
        len (a.image X.value (X.read p (γ' k))) (ball θ)) := by
  let F (k : ℕ) := a.goal (X.cut β (Pi.single p (k * θ)))
  let Z s := a.image X.value (X.cut β s)
  have z (i) (k : ℕ) : (0 : Fin 2 → ℝ) ≤ Pi.single i (k * θ) := Pi.single_nonneg.2 (by positivity)
  have le {s t} (l : s ≤ t) : Z t ≤ Z s := a.image_mono _ fun _ _ => X.cut_anti β l _
  have g (s) : Z s ≤ _ := a.image_le_goal _ (X.keeps_cut β b s)
  have v (s k) : Z s ≲ F k := (g s).trans_within (X.cut_within ..)
  have e {s} (l : 0 ≤ s) : len (Z s) (F L) = ∑ k ∈ range L, len (X.view β a p (k * θ) (Z s ⊓ F k)) (ball θ) := by
    rw [len_eq_sum (F := F) _ (fun _ _ _ => a.goal_mono fun _ _ => X.cut_anti β (Pi.single_le_single.2 (by gcongr)) _)
      (by simpa [F] using (le l).trans (g 0)) (v s)]
    exact sum_congr rfl fun k _ => by simpa [F, add_mul, Pi.single_add] using X.len_layer (θ := θ) β a (inf_le_right : Z s ⊓ F k ≤ _) p
  let u : Fin 2 → ℝ := Pi.single (1 - p) (L * θ)
  have := len_eq_of_le_left (le (z (1 - p) L)) (F L) (v ..)
  rw [len_module, Nat.cast_zero, zero_mul, Pi.single_zero]
  refine (len_mono_right (Z 0) (sup_le_sup_right (g u) (F L)) ((v ..).trans_le le_sup_right)).trans ?_
  rw [eq_sub_of_add_eq this.symm, e le_rfl, e (z _ _), ← sum_sub_distrib]
  refine sum_le_sum fun k m => ?_
  rw [mem_range] at m
  rw [(h k m).goal, (h' k m).image, image_read, twist_twist, ← neg_add_rev, Pi.add_apply, Pi.single_eq_of_ne (by fin_cases p <;> simp : p ≠ 1 - p),
    add_zero, Pi.single_eq_same]
  exact sub_le_sub (len_mono_left (le_inf (X.view_mono β a _ _ (inf_le_left.trans (a.image_mono _ fun _ _ => X.cut_le ..))) (X.view_mono β a _ _ inf_le_right)) _
    (inf_le_right.trans_within ((X.view_bounded β a le_rfl ..).trans (by simp)))) (len_mono_left (X.view_mono β a _ _ (le_inf
      (le (le_add_of_nonneg_left (z _ _))) ((le (le_add_of_nonneg_right (z _ _))).trans (g _)))) _ ((X.view_bounded β a inf_le_right ..).trans (by simp)))

end AnnulusSectionReading

namespace Ring.Module
variable {A : Stokes.Ring n} (Q : A.Module) (a : A.Matrix) {θ : ℝ} (h : ∀ p k D, twist θ (Q.step p k D) ≤ Q.step p (k + 1) D)
include h

theorem within (p k) : a.image Q.value (Q.step p 0) ≲ a.goal (Q.step p k) := by
  induction k with
  | zero => exact (a.image_le_goal _ (Q.act_le p 0)).within
  | succ k w => exact w.trans (directSum_within_directSum fun _ => ⟨θ, h ..⟩)

theorem len_eq (p L) : Q.len a p 0 L =
    ∑ k ∈ range L, ValuedField.len (a.image Q.value (Q.step p 0) ⊓ a.goal (Q.step p k)) (a.goal (Q.step p (k + 1))) :=
  len_eq_sum _ (F := fun k => a.goal (Q.step p k)) (fun _ _ l => a.goal_mono fun D _ => Q.antitone p l D) (a.image_le_goal _ (Q.act_le p 0))
    (Q.within a h p) L

theorem sum_le (p L) : ∑ k ∈ range L, Q.len a p k (k + 1) ≤ Q.len a p 0 L := by
  rw [Q.len_eq a h]
  exact sum_le_sum fun k _ => len_mono_left (le_inf (a.image_mono _ fun D _ => Q.antitone p k.zero_le D) (a.image_le_goal _ (Q.act_le p k))) _
    (inf_le_left.trans_within (Q.within a h p _))

end Ring.Module
end SteinbergForms.Filling.Stokes
