import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.MatrixImages

noncomputable section
namespace SteinbergForms.Filling.Stokes
open GaussianFoundations Maass RankTwoForms ValuedField Lin.Sub Finset
open SteinbergRankThree (Bop)
variable {K : Lin} [Tensor K] [ValuedField K] {θ : ℝ}

section
variable {ι : Type} [Finite ι] {N X Y : K.Mod ι}

theorem len_le_add (x : X ≲ ball 0) (y : Y ≲ ball 0) : len X (ball θ) ≤ len Y (ball θ) + len X (Y ⊔ ball θ) := by
  simpa [len_sup, add_comm] using len_triangle X (Y ⊔ ball θ) (ball θ)

theorem len_inf_ball {t : ℝ} (x : X ≲ ball 0) (p : 0 ≤ θ) : len (X ⊓ ball t) (ball (t + θ)) = len X (ball (t + θ)) - len X (ball t) := by
  rw [len_eq_of_le_right X (ball_le_ball (le_add_of_nonneg_right (a := t) p))]; ring

theorem len_inf_le_add (l : ball θ ≤ N) (x : X ≲ ball 0) (y : Y ≲ ball 0) : len (N ⊓ X) (ball θ) ≤ len (N ⊓ Y) (ball θ) + len X (Y ⊔ ball θ) := by
  refine (len_le_add (Y := N ⊓ Y) (by within) (by within)).trans (add_le_add_right ?_ _)
  rw [inf_sup_assoc_of_le _ l, inf_comm N, inf_comm N]; exact len_inf_right X (Y ⊔ ball θ) N

end
variable [SteinbergRankThree.Datum] {n : ℕ}

structure Side (A : Stokes.Ring n) (v : A.B →+* Bop K) (S : Set (Divisor n)) (c : ℝ) {W : Type} (lo hi : W → ℝ) (R : W → Divisor n → K.Mod Unit) :
    Prop where
  nonneg : 0 ≤ c
  integral : A.Keeps v fun _ => ball 0
  keeps (β) : A.Keeps v (R β)
  le_ball (β D) : R β D ≤ ball 0
  inside {s : Finset W} {γ θ} : 0 ≤ θ → (∀ β ∈ s, lo γ ≤ lo β ∧ hi β ≤ hi γ) → ∀ D ∈ S, len (s.sup R D) (R γ D ⊔ ball θ) ≤ c * θ ^ 2 * D.volume
  span {α β γ θ} : 0 ≤ θ → lo γ = lo α → hi α = lo β → hi β = hi γ → ∀ D ∈ S, len (R γ D) (R α D ⊔ R β D ⊔ ball θ) ≤ c * θ ^ 2 * D.volume
  apart {α β θ} : 0 ≤ θ → hi α = lo β → ∀ D ∈ S, len (R α D ⊓ (R β D ⊔ ball θ)) (ball θ) ≤ c * θ ^ 2 * D.volume

namespace Side
variable {A : Stokes.Ring n} {v : A.B →+* Bop K} {S : Set (Divisor n)} {c : ℝ} {W : Type} {lo hi : W → ℝ} {R : W → Divisor n → K.Mod Unit}
  (h : Side A v S c lo hi R) {a : A.Matrix} {α β γ : W} {N X X' : K.Mod a.ι}
include h

theorem bounded (β D) : R β D ≲ ball 0 := (h.le_ball β D).within
theorem sup_bounded (s : Finset W) (D) : s.sup R D ≲ ball 0 := by simp [Finset.sup_apply, h.bounded]
theorem goal_le (a : A.Matrix) (β) : a.goal (R β) ≤ ball 0 := (a.goal_mono fun D _ => h.le_ball β D).trans (a.goal_ball 0).le
theorem image_le (a : A.Matrix) (β) : a.image v (R β) ≤ a.goal (R β) := a.image_le_goal v (h.keeps β)
theorem image_le_ball (a : A.Matrix) (β) : a.image v (R β) ≤ ball 0 := (h.image_le a β).trans (h.goal_le a β)

variable (s : a.divisors ⊆ S) (p : 0 ≤ θ)
include s p

theorem image_inside {t : Finset W} (k : ∀ β ∈ t, lo γ ≤ lo β ∧ hi β ≤ hi γ) :
    len (a.image v (t.sup R)) (a.image v (R γ) ⊔ ball θ) ≤ c * θ ^ 2 * a.size :=
  a.len_image_le v h.integral (mul_nonneg h.nonneg (sq_nonneg _)) (h.sup_bounded t) fun D m => h.inside p k D (s m)

theorem add_le_sup (e : hi α = lo β) (x : X ≤ a.goal (R α)) (y : X' ≤ a.goal (R β)) :
    len X (ball θ) + len X' (ball θ) ≤ len (X ⊔ X') (ball θ) + c * θ ^ 2 * a.size := by
  have := h.goal_le a α; have := h.goal_le a β
  have k := a.len_goal_le (M := R α ⊓ (R β ⊔ fun _ => ball θ)) (N := fun _ => ball θ) (θ := θ) (mul_nonneg h.nonneg (sq_nonneg θ))
    (fun D => inf_le_left.trans_within (h.bounded α D)) fun D m => by simpa using h.apart p e D (s m)
  rw [a.goal_inf, a.goal_sup, a.goal_ball, sup_idem] at k
  linarith [len_sup_eq X X' (ball θ), len_eq_of_le_right X (le_sup_right : ball θ ≤ X' ⊔ ball θ),
    len_mono_left (inf_le_inf x (sup_le_sup_right y (ball θ))) (ball θ)]

section
variable (e₁ : lo γ = lo α) (e₂ : hi α = lo β) (e₃ : hi β = hi γ)
include e₁ e₂ e₃

theorem len_le : len (a.image v (R γ)) (ball θ) ≤ len (a.image v (R α)) (ball θ) + len (a.image v (R β)) (ball θ) + c * θ ^ 2 * a.size := by
  have := h.image_le_ball a
  have k := a.len_image_le v (N := R α ⊔ R β) h.integral (mul_nonneg h.nonneg (sq_nonneg θ)) (h.bounded γ) fun D m => h.span p e₁ e₂ e₃ D (s m)
  rw [a.image_sup] at k
  linarith [len_le_add (θ := θ) (this γ).within (sup_le (this α) (this β)).within,
    len_sup_le _ _ _ (within_ball (sup_le (this α) (this β)) θ)]

theorem le_len (l : lo ≤ hi) :
    len (a.image v (R α)) (ball θ) + len (a.image v (R β)) (ball θ) ≤ len (a.image v (R γ)) (ball θ) + 2 * (c * θ ^ 2 * a.size) := by
  classical
  have := h.image_le_ball a
  have k := h.image_inside s p (t := {α, β}) (γ := γ) (by have := l α; have := l β; grind)
  rw [sup_insert, sup_singleton, a.image_sup] at k
  linarith [len_le_add (θ := θ) (sup_le (this α) (this β)).within (this γ).within, h.add_le_sup s p e₂ (h.image_le a α) (h.image_le a β)]

theorem len_quotient (l : lo ≤ hi) :
    |len (a.image v (R γ)) (a.goal (R α) ⊔ ball θ) - len (a.image v (R β)) (ball θ)| ≤ 2 * (c * θ ^ 2 * a.size) := by
  have := h.image_le_ball a; have := h.goal_le a
  have k := a.len_image_le v (N := R α ⊔ R β) h.integral (mul_nonneg h.nonneg (sq_nonneg θ)) (h.bounded γ) fun D m => h.span p e₁ e₂ e₃ D (s m)
  have i := h.image_inside s p (t := {β}) (γ := γ) (by have := l α; grind)
  have j := h.add_le_sup s p e₂ le_rfl (h.image_le a β)
  rw [a.image_sup] at k; rw [sup_singleton] at i; rw [sup_comm] at j
  have t (X Y Z : K.Mod a.ι) (x : X ≲ Z) (y : Y ≲ Z) : len X Z ≤ len X (Y ⊔ Z) + len Y Z := by simpa using len_triangle X (Y ⊔ Z) Z
  set X := a.image v (R γ); set Y := a.image v (R β); set Z := a.goal (R α)
  have : X ≤ ball 0 := h.image_le_ball ..; have : Y ≤ ball 0 := h.image_le_ball ..; have : Z ≤ ball 0 := h.goal_le ..
  have := len_nonneg Y (X ⊔ ball θ)
  rw [abs_le]; constructor
  · linarith [len_sup_eq Y Z (ball θ), t Y X (Z ⊔ ball θ) (by within) (by within), len_mono_right Y (sup_le_sup_left (le_sup_right (a := Z) (b := ball θ)) X)]
  · linarith [t X Y (Z ⊔ ball θ) (by within) (by within), len_mono_right Y (le_sup_right (a := Z) (b := ball θ)),
      len_mono_right X (show a.image v (R α) ⊔ Y ⊔ ball θ ≤ Y ⊔ (Z ⊔ ball θ) by have : _ ≤ Z := h.image_le a α; order)]

omit h s p e₁ e₂ e₃ in
variable (a v R θ N) in
def _root_.SteinbergForms.Filling.Stokes.excess (β : W) : ℝ := len (N ⊓ a.goal (R β)) (ball θ) - len (a.image v (R β)) (ball θ)

theorem excess_add (l : lo ≤ hi) (b : ball θ ≤ N) : excess θ v R a N α + excess θ v R a N β ≤ excess θ v R a N γ + 3 * (c * θ ^ 2 * a.size) := by
  classical
  have g := h.goal_le a
  have k := a.len_goal_le (mul_nonneg h.nonneg (sq_nonneg θ)) (h.sup_bounded {α, β}) fun D m =>
    h.inside (γ := γ) p (by have := l α; have := l β; grind) D (s m)
  rw [sup_insert, sup_singleton, a.goal_sup] at k
  unfold excess
  linarith [h.len_le s p e₁ e₂ e₃, len_inf_le_add b (sup_le (g α) (g β)).within (g γ).within,
    h.add_le_sup s p e₂ (inf_le_right (a := N)) (inf_le_right (a := N)),
    len_mono_left (le_inf_sup (a := N)) _ (within_ball (inf_le_right.trans (sup_le (g α) (g β))) θ)]

end

theorem le_excess (k : lo γ ≤ lo β ∧ hi β ≤ hi γ) (b : a.image v (R γ) ⊔ ball θ ≤ N) : -(c * θ ^ 2 * a.size) ≤ excess θ v R a N β := by
  have k := h.image_inside s p (t := {β}) (γ := γ) (by simpa)
  have := h.image_le_ball a β; have := h.goal_le a β
  rw [sup_singleton] at k
  unfold excess
  linarith [len_eq_of_le_right (a.image v (R β)) (le_sup_right : ball θ ≤ a.image v (R γ) ⊔ ball θ),
    len_mono_left ((inf_le_inf (h.image_le a β) b).trans (inf_comm ..).le) (ball θ)]

variable {J : ℕ} {d : ℝ} (pos : 0 < d) (mem : ∀ β, 0 ≤ lo β ∧ lo β ≤ hi β ∧ hi β ≤ (J + 1) * d)
  (ex : ∀ x y, 0 ≤ x → x < y → y ≤ (J + 1) * d → ∃ β, lo β = x ∧ hi β = y) (e₁ : lo γ = 0) (e₂ : hi γ = (J + 1) * d)
include pos mem ex e₁ e₂

theorem sum_excess {β : ℕ → W} (k : ∀ j < J, (j + 1) * d < lo (β j) ∧ hi (β j) < (j + 2) * d) (b : a.image v (R γ) ⊔ ball θ ≤ N) :
    ∑ j ∈ range J, excess θ v R a N (β j) ≤ excess θ v R a N γ + (11 * J + 1) * (c * θ ^ 2 * a.size) := by
  have low (β) := h.le_excess s p (β := β) (by have := mem β; grind) b
  have add {α β γ} (x y z) := h.excess_add s p (α := α) (β := β) (γ := γ) x y z (fun β => (mem β).2.1) (le_sup_right.trans b)
  suffices ∀ j ≤ J, ∀ δ, lo δ = 0 → hi δ = (j + 1) * d →
    ∑ j ∈ range j, excess θ v R a N (β j) ≤ excess θ v R a N δ + (11 * j + 1) * (c * θ ^ 2 * a.size) from this J le_rfl γ e₁ e₂
  intro j; induction j with
  | zero => intro _ δ _ _; simp; linarith [low δ]
  | succ j ih =>
    intro l δ x y
    obtain ⟨k, k'⟩ := k j l
    have m := mem (β j)
    have : 0 < (j + 1) * d := by positivity
    have : (j + 1 + 1) * d ≤ (J + 1) * d := by gcongr; exact_mod_cast l
    push_cast at y
    obtain ⟨δ₁, x₁, y₁⟩ := ex 0 ((j + 1) * d) le_rfl ‹_› (by linarith)
    obtain ⟨δ₂, x₂, y₂⟩ := ex 0 (lo (β j)) le_rfl (by linarith) (by linarith)
    obtain ⟨δ₃, x₃, y₃⟩ := ex 0 (hi (β j)) le_rfl (by linarith) m.2.2
    obtain ⟨g₁, u₁, v₁⟩ := ex _ _ (by linarith) k (by linarith)
    obtain ⟨g₂, u₂, v₂⟩ := ex (hi (β j)) (hi δ) (by linarith) (by linarith) (mem δ).2.2
    rw [sum_range_succ]; push_cast
    linarith [ih (by omega) δ₁ x₁ y₁, low g₁, low g₂, add (x₂.trans x₁.symm) (y₁.trans u₁.symm) (v₁.trans y₂.symm),
      add (x₃.trans x₂.symm) y₂ y₃.symm, add (x.trans x₃.symm) (y₃.trans u₂.symm) v₂]

theorem strict (L : ℕ) (α : ℕ → W) {β : ℕ → ℕ → W} (k : ∀ k < L, ∀ j < J, (j + 1) * d < lo (β j k) ∧ hi (β j k) < (j + 2) * d) :
    ∑ j ∈ range J, ∑ k ∈ range L, excess θ v R a (twist (-(k * θ)) (a.image v (R (α j)))) (β j k) ≤
      len (a.image v (R γ)) (ball (L * θ)) - L * len (a.image v (R γ)) (ball θ) + L * (L + 11 * J + 1) * (c * θ ^ 2 * a.size) := by
  classical
  let t := insert γ ((range J).image α)
  let Z := a.image v (t.sup R)
  have z : Z ≤ ball 0 := (a.image_mono v (N := fun _ => ball 0) (by simp [Finset.sup_apply, h.le_ball])).trans
    ((a.image_le_goal v h.integral).trans (a.goal_ball 0).le)
  have le {β} (m : β ∈ t) : a.image v (R β) ≤ Z := a.image_mono v fun D _ => le_sup (f := R) m D
  have one (i) (m : i ∈ range L) : ∑ j ∈ range J, excess θ v R a (twist (-(i * θ)) (a.image v (R (α j)))) (β j i) ≤
      len (Z ⊓ ball (i * θ)) (ball ((i + 1 : ℕ) * θ)) + ((11 * J + 1) * (c * θ ^ 2 * a.size) - len (a.image v (R γ)) (ball θ)) := by
    let N := twist (-(i * θ)) Z ⊓ ball 0 ⊔ ball θ
    have n : N ≲ ball θ := by unfold N; within
    have e : len N (ball θ) = len (Z ⊓ ball (i * θ)) (ball ((i + 1 : ℕ) * θ)) := by rw [len_sup, ← len_twist (i * θ) (twist (-(i * θ)) Z ⊓ ball 0) (ball θ)]; simp [add_mul]
    have := h.sum_excess s p pos mem ex e₁ e₂ (k i (mem_range.1 m)) (N := N) (sup_le_sup_right
      (le_inf ((le (mem_insert_self ..)).trans (le_twist _ (neg_nonpos.2 (by positivity)))) (h.image_le_ball a γ)) _)
    refine (sum_le_sum fun j m => sub_le_sub_right (len_mono_left (le_inf (le_sup_of_le_left (inf_le_inf ((twist _).mono
      (le (mem_insert_of_mem (mem_image_of_mem _ m)))) (h.goal_le ..))) inf_le_right) _ (inf_le_left.trans_within n)) _).trans (this.trans ?_)
    unfold excess; linarith [len_mono_left (inf_le_left (b := a.goal (R γ))) _ n]
  have := sum_le_sum one
  rw [sum_add_distrib, ← len_eq_sum Z (F := fun i => ball (i * θ)) (fun _ _ _ => by dsimp; gcongr) (by simpa) fun _ => within_ball z _,
    sum_const, card_range, nsmul_eq_mul, sum_comm] at this
  linarith [len_le_add (θ := L * θ) z.within (h.image_le_ball a γ).within,
    h.image_inside s (θ := L * θ) (by positivity) (t := t) (γ := γ) fun β _ => by have := mem β; grind]

end Side
end SteinbergForms.Filling.Stokes
