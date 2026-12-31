import Gln.GaussianModel.Foundations.Slopes.TensorSlopes02

noncomputable section
namespace GaussianFoundations.Rules.Convex
open Finset
variable {L : Lin} [World L] {A B P : ℕ → L.Sub Unit} {D Q X X' Y Y' : L.Sub Unit} {S : Set Site} {M : ℕ} {h : ℝ}

def cost (M : ℕ) (A : ℕ → L.Sub Unit) (X : L.Sub Unit) : ℝ := ∑ i ∈ range M, exc X (A i)

def count (M : ℕ) (P : ℕ → L.Sub Unit) (D X : L.Sub Unit) : ℝ := ∑ l ∈ range M, exc (X ⊓ P l) D

theorem cost_defect_nonneg₂ (M A) (X : L.Sub Unit) : 0 ≤ cost M A X := sum_nonneg fun _ _ => exc_nonneg ..
theorem count_nonneg (M P D) (X : L.Sub Unit) : 0 ≤ count M P D X := sum_nonneg fun _ _ => exc_nonneg ..
theorem cost_defect_mono₂ (M A) (l : X ≤ Y) : cost M A X ≤ cost M A Y := sum_le_sum fun _ _ => excess_mono₃ l le_rfl

theorem cost_defect_comparison (M A) (X X' : L.Sub Unit) : cost M A X - cost M A (X ⊓ X') = ∑ i ∈ range M, (exc X X' - exc (X ⊓ A i) X') := by
  rw [cost, cost, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by simp only [excess_eq_rank_sub_rank_inf₂, inf_right_comm X X']; ring

theorem exc_eq_exc_inf_add_exc (l : Q ⊓ D ≤ X) : exc Q D = exc (Q ⊓ X) D + exc Q X := by
  simp only [excess_eq_rank_sub_rank_inf₂, inf_right_comm Q X, inf_eq_left.2 l]; ring

theorem excess_product (x : On S X) (x' : On S X') (y : On Sᶜ Y) (y' : On Sᶜ Y') : exc (X ⊓ Y) (X' ⊔ Y') = exc X X' * exc Y Y' := by
  have i {X Y : L.Sub Unit} (x : On S X := by in_class) (y : On Sᶜ Y := by in_class) : Indep X Y := On.indep_compl x y
  have e : X ⊓ Y ⊔ (X' ⊔ Y') = (Y' ⊔ (X ⊔ X') ⊓ (Y ⊔ Y')) ⊔ X' := by
    rw [Indep.sup_inf (i x) (i x'), Indep.inf_sup (i x y) (i x y')]; apply le_antisymm <;> order
  have f : (Y' ⊔ (X ⊔ X') ⊓ (Y ⊔ Y')) ⊓ X' = X' ⊓ (Y ⊔ Y') := by apply le_antisymm <;> order
  have g : Y' ⊓ ((X ⊔ X') ⊓ (Y ⊔ Y')) = (X ⊔ X') ⊓ Y' := by apply le_antisymm <;> order
  have a := rk_sup_add_inf (Y' ⊔ (X ⊔ X') ⊓ (Y ⊔ Y')) X'
  have b := rk_sup_add_inf Y' ((X ⊔ X') ⊓ (Y ⊔ Y'))
  rw [f, (i x' (Class.sup _ y y')).rk_inf] at a
  rw [g, (i (Class.sup _ x x') y').rk_inf, (i (Class.sup _ x x') (Class.sup _ y y')).rk_inf] at b
  rw [exc, exc, exc, e, (i x' y').rk_sup]; linarith

theorem product (M) (x : On S X) (x' : On S X') (y : On Sᶜ Y) (y' : On Sᶜ Y') (a : ∀ i, On S (A i)) (b : ∀ i, On Sᶜ (B i))
    (le : ∀ i j, A i ⊓ B j ≤ P (i + j)) :
    M * exc X X' * exc Y Y' - exc Y Y' * (cost M A X - cost M A (X ⊓ X')) - exc X X' * (cost M B Y - cost M B (Y ⊓ Y')) ≤
      count M P (X' ⊔ Y') (X ⊓ Y) := by
  let U k := (range k).sup fun i => X ⊓ A i
  have succ k : U (k + 1) = X ⊓ A k ⊔ U k := by simp [U, range_add_one]
  let n i := exc (X ⊓ A i) (U i ⊔ X')
  have total k : ∑ i ∈ range k, n i = exc (U k) X' :=
    sum_range_induction _ (fun k => exc (U k) X') (by simp [U]) _ fun k _ => by simp only [n, exc, succ, sup_assoc]; ring
  have stairs l : ∑ i ∈ range (l + 1), n i * exc (Y ⊓ B (l - i)) Y' ≤ exc (X ⊓ Y ⊓ P l) (X' ⊔ Y') := by
    refine (sum_le_sum fun i m => ?_).trans ((sum_range_sub' (fun i => exc (X ⊓ Y ⊓ P l) (U i ⊔ X' ⊔ Y')) _).trans_le (by simp [U]))
    have := le i (l - i)
    rw [Nat.add_sub_cancel' (mem_range_succ_iff.1 m)] at this
    rw [exc_eq_exc_inf_add_exc (D := U i ⊔ X' ⊔ Y') (X := U (i + 1) ⊔ X' ⊔ Y') (by rw [succ]; order), add_sub_cancel_right, succ,
      ← excess_product (S := S) (by in_class) (by unfold U; in_class) (by in_class) y']
    exact excess_mono₃ (by order) le_rfl
  have first : ∑ l ∈ range M, exc (X ⊓ A l) X' ≤ ∑ l ∈ range M, ∑ i ∈ range (l + 1), n i :=
    sum_le_sum fun l _ => by rw [total, succ]; exact excess_mono₃ le_sup_left le_rfl
  have pos j : 0 ≤ exc Y Y' - exc (Y ⊓ B j) Y' := sub_nonneg.2 (excess_mono₃ inf_le_left le_rfl)
  have second : ∑ l ∈ range M, ∑ i ∈ range (l + 1), n i * (exc Y Y' - exc (Y ⊓ B (l - i)) Y') ≤ exc X X' * (cost M B Y - cost M B (Y ⊓ Y')) := by
    rw [sum_range_diag_flip M fun i j => n i * (exc Y Y' - exc (Y ⊓ B j) Y'), cost_defect_comparison]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ((total M).trans_le (excess_mono₃ (by simp [U]) le_rfl)) (sum_nonneg fun j _ => pos j))
    rw [sum_mul_sum]
    exact sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg (by simp) fun j _ _ => mul_nonneg (exc_nonneg ..) (pos j)
  simp only [mul_sub, sum_sub_distrib, ← sum_mul] at second
  rw [cost_defect_comparison M A, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, count]
  linarith [sum_le_sum fun l (_ : l ∈ range M) => stairs l, mul_le_mul_of_nonneg_left first (exc_nonneg Y Y')]

theorem count_add_le (M P) (l : D ⊓ X ≤ X' ⊔ Y') : count M P D (X ⊓ X' ⊓ Y) + count M P (X' ⊔ Y') (X ⊓ Y) ≤ count M P D (X ⊓ Y) := by
  rw [count, count, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [exc_eq_exc_inf_add_exc (Q := X ⊓ Y ⊓ P i) (D := D) (X := X' ⊔ Y') (by order), add_le_add_iff_right]
  exact excess_mono₃ (by order) le_rfl

def steps (h : ℝ) (X : L.Sub Unit) (i : ℕ) : L.Sub Unit := step ⊥ X (-(i * h))

theorem steps_inf (x : Bdl X) (y : Bdl Y) (k : Indep X Y) (i j : ℕ) : steps h X i ⊓ steps h Y j ≤ steps h (X ⊓ Y) (i + j) := by
  have s := isSubbundlePair_bot x; have t := isSubbundlePair_bot y
  have p := adds_sub_sub (bundle_step s (-(i * h))) (bundle_step t (-(j * h))) (Indep.bot_left.step (Indep.bot_left.step k.symm t _).symm s _)
  rw [steps, steps, steps, Nat.cast_add, add_mul, neg_add]
  exact (p.ge (slopesGe_step s _) (slopesGe_step t _)).le_step (isSubbundlePair_bot (Bdl.inf x y)) p.isSubbundlePair_tensor bot_le (inf_le_inf (step_le s _) (step_le t _))

theorem cost_riemannSum_le_height_add (M) (x : Bdl X) (p : 0 ≤ h) : h * cost M (steps h X) X ≤ ht X + h := by
  have s := isSubbundlePair_bot x
  rw [cost, mul_sum]
  refine (sum_le_sum fun i _ => ?_).trans ((sum_range_sub' (fun i : ℕ => h1 ⊥ X (i * h - h)) M).trans_le ?_)
  · have := h0_add_le s (i * h) (i * h - h)
    rw [steps, excess_of_ge₂ (step_le s _), Nat.cast_succ, add_one_mul, add_sub_cancel_right]
    linarith [h0_sub_h1 ⊥ X (i * h), h0_sub_h1 ⊥ X (i * h - h)]
  · have := h0_sub_h1 ⊥ X (-h)
    rw [(slopesLe_bot X).h0_eq s (by simpa), ht_bot, rk_bot] at this
    rw [Nat.cast_zero, zero_mul, zero_sub]; nlinarith [h1_nonneg s (M * h - h), rk_le_one X]

end GaussianFoundations.Rules.Convex
