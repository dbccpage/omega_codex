import Gln.GaussianModel.Foundations.Motives.FlagGeometry.Moments

noncomputable section
namespace GaussianFoundations.Motives.RampLaws
open GaussianFoundations.Flag MeasureTheory Set
variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] (y z : Flag α) {A B : α} (c : ℝ)

theorem meanOn_shift (A : α) : (y.shift c).meanOn A = y.meanOn A + c * rk A := by simpa using pair_shift_left y (ind A) c

theorem meanOn_sub_le (l : A ≤ B) : y.meanOn B - y.meanOn A ≤ z.meanOn B - z.meanOn A + c * (rk B - rk A) + excess y z c := by
  have i (y : Flag α) := (integrates_meanOn y B).sub (integrates_meanOn y A)
  have := (i (y.shift (-c))).le ((i z).add (integrates_excess y z c)) fun t => by
    have a := rectangle (le_sup_left : y (t + c) ≤ _ ⊔ z t) l
    have b := rectangle (le_sup_right : z t ≤ y (t + c) ⊔ _) (le_top (a := B))
    simp only [shift_apply, sub_neg_eq_add, exc, inf_top_eq] at b ⊢
    linarith [rk_mono (inf_le_inf_right A (le_sup_right : z t ≤ y (t + c) ⊔ _))]
  simp only [meanOn_shift] at this; linarith

theorem meanOn_apply_eq_mul_rk_add_excess : y.meanOn (y c) = c * rk (y c) + excess y 0 c := by
  have := (integrates_meanOn (y.shift (-c)) (y c)).unique (integrates_excess y 0 c) fun t => by
    by_cases h : t ≤ 0
    · simp [h, Flag.zero_apply, y.step_le (show t + c ≤ c by linarith), exc]
    · simp [h, Flag.zero_apply, y.step_le (show c ≤ t + c by linarith)]
  rw [meanOn_shift] at this; linarith

theorem excess_swap : excess y z c - excess z y (-c) = y.mean - z.mean - rk (⊤ : α) * c := by
  rw [excess_eq, excess_eq, dist_comm, ← dist_shift _ _ c]; simp; ring

theorem dist_eq_excess : dist y z = excess y z 0 + excess z y 0 := by simp [excess_eq, dist_comm z]; ring

theorem meanOn_supermodular (A B : α) : y.meanOn A + y.meanOn B ≤ y.meanOn (A ⊔ B) + y.meanOn (A ⊓ B) :=
  ((integrates_meanOn y A).add (integrates_meanOn y B)).le ((integrates_meanOn y _).add (integrates_meanOn y _)) fun t => by
    have e := rk_sup_add_inf (y t ⊓ A) (y t ⊓ B)
    rw [← inf_inf_distrib_left] at e
    split_ifs <;> linarith [rk_sup_add_inf A B, rk_mono (le_inf_sup (a := y t) (b := A) (c := B))]

theorem abs_meanOn_sub_le_dist (A : α) : |y.meanOn A - z.meanOn A| ≤ dist y z := by
  have a := meanOn_sub_le y z 0 (bot_le (a := A))
  have b := meanOn_sub_le z y 0 (bot_le (a := A))
  simp only [meanOn_bot] at a b
  rw [abs_le, dist_eq_excess]; constructor <;> linarith [excess_nonneg y z 0, excess_nonneg z y 0]

theorem excess_mid_le [CompleteSpace α] (y' z' : Flag α) : excess (mid y y') (mid z z') c ≤ (excess y z c + excess y' z' c) / 2 := by
  have := excess_smul (s := 2⁻¹) (y + y') (z + z') (c + c) (by norm_num)
  rw [show 2⁻¹ * (c + c) = c by ring] at this
  unfold mid; linarith [excess_add_le y y' z z' c c]

end GaussianFoundations.Motives.RampLaws
