import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Rank
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Cells

namespace RankTwoForms.Samp
open GaussianFoundations Maass Finset

variable {K : Lin} [Tensor K] {P : Type} {α : Type*} (X : Samp K P) (w : Weight P) {Λ : ℝ} {s : Finset α}

theorem hull_le_of_le {w v : Weight P} (h : w ≤ v) (l : 0 ≤ Λ := by positivity) : X.hull w Λ ≤ X.hull v Λ := Weight.hull_le_of_le h _ _
theorem deficit_le_of_le {w v : Weight P} (h : w ≤ v) (l : 0 ≤ Λ := by positivity) : X.deficit w Λ ≤ X.deficit v Λ := Weight.deficit_le_of_le h _ _
@[simp] theorem hull_scale (c h Λ) : X.hull (w.scale c h) Λ = X.hull w (Λ * c) := w.hull_scale ..
theorem hull_cond (c : Set P) (Λ) : X.hull (w.cond c) Λ = X.hull (w.restrict c) (Λ / w.prob c) := w.hull_cond ..

theorem hull_le_sum_restrict {c : α → Set P} (h : ∀ z, ∃ a ∈ s, z ∈ c a) (l : 0 ≤ Λ := by positivity) : X.hull w Λ ≤ ∑ a ∈ s, X.hull (w.restrict (c a)) Λ :=
  w.hull_le_sum_restrict _ _ h

variable [DecidableEq α] {X w} {v : α → Weight P} {Y : α → Samp K P}

theorem sum_hull_le_of_separate (h : ∀ a ∈ s, v a ≤ w) (i : ∀ a, (Y a).IsSub X) (l : 0 ≤ Λ := by positivity) :
    ∑ a ∈ s, (Y a).hull (v a) Λ ≤ X.hull w Λ + Λ * ∑ a ∈ s, ∑ b ∈ s.erase a, v a (Y b).rank := by
  induction X using ind with | _ N A =>
  choose J j e using fun a => isSub_iff.1 (i a)
  simpa only [← e, hull_sampled _ _ _ l, mean_rank_sampled] using w.sum_hull_le_of_separate A h (fun a _ => j a) l

theorem mul_sum_hull_le_of_separate [Complete K] [IsRich K] (h : ∀ a ∈ s, v a ≤ w) (i : ∀ a, (Y a).IsSub X) (Z : Samp K P) (y : ℝ) (l : 0 ≤ Λ := by positivity) :
    y * ∑ a ∈ s, Z.hull (v a) Λ ≤ (X * Z).hull w Λ + Λ * ∑ a ∈ s, v a fun z => ((y - (Y a).rank z)⁺ + ∑ b ∈ s.erase a, (Y b).rank z) * Z.rank z := by
  grw [mul_sum, sum_le_sum fun a _ => mul_hull_le (Y a) Z (v a) y l, sum_add_distrib, sum_hull_le_of_separate h (fun a => (i a).mul_right Z) l]
  simp only [add_mul, sum_mul, Weight.map_add, Weight.map_sum, sum_add_distrib, rank_mul', ← mul_sum]; linarith

end RankTwoForms.Samp
