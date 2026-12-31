import Gln.GaussianModel.SteinbergRankThree.Descent.Walls.Twist.Cone

namespace SteinbergRankThree.Descent
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms RankTwoForms.Surf Filter

variable {K F : RankTwoForms.Ground} {e : K.Hom F}

open Walls.Twist RankTwoForms.Descent in
theorem exists_twisted_wall (h : ∀ α, Nef α → Safe e α → α = (1, 0)) (α : F.S.SystemClass₂) {δ : ℝ} (p : 0 < δ) :
    ∃ k > (0 : ℝ), ∃ E : F.S.SystemClass₂, 0 ≼ E ∧ dot (1, 0) E ≤ k * δ ∧
      ∀ᶠ M : ℝ in atTop, ∃ X, Wall e (k * (dot (1, 0) α + δ) + 2 * M) X ∧ k • α + M • (1, 0) - E ≼ F.S.cls X := by
  obtain ⟨k, z, ⟨γ, t⟩, ⟨N, μ, X, E, x, a, l, u⟩, d⟩ := exists_pair h α (ε := δ / 25) (by positivity)
  obtain ⟨d₁, d₂⟩ : dist (k • α) γ ≤ _ ∧ |k * dot (1, 0) α - t| ≤ _ := max_le_iff.1 d
  have one := F.S.nef_rulings zero_le_one
  have near {α β : F.S.SystemClass₂} {ε} (h : dist α β ≤ ε) : α ≼ β + (4 * ε) • (1, 0) := le_of_dot_le fun _ n =>
    (dot_le_of_near n h).trans_eq (by rw [dot_add_right, dot_smul_right]; simp [add_comm])
  have sq : dot ((1, 0) : F.S.SystemClass₂) (1, 0) = 2 := by norm_num
  have h₁ := ((near d₁).add l).dot one
  have h₂ := a.dot one
  simp only [dot_add_right, dot_sub_right, dot_smul_right, dot_zero_right, sq] at h₁ h₂ u
  refine ⟨k, z, E + (8 * k * δ / 25) • (1, 0), (a.add (one.smul (t := 8 * k * δ / 25) (by positivity)).nonneg).congr (by module), ?_,
    (eventually_gt_atTop N).mono fun M m => ?_⟩
  · rw [dot_add_right, dot_smul_right, sq]; linarith [bounds_one x, (abs_le.1 d₂).1]
  obtain ⟨Y, y, d⟩ := exists_box e (ε := k * δ / 25) (sub_pos.2 m) (by positivity)
  rw [dist_comm] at d
  exact ⟨X * Y, wall_mono (wall_mul x y) (by linarith [(abs_le.1 d₂).1, mul_pos z p]),
    (((near d₁).add l).add (near d)).congr (by rw [cls_mul (wall_sloped x).2 (wall_sloped y).2]; module)⟩

end SteinbergRankThree.Descent
