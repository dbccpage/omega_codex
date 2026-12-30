import Gln.GaussianModel.SteinbergRankThree.Descent.Walls.FiltrationProducts
import Gln.GaussianModel.SteinbergRankThree.Descent.Walls.IdealCut.Main
import Gln.GaussianModel.SteinbergRankThree.Descent.Walls.Graded.Main
import Gln.GaussianModel.SteinbergRankThree.Descent.Walls.LoweringClasses.ZariskiDecomposition
import Gln.GaussianModel.SteinbergRankThree.Descent.Walls.Twist.Main

namespace SteinbergRankThree.Descent.Walls
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms RankTwoForms.Surf Filter Topology

variable {K F : RankTwoForms.Ground} {e : K.Hom F} {α γ : F.S.SystemClass₂} {D : F.S.Prim} {η δ : ℝ}

theorem meanWall_of_le {μ ν X} (h : MeanWall e μ X) (le : μ ≤ ν) : MeanWall e ν X :=
  have ⟨N, A, l, n, f, t, p, x⟩ := h; ⟨N, A, l, n, f, by grw [t, le], p, x⟩

theorem eventually_ideal {E : F.S.SystemClass₂} (h : 0 ≼ E) (p : 0 < η) : ∀ᶠ M : ℝ in atTop, ∃ ζ, Nef ζ ∧ ζ ≼ M • (1, 0) ∧ ζ ≼ M • (1, 0) - E ∧
    (2 * M ^ 2 - dot ζ ζ) / M ∈ Set.Icc 0 (2 * dot (1, 0) E + η) := by
  filter_upwards [eventually_ge_atTop 1, eventually_all.2 fun i => eventually_ge_atTop (E.1 i), eventually_ge_atTop (-dot E E / η),
    eventually_ge_atTop (dot (1, 0) E + η)] with M one fst big bigger
  have sq : dot (M • (1, 0) - E) (M • (1, 0) - E) = 2 * M ^ 2 - 2 * M * dot (1, 0) E + dot E E := by simp [dot]; ring
  rw [div_le_iff₀ p] at big
  obtain ⟨ζ, n, le, vol⟩ := zariski (γ := M • (1, 0) - E) (fun i => by simpa using fst i) (by rw [sq]; nlinarith)
  have box : ζ ≼ M • (1, 0) := le.trans (h.congr (by abel))
  refine ⟨ζ, n, box, le, div_nonneg ?_ (by linarith), (div_le_iff₀ (by linarith)).2 (by linarith)⟩
  have a i : ζ.1 i ≤ M := by simpa using box.fst i
  rw [dot_self]; linarith [mul_le_mul (a 0) (a 1) (n.fst_nonneg 1) (by linarith), sq_nonneg ‖ζ.2‖]

theorem exists_meanWall (h : ∀ α, Nef α → Safe e α → α = (1, 0)) (a : Nef α) (big : 0 < dot α α) (g : Nef γ) (p : 0 < η) : ∃ k > (0 : ℝ), ∃ Y,
    MeanWall e (k * (dot (1, 0) α + η)) Y ∧ k * (dot γ α - η) ≤ dot γ (F.S.cls Y) ∧ k ^ 2 * (dot α α - η) ≤ dot (F.S.cls Y) (F.S.cls Y) := by
  obtain ⟨c, cut⟩ := exists_cut_wall
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt p (3 * |c| + 4)
  have le : δ ≤ η := by nlinarith [abs_nonneg c]
  obtain ⟨k, k0, E, eff, deg, walls⟩ := exists_twisted_wall h α d
  have w := mul_pos k0 d
  obtain ⟨M, m, ⟨ζ, z, box, ideal, lo, hi⟩, X, x, cls⟩ := ((eventually_gt_atTop 0).and ((eventually_ideal eff w).and
    ((tendsto_atTop_add_const_right _ (k * δ) tendsto_id).eventually walls))).exists
  obtain ⟨ε, e0, e1, e2⟩ : ∃ ε > 0, ε ≤ k * δ ∧ ε ≤ k ^ 2 * η := ⟨min _ _, by positivity, min_le_left .., min_le_right ..⟩
  have vol : dot (k • α) (k • α) = k ^ 2 * dot α α := by rw [dot_smul_left, dot_smul_right]; ring
  obtain ⟨l, l0, Y, y, one, two⟩ := cut x m w e0 z box (a.smul k0.le) (by rw [vol]; positivity) g (IsNefLe.trans (ideal.congr (by dsimp only [id]; module)) cls)
  refine ⟨l * k, by positivity, Y, meanWall_of_le y ?_, le_trans ?_ one, le_trans ?_ two⟩
  · grw [mul_div_assoc, le_abs_self c, hi, deg, e1, ← small, id]; exact le_of_eq (by ring)
  · grw [dot_smul_right, e1, le]; exact le_of_eq (by ring)
  · grw [vol, e2]; exact le_of_eq (by ring)

theorem norm_sub_le_of_dot (n : Nef α) (d : 0 ≤ δ) (p : η ∈ Set.Icc 0 1) (small : 8 * η ≤ δ ^ 2) (deg : dot (1, 0) α ≤ 2 + η)
    (one : dot (1, -D) (1, D) - η ≤ dot (1, -D) α) (two : dot (1, D) (1, D) - η ≤ dot α α) : ‖α - (1, D)‖ ≤ δ := by
  simp only [dot, Pi.one_apply, inner_zero_left, inner_neg_left, real_inner_self_eq_norm_sq] at deg one two
  have a := n.fst_nonneg 0; have b := n.fst_nonneg 1
  have key : 2 * ‖α.2 - D‖ ^ 2 + (α.1 0 - 1) ^ 2 + (α.1 1 - 1) ^ 2 ≤ δ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]
    linarith [mul_nonneg (sub_nonneg.2 deg) (add_nonneg (add_nonneg a b) p.1), mul_nonneg p.1 (sub_nonneg.2 p.2)]
  have := sq_nonneg ‖α.2 - D‖; have := sq_nonneg (α.1 0 - 1); have := sq_nonneg (α.1 1 - 1)
  refine max_le ((pi_norm_le_iff_of_nonneg d).2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)) (le_of_abs_le (a := ‖α.2 - D‖) ?_) <;> apply abs_le_of_sq_le_sq _ d
  exacts [show (α.1 0 - 1) ^ 2 ≤ _ by linarith, show (α.1 1 - 1) ^ 2 ≤ _ by linarith, by linarith]

theorem exists_wall_of_safe (h : ∀ α, Nef α → Safe e α → α = (1, 0)) (plus : Nef (1 / 2, D)) (minus : Nef (1 / 2, -D)) {ε : ℝ} (p : 0 < ε) :
    ∃ k > (0 : ℝ), ∃ X, Wall e (k * (2 + ε)) X ∧ ‖F.S.cls X - k • (1, D)‖ ≤ k * ε := by
  obtain ⟨δ, d, graded⟩ := exists_wall_of_mean e plus minus p
  obtain ⟨η, e0, e1, e2, e3⟩ : ∃ η > 0, η ≤ 1 ∧ η ≤ δ ∧ η ≤ δ ^ 2 / 8 := ⟨min 1 (min δ (δ ^ 2 / 8)), by positivity, by simp⟩
  have nef : Nef (1, D) := by convert plus.add (nef_rulings _ (a := 1 / 2) fun _ => by simp) using 1; norm_num [funext_iff]
  have short := plus.norm_snd_sq_le
  norm_num at short
  obtain ⟨k, k0, Y, y, one, two⟩ := exists_meanWall h nef (by rw [dot_self]; dsimp; linarith) (γ := (1, -D))
    (by convert minus.add (nef_rulings _ (a := 1 / 2) fun _ => by simp) using 1; norm_num [funext_iff]) e0
  rw [show dot (1, 0) (1, D) = 2 by norm_num [dot]] at y
  obtain ⟨α, n, eq⟩ : ∃ α, Nef α ∧ k • α = F.S.cls Y := ⟨_, Nef.smul (subset_closure ⟨Y, rfl⟩) (by positivity), smul_inv_smul₀ k0.ne' _⟩
  have deg := y.degree_le.2
  refine graded k k0 Y (meanWall_of_le y (by gcongr)) ?_
  simp only [← eq, dot_smul_left, dot_smul_right, ← mul_assoc, ← sq] at deg one two
  grw [← eq, ← smul_sub, norm_smul_of_nonneg k0.le, norm_sub_le_of_dot n d.le ⟨e0.le, e1⟩ (by linarith) (le_of_mul_le_mul_left deg k0)
    (le_of_mul_le_mul_left one k0) (le_of_mul_le_mul_left two (by positivity))]

end SteinbergRankThree.Descent.Walls
