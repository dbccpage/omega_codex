import Gln.GaussianModel.SteinbergRankThree.Descent.Walls.Graded.Sections
import Gln.GaussianModel.SteinbergRankThree.Descent.Walls.Graded.ClassRigidity

namespace SteinbergRankThree.Descent.Walls
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms RankTwoForms.Surf Descent.Graded Filter

theorem exists_wall_of_mean {K F : RankTwoForms.Ground} (e : K.Hom F) {D : F.S.Prim} (plus : Nef (1 / 2, D)) (minus : Nef (1 / 2, -D)) {ε : ℝ} (p : 0 < ε) :
    ∃ δ > 0, ∀ k > (0 : ℝ), ∀ X, MeanWall e (k * (2 + δ)) X → ‖F.S.cls X - k • (1, D)‖ ≤ k * δ →
      ∃ l > (0 : ℝ), ∃ Y, Wall e (l * (2 + ε)) Y ∧ ‖F.S.cls Y - l • (1, D)‖ ≤ l * ε := by
  have d : ‖D‖ ≤ 1 / 2 := by simpa using plus.norm_snd_le
  have v0 : 3 / 4 ≤ 1 - ‖D‖ ^ 2 := by nlinarith [norm_nonneg D]
  have nef {D : F.S.Prim} (h : Nef (1 / 2, D)) : Nef (1, D) := by
    convert h.add (F.S.nef_rulings (a := 1 / 2) fun _ => by simp) using 1; ext <;> norm_num
  obtain ⟨t, t0, t1⟩ := exists_between (lt_min (show 0 < ε / 12 by positivity) (show (0 : ℝ) < 1 / 4 by simp))
  obtain ⟨t1, t2⟩ := lt_min_iff.1 t1
  have t3 : t ^ 2 ≤ t / 4 := by nlinarith
  obtain ⟨θ, s0, s1⟩ := Degree.exists_small (fun θ => 192 * θ + 2 * θ ^ 2) (b := t ^ 2) (by simpa using pow_pos t0 2)
  obtain ⟨δ, d0, sq⟩ : ∃ δ > 0, θ ^ 2 = 6 * δ := ⟨θ ^ 2 / 6, by positivity, by ring⟩
  have small : 192 * θ + 8 * δ ≤ t ^ 2 := by linarith
  have tiny : 8 * δ ≤ t ^ 2 ∧ t ^ 2 ≤ ε := by constructor <;> linarith
  refine ⟨δ, d0, fun k k0 X mean near => ?_⟩
  have x : F.S.Fixed X := by
    by_contra h
    have := (abs_le.1 (abs_fst_sub_le near 0)).1
    simp [cls_of_not h, k0] at this; linarith
  obtain ⟨M, m, opp⟩ := ((nef minus).smul k0.le).exists_near (mul_pos k0 d0)
  have sum (k : ℝ) : ((2 * k) • (1, 0) : F.S.SystemClass₂) = k • (1, D) + k • (1, -D) := by ext <;> simp [two_mul]
  obtain ⟨C, c0, core⟩ := ((eventually_ge_atTop 0).and ((tendsto_id.const_mul_atTop k0).eventually (eventually_core mean))).exists
  obtain ⟨L, big⟩ := exists_gt ((δ + δ + C / 2) ^ 2)
  have L0 := (sq_nonneg _).trans_lt big
  obtain ⟨η, e0, e1, e2, e3⟩ : ∃ η > 0, η < δ ∧ 4 * (C + 5 * δ) * η < δ ∧ 2 * L * η < δ := by
    simpa only [max_lt_iff] using Degree.exists_small (fun η => max η (max (4 * (C + 5 * δ) * η) (2 * L * η))) (b := δ) (by simpa)
  obtain ⟨n, n0, ⟨N, Z, A, B, eq, core⟩, many, box⟩ := ((eventually_gt_atTop 0).and <| (core _ (mul_pos k0 d0) η e0).and <|
    (eventually_hull_pow x d k0 d0 (by linarith) (mul_pos k0 d0) near).and <|
    eventually_hull_pow (D := 0) (x.mul m) (by simp) (mul_pos two_pos k0) d0 (by linarith) (mul_pos k0 d0) <| by
      grw [cls_mul x m, sum, add_sub_add_comm, norm_add_le]; linarith).exists
  have l0 : 0 < n * k := by positivity
  have a0 : 0 < n * (k * δ) := by positivity
  obtain ⟨X', Y, x', sub, deg, wide, hull, wall⟩ := core.exists_wall (L := (n * k) ^ 2 * L) (Λ := (n * k) ^ 2 * (1 - ‖D‖ ^ 2))
    (w := (n * k) ^ 2 * (1 - ‖D‖ ^ 2 - t ^ 2)) (eq ▸ (x.pow n).isOver.pos) (by positivity) (by rw [id]; positivity) a0 e0 (by linarith)
    (by rw [id]; linear_combination (n * k) ^ 2 * big) (by positivity) (mul_pos (by positivity) (by linarith)) <| by
      rw [eq]
      linear_combination many + (n * k) ^ 2 * (e3 + 2 * e1 + (2 * η) * sq_nonneg ‖D‖ + tiny.1 + d0)
  have z := x'.mul (m.pow n)
  have close := (rigid (D := 0) (l := 2 * (n * k)) (F.S.nef_rulings zero_le_one) (by simp) (by positivity) s0.le (by linarith) a0
    (by rw [sq]; linarith) z (.refl z.isOver.1) ?_ ?_).2
  · replace close : ‖F.S.cls X' - (n * k) • (1, D)‖ ≤ n * k * (24 * θ + δ) := by
      rw [cls_mul x' (m.pow n), cls_pow m, sum, add_sub_add_comm, mul_smul (n : ℝ) k (1, -D), ← smul_sub] at close
      grw [norm_le_add_norm_add _ ((n : ℝ) • (F.S.cls M - k • (1, -D))), close, norm_smul, Real.norm_natCast, opp]
      linarith
    have prod := (le_abs_self _).trans (abs_dot_le (1, D) (F.S.cls X' - (n * k) • (1, D)))
    grw [close, (nef plus).norm_le, dot_sub_right, dot_smul_right, dot_self] at prod
    simp only [Pi.one_apply] at prod
    have ⟨pos, near⟩ := rigid (nef plus) d l0 t0.le t2.le a0 (by linear_combination (n * k) * (tiny.1 + 7 * d0)) x' sub
      (by linear_combination prod + (n * k) * small) wide
    obtain ⟨W, w, same⟩ := wall pos (n * k * (2 + ε)) (by linear_combination (n * k) * (tiny.1 + tiny.2))
    exact ⟨_, l0, W, w, by rw [same]; linear_combination near + (12 * (n * k)) * t1⟩
  · have u i : (F.S.cls M).1 i - k ≤ k * δ := by simpa using (abs_le.1 (abs_fst_sub_le opp.le i)).2
    rw [cls_mul x' (m.pow n), cls_pow m, dot_add_right, dot_smul_right, dot_rulings_left (F.S.cls M), norm_zero, sq]
    simp only [Pi.one_apply, id] at deg ⊢
    linear_combination deg + (n : ℝ) * (u 0 + u 1) + (n * k) * (e2 + 2 * d0)
  · rw [Pieces.wide, mul_comm, norm_zero, sq]
    refine mul_le_mul_of_nonneg_left ?_ (Sys.rank_nonneg _)
    rw [mul_pow X, ← eq, norm_zero, mul_left_comm _ 2] at box
    linear_combination box.trans (hull (m.pow n).isOver (by norm_num; positivity)) + (8 * (n * k) ^ 2) * e1

end SteinbergRankThree.Descent.Walls
