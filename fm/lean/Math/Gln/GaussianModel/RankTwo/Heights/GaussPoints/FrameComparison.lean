import Gln.GaussianModel.RankTwo.Foundations.Cuts.Dimension
import Gln.GaussianModel.RankTwo.Foundations.Cuts.NewtonInequality
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.PetridisInequality

namespace RankTwoForms.Heights.Gauss
open GaussianFoundations GaussianFoundations.Galois Maass Samp

variable {K : Lin} [Tensor K] [Complete K] [IsRich K] {P : Type} {w : Weight P} {T S W X Y : Samp K P} {x y v s μ ν ε Λ Λ' : ℝ}

omit [IsRich K] in
theorem hull_sub_le (h : X.IsSub Y) (w : Weight P) (p : Λ ≤ Λ') (l : 0 ≤ Λ := by positivity) : X.hull w Λ' - X.hull w Λ ≤ Y.hull w Λ' - Y.hull w Λ := by
  obtain ⟨J, N, A, _, i, rfl, rfl⟩ := h
  simpa only [hull_sampled _ _ _ l, hull_sampled _ _ _ (l.trans p)] using w.hull_sub_le_of_le p i A

theorem exists_ratio (T : Samp K P) (k : S.HasRank w y) (s Λ : ℝ) (s0 : 0 ≤ s := by positivity) (y0 : 0 ≤ y := by positivity) (l : 0 ≤ Λ := by positivity) :
    ∃ F : Samp K P, F.IsSub T ∧ (∀ Y : Samp K P, Y.IsSub T → (F * S).hull w Λ - s * y * F.size ≤ (Y * S).hull w Λ - s * y * Y.size) ∧
      ∀ M, ∀ ν ≥ 0, s * ν ≤ Λ → (F * (S * M)).hull w (s * ν) ≤ s * y * (F * M).hull w ν := by
  obtain ⟨F, i, min, h⟩ := exists_petridis w T S (s * y) l
  refine ⟨F, i, min, fun M ν n p => ?_⟩
  obtain ⟨L, i, e⟩ : ∃ L : Samp K P, L.IsSub (F * M) ∧ (F * M).size - L.size + ν * w L.rank = (F * M).hull w ν := by
    induction F * M using Samp.ind with | _ N A =>
    have m := w.isMinimiser ν N A n
    exact ⟨_, isSub_sampled_of_le m.le, by simpa [excess_of_ge₂ m.le, hull_sampled _ _ _ n] using m.eq⟩
  have a := (L * S).hull_le_mul w (s * ν)
  rw [k.mean_mul] at a
  rw [mul_comm S, ← mul_assoc, ← e]
  linarith [h M L i, hull_sub_le (i.mul_right S) w p]

variable [w.IsMean]

theorem transfer (t : T.HasRank w x) (k : S.HasRank w y) (kw : W.HasRank w v) (x0 : 0 < x) (y0 : 0 < y) (v0 : 0 < v) (s0 : 0 < s) (m0 : 0 < μ) (n0 : 0 < ν)
    (e : 0 < ε) (e1 : ε ≤ 1 / 2) (l : 0 ≤ Λ) (big : s * (2 * ν) ≤ Λ') (big' : s * (2 * Λ) ≤ Λ')
    (flat : (1 - ε ^ 4) * μ * x ≤ T.hull w μ) (lo : (1 - ε ^ 4) * ν * (x * v) ≤ (T * W).hull w ν) (hi : (T * W).hull w (2 * ν) ≤ (1 + ε ^ 4) * ν * (x * v))
    (sw : (1 - ε ^ 4) * (s * ν) * (y * v) ≤ (S * W).hull w (s * ν)) (ts : (T * S).hull w Λ' ≤ (1 + ε ^ 2) * (s * μ) * (x * y))
    (i : Y.IsSub T) (corank : T.size - Y.size ≤ ε ^ 2 * μ * x) (N : Samp K P) {r : ℝ} (kn : N.HasRank w r) :
    x * (S * N).hull w (s * Λ) ≤ s * y * ((Y * N).hull w Λ + 11 * ε * Λ * (x * r)) := by
  have r0 : 0 ≤ r := by simpa [kn.mean_eq] using N.mean_rank_nonneg w
  have sq : ε ^ 2 ≤ 1 / 4 := by nlinarith
  have low {F M : Samp K P} {r Λ} (i : F.IsSub T) (m : M.HasRank w r) (l : 0 ≤ Λ) : x * M.hull w Λ ≤ (F * M).hull w Λ + Λ * r * (x - w F.rank) := by
    have := (t.le.sub i).deficit_mul_le M l
    simp only [Samp.deficit, m.mean_mul, m.mean_eq, Weight.IsMean.mass_eq] at this; linarith
  have grows {Y : Samp K P} (i : Y.IsSub T) : (1 - 6 * ε ^ 2) * (s * μ) * (x * y) ≤ (Y * S).hull w Λ' + s * y * (T.size - Y.size) := by
    have p : 0 ≤ 1 - ε ^ 2 := by linarith
    obtain ⟨F, j, min, ratio⟩ := exists_ratio T k ((1 - ε ^ 2) * s) Λ' (by positivity) y0.le (le_trans (by positivity) big)
    have a := ((F * (S * W)).hull_mono w (show s * ν ≤ _ by linear_combination 2 * s * ν * sq + (mul_pos s0 n0).le / 2)).trans
      (ratio W (2 * ν) (by positivity) (le_trans (by gcongr; exact mul_le_of_le_one_left s0.le (sub_le_self _ (sq_nonneg _))) big))
    have b : (F * W).hull w (2 * ν) ≤ ν * v * (w F.rank + 2 * ε ^ 4 * x) := by
      have := (F * W).hull_le_mul w ν
      rw [kw.mean_mul] at this
      linarith [hull_sub_le (j.mul_right W) w (show ν ≤ 2 * ν by linarith)]
    have share : w F.rank ≤ 3 * ε ^ 2 * x := le_of_mul_le_mul_left (by
      grw [b] at a
      linear_combination low j (k.mul kw) (mul_pos s0 n0).le + x * sw + a + (by positivity : 0 ≤ 2 * ε ^ 6 * s * y * ν * v * x))
      (by positivity : 0 < ε ^ 2 * s * y * ν * v)
    have c : (1 - 4 * ε ^ 2) * μ * x ≤ T.size - F.size := by
      linear_combination flat + j.cost_hull_le_of_isSub₂ w m0.le + μ * share + ε ^ 2 * μ * x * (sq.trans (by norm_num : _ ≤ (1 : ℝ)))
    linear_combination min Y i + (F * S).hull_nonneg w (le_trans (by positivity) big) + (1 - ε ^ 2) * s * y * c + ε ^ 2 * s * y * i.size_le +
      (by positivity : 0 ≤ (ε ^ 2 + 4 * ε ^ 4) * s * y * μ * x)
  obtain ⟨F, j, min, ratio⟩ := exists_ratio Y k ((1 + ε) * s) Λ' (by positivity) y0.le (le_trans (by positivity) big)
  have c : Y.size - F.size ≤ 8 * ε * μ * x := le_of_mul_le_mul_left (by
    linear_combination min Y (.refl _) + grows (j.trans i) + (i.mul_right S).hull_le w (le_trans (by positivity) big) + ts + s * y * corank)
    (by positivity : 0 < ε * s * y)
  have share : x - w F.rank ≤ 10 * ε * x := le_of_mul_le_mul_left (by
    linear_combination flat + (j.trans i).cost_hull_le_of_isSub₂ w m0.le + c + corank + μ * x * (pow_le_of_le_one e.le (by linarith) four_ne_zero +
      pow_le_of_le_one e.le (by linarith) two_ne_zero)) m0
  have a := ((F * (S * N)).hull_mono w (show s * Λ ≤ _ by linear_combination s * Λ * e.le)).trans (ratio N Λ l (by linear_combination big' + s * Λ * e1 + s * l / 2))
  have b := (Y * N).hull_le_mul w Λ
  grw [(j.mul_right N).hull_le w l] at a
  grw [kn.mean_mul, (t.le.sub i).mean_le, Weight.IsMean.mass_eq] at b
  linear_combination low (j.trans i) (k.mul kn) (mul_nonneg s0.le l) + a + ε * s * y * b + s * Λ * y * r * share

end RankTwoForms.Heights.Gauss
