import Gln.GaussianModel.RankTwo.Congruence.Counting.Sums
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Minimiser

noncomputable section
namespace RankTwoForms.Congruence.Fibre
open GaussianFoundations Lin.Sub Finset Filter RankTwoForms.Congruence.Count

def cube (k : ℕ) (h : ℝ → ℝ) : ℝ := ∑ j ∈ range (k ^ 2), 2 * k ^ 2 / ((j + 1) * (j + 2) * (j + 3)) * h (third k j)

variable {k G : ℕ} {h h' : ℝ → ℝ} {L : ℝ}

theorem third_nonneg' {j} (m : j ∈ range (k ^ 2)) : 0 ≤ third k j :=
  third_nonneg (by exact_mod_cast mem_range.1 m)

theorem cube_mono (l : ∀ t, 0 ≤ t → h t ≤ h' t) : cube k h ≤ cube k h' :=
  sum_le_sum fun j m => mul_le_mul_of_nonneg_left (l _ (third_nonneg' m)) (by positivity)

theorem cube_add (a b : ℝ) : cube k (fun t => a * h t + b * h' t) = a * cube k h + b * cube k h' := by
  simp only [cube, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring

theorem le_cube_one (p : 0 < k) : 3 - 11 / k ≤ cube k (min · 1) := by
  have := le_yield_add_root (h := (min · 1)) (c := 1) p (fun t _ => by simp) zero_le_one (fun _ => 0) le_rfl
  have k0 : (k : ℝ) ≠ 0 := by positivity
  simp only [yield, root, sub_self, zero_div, mul_zero, sub_zero, sum_const_zero, add_zero, mul_one] at this
  refine this.trans_eq (sum_congr rfl fun j _ => ?_)
  congr 1; simp only [second]; push_cast; field_simp; ring

theorem le_cube (g : 0 < G) (l : 2 * G ≤ k) (big : ((G : ℝ) + 2) ^ 3 ≤ L) : G ≤ cube k (min · L) := by
  have p : 0 < k := by omega
  have k1 : (1 : ℝ) ≤ k := by exact_mod_cast p
  have l' : (2 * G : ℝ) ≤ k := by exact_mod_cast l
  have L0 : 0 ≤ L := le_trans (by positivity) big
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (show G * k ≤ k ^ 2 by nlinarith)) fun j m _ =>
    mul_nonneg (by positivity) (le_min (third_nonneg' m) L0))
  refine le_trans (by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; field_simp; rfl) (sum_le_sum (f := fun _ => (1 / k : ℝ)) fun j m => ?_)
  have j1 : (j + 1 : ℝ) ≤ G * k := by exact_mod_cast mem_range.1 m
  have half : (j + 1 : ℝ) / (k ^ 2 + 1) ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; nlinarith
  have : third k j ≤ L := by
    refine le_trans (mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))) (le_trans ?_ big)
    rw [div_le_iff₀ (by positivity), ← mul_pow, pow_three']
    gcongr <;> nlinarith
  dsimp only
  rw [min_eq_left this, show 2 * k ^ 2 / ((j + 1) * (j + 2) * (j + 3)) * third k j = 2 * (1 - (j + 1 : ℝ) / (k ^ 2 + 1)) / k by
    unfold third; field_simp]
  gcongr; linarith

variable {K : Lin} [Ranked K] {P : Type} {w : Weight P} {A : P → K.Sub Unit} {Y R J : K.Sub Unit} {κ r : ℝ}

variable (w A κ r J R) in
def twoHull (t : ℝ) : ℝ := (w.hull (t * κ) J A + w.hull (t * κ) R fun z => A z ⊔ J) / (κ * r)

theorem le_twoHull (m : w.IsMinimiser κ Y A J) (k0 : 0 < κ) (r0 : 0 < r) (l : 1 < L) {δ D t : ℝ} (t0 : 0 ≤ t)
    (flat : (1 - δ) * (κ * r) ≤ w.hull κ R A) (gain : w.hull (L * κ) Y A = w.hull κ Y A + D * (L - 1) * (κ * r)) :
    (1 - δ - D) * min t 1 + D * min t L ≤ twoHull w A R J κ r t := by
  have top : κ * w.share A J + D * (L - 1) * (κ * r) ≤ w.hull (L * κ) J A := by
    linarith [w.hull_le_add_excess (L * κ) Y J A, m.eq]
  have one : w.hull κ J A = κ * w.share A J := m.hull_self le_rfl fun _ => le_rfl
  have quot := w.hull_le_quot_add (Λ := κ) R J A
  rw [twoHull, le_div_iff₀ (by positivity)]
  obtain t1 | t1 := le_total t 1
  · rw [min_eq_left t1, min_eq_left (t1.trans l.le)]
    linear_combination w.mul_hull_le κ J A t1 + w.mul_hull_le κ R (fun z => A z ⊔ J) t1 + t * (quot + flat) - t * one
  have up : w.hull κ R (fun z => A z ⊔ J) ≤ w.hull (t * κ) R fun z => A z ⊔ J := w.hull_mono_left _ (by nlinarith) le_rfl
  suffices κ * w.share A J + D * (min t L - 1) * (κ * r) ≤ w.hull (t * κ) J A by rw [min_eq_right t1]; linarith
  obtain tl | tl := le_total L t
  · rw [min_eq_right tl]; exact top.trans (w.hull_mono_left _ (by gcongr) le_rfl)
  have l0 : 0 < L - 1 := by linarith
  obtain ⟨s, rfl⟩ : ∃ s, t = 1 + s * (L - 1) := ⟨(t - 1) / (L - 1), by field_simp; ring⟩
  have s0 : 0 ≤ s := by nlinarith
  have c := (w.concaveOn_hull J A).2 (Set.mem_univ κ) (Set.mem_univ (L * κ)) (show 0 ≤ 1 - s by nlinarith) s0 (by ring)
  simp only [smul_eq_mul, one] at c
  rw [min_eq_left tl, show (1 + s * (L - 1)) * κ = (1 - s) * κ + s * (L * κ) by ring]
  linear_combination c + s * top

theorem hull_le_of_cube {e : ℝ} (e0 : 0 < e) : ∀ᶠ N : ℕ in atTop, ∀ {K : Lin} [Ranked K] {P : Type} {w : Weight P} {A : P → K.Sub Unit} {Y R J κ r},
    0 < κ → 0 < r → w.IsMinimiser κ Y A J → w.hull ((N + 2) * κ) Y A ≤ 2 * (κ * r) → (1 - 3 / N) * (κ * r) ≤ w.hull κ R A →
      cube N (twoHull w A R J κ r) ≤ 3 + 1 / N → w.hull ((N + 2) * κ) Y A ≤ w.hull κ Y A + e * (κ * r) := by
  obtain ⟨G, g⟩ := exists_nat_ge (3 + 42 / e)
  have g3 : 42 ≤ (G - 3) * e := by rw [← div_le_iff₀ e0]; linarith
  have g0 : (0 : ℝ) < G - 3 := by nlinarith
  filter_upwards [eventually_ge_atTop (2 * G), eventually_ge_atTop ((G + 2) ^ 3), eventually_ge_atTop 6] with N n1 n2 n3
  intro K _ P w A Y R J κ r k0 r0 m small flat bound
  have p : 0 < N := by omega
  have n6 : (6 : ℝ) ≤ N := by exact_mod_cast n3
  have u : 0 < κ * r := by positivity
  obtain ⟨D, gain⟩ : ∃ D, w.hull ((N + 2) * κ) Y A = w.hull κ Y A + D * (N + 2 - 1) * (κ * r) :=
    ⟨(w.hull ((N + 2) * κ) Y A - w.hull κ Y A) / ((N + 1) * (κ * r)), by rw [show (N + 2 - 1 : ℝ) = N + 1 by ring]; field_simp; ring⟩
  have lo : w.hull κ Y A ≤ w.hull ((N + 2) * κ) Y A := w.hull_mono_left _ (by nlinarith) le_rfl
  have d0 : 0 ≤ D := nonneg_of_mul_nonneg_left (b := (N + 1) * (κ * r)) (by linarith) (by positivity)
  have d2 : D * (N + 1) ≤ 2 := le_of_mul_le_mul_right (by linarith [w.hull_nonneg (Λ := κ) Y A]) u
  have c := (cube_mono fun t t0 => le_twoHull m k0 r0 (by linarith) t0 flat gain).trans bound
  rw [cube_add] at c
  have c1 := le_cube_one p
  have c2 := le_cube (L := N + 2) (by exact_mod_cast (by linarith : (0 : ℝ) < G)) n1 (le_trans (b := (N : ℝ)) (by exact_mod_cast n2) (by linarith))
  simp only [div_eq_mul_inv] at c c1
  have i0 : (0 : ℝ) < (N : ℝ)⁻¹ := by positivity
  have i1 : (N : ℝ) * (N : ℝ)⁻¹ = 1 := by field_simp
  have a0 : 0 ≤ 1 - 3 * (N : ℝ)⁻¹ - D := by nlinarith
  have key : D * (G - 3) ≤ 21 * (N : ℝ)⁻¹ := by
    nlinarith [mul_le_mul_of_nonneg_left c1 a0, mul_le_mul_of_nonneg_left c2 d0, mul_nonneg i0.le d0, mul_pos i0 i0]
  have : D * (N + 2 - 1) ≤ e := le_of_mul_le_mul_right (by
    nlinarith [mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ 2 * N), mul_nonneg (mul_nonneg d0 g0.le) (by linarith : (0 : ℝ) ≤ N - 1)]) g0
  rw [gain]; gcongr

end RankTwoForms.Congruence.Fibre
