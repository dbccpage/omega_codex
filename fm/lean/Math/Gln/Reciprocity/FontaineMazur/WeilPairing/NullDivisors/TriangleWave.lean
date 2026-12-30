import Gln.Reciprocity.FontaineMazur.WeilPairing.NullDivisors.OddIntegerSums

noncomputable section

open Real Set Filter Topology

namespace FontaineMazurTheory.Weil

variable {x y u : ℝ}

def evenDist (y : ℝ) : ℝ := 2 * |y / 2 - round (y / 2)|

theorem evenDist_nonneg (y : ℝ) : 0 ≤ evenDist y := by unfold evenDist; positivity

theorem evenDist_le_one (y : ℝ) : evenDist y ≤ 1 := by
  rw [evenDist]
  linarith [abs_sub_round (y / 2)]

theorem evenDist_le (y : ℝ) (m : ℤ) : evenDist y ≤ |y - 2 * m| := by
  have := round_le (y / 2) m
  rw [evenDist]
  grind

theorem exists_evenDist_eq (y : ℝ) : ∃ m : ℤ, evenDist y = |y - 2 * m| :=
  ⟨round (y / 2), by rw [evenDist]; grind⟩

theorem evenDist_eq (m : ℤ) (h : |y - 2 * m| ≤ 1) : evenDist y = |y - 2 * m| := by
  obtain ⟨n, hn⟩ := exists_evenDist_eq y
  obtain rfl | ne := eq_or_ne n m
  · exact hn
  have far : (1 : ℝ) ≤ |(n : ℝ) - m| := mod_cast Int.one_le_abs (sub_ne_zero.2 ne)
  have := evenDist_le y m
  grind

theorem evenDist_of_abs_le (h : |y| ≤ 1) : evenDist y = |y| := by
  simpa using evenDist_eq (y := y) 0 (by simpa)

theorem evenDist_of_near_odd (m : ℤ) (h : |y - (2 * m + 1)| ≤ 1) :
    evenDist y = 1 - |y - (2 * m + 1)| := by
  have low := evenDist_eq (y := y) m
  have high := evenDist_eq (y := y) (m + 1)
  push_cast at high
  grind

theorem periodic_evenDist : Function.Periodic evenDist 2 := fun y => by simp [evenDist, add_div]

theorem abs_evenDist_sub_le (x y : ℝ) : |evenDist x - evenDist y| ≤ |x - y| := by
  have h (x y : ℝ) : evenDist x - evenDist y ≤ |x - y| := by
    obtain ⟨m, hm⟩ := exists_evenDist_eq y
    linarith [evenDist_le x m, abs_sub_le x y (2 * m)]
  exact abs_sub_le_iff.2 ⟨h x y, abs_sub_comm x y ▸ h y x⟩

@[fun_prop] theorem continuous_evenDist : Continuous evenDist :=
  (LipschitzWith.mk_one abs_evenDist_sub_le).continuous

theorem evenDist_two_mul (y : ℝ) : evenDist (2 * y) = 2 * min (evenDist y) (1 - evenDist y) := by
  obtain ⟨m, hm⟩ := exists_evenDist_eq y
  have le := evenDist_le_one y
  rw [hm] at le ⊢
  obtain ⟨e, sign⟩ | ⟨e, sign⟩ := abs_cases (y - 2 * m) <;> rw [e] at le ⊢ <;> clear e hm
  · rw [evenDist_of_near_odd (2 * m)] <;> push_cast <;> grind
  · rw [evenDist_of_near_odd (2 * m - 1)] <;> push_cast <;> grind

theorem hasSum_odd_posPart (hy : -1 ≤ y) :
    HasSum (fun n : ℕ => oddOne n * max (y - n) 0) ((y ^ 2 - evenDist y ^ 2) / 4) := by
  have small {y : ℝ} (h : |y| ≤ 1) :
      HasSum (fun n : ℕ => oddOne n * max (y - n) 0) ((y ^ 2 - evenDist y ^ 2) / 4) := by
    rw [evenDist_of_abs_le h, sq_abs, sub_self, zero_div]
    refine hasSum_zero.congr_fun fun n => ?_
    obtain rfl | pos := n.eq_zero_or_pos
    · simp
    · simp [(le_of_abs_le h).trans (Nat.one_le_cast.2 pos)]
  obtain ⟨N, hN⟩ := exists_nat_ge y
  induction N generalizing y with
  | zero => exact small (abs_le.2 ⟨hy, hN.trans (by simp)⟩)
  | succ N ih =>
    obtain le | le := le_total y 1
    · exact small (abs_le.2 ⟨hy, le⟩)
    push_cast at hN
    rw [← hasSum_nat_add_iff' 2]
    convert! ih (y := y - 2) (by linarith) (by linarith) using 1
    · ext n
      simp [oddOne, Nat.odd_add, sub_sub, add_comm (2 : ℝ)]
    · simp [Finset.sum_range_succ, le, periodic_evenDist.sub_eq]
      ring

def truncatedTriangleWave (y : ℝ) : ℝ := max 0 (1 - 4 * |Int.fract (y / 2) - 1 / 2|)

theorem truncatedTriangleWave_eq_max (y : ℝ) : truncatedTriangleWave y = max 0 (2 * evenDist y - 1) := by
  rw [truncatedTriangleWave, evenDist, abs_sub_round_eq_min]
  grind

theorem truncatedTriangleWave_eq_of_near_odd (m : ℤ) (h : |y - (2 * m + 1)| ≤ 1) :
    truncatedTriangleWave y = max 0 (1 - 2 * |y - (2 * m + 1)|) := by
  rw [truncatedTriangleWave_eq_max, evenDist_of_near_odd m h]
  ring_nf

theorem truncatedTriangleWave_nonneg (y : ℝ) : 0 ≤ truncatedTriangleWave y := le_max_left ..

theorem truncatedTriangleWave_le_one (y : ℝ) : truncatedTriangleWave y ≤ 1 := by simp [truncatedTriangleWave]

theorem truncatedTriangleWave_le_abs (y : ℝ) : truncatedTriangleWave y ≤ |y| := by
  have h : evenDist y ≤ |y| := by simpa using evenDist_le y 0
  exact truncatedTriangleWave_eq_max y ▸ max_le (abs_nonneg y) (by linarith [evenDist_le_one y])

theorem wave_eq_zero_of_abs_le (h : |y| ≤ 2⁻¹) : truncatedTriangleWave y = 0 := by
  rw [truncatedTriangleWave_eq_max, evenDist_of_abs_le (by linarith), max_eq_left (by linarith)]

theorem abs_truncatedTriangleWave_sub_le (x y : ℝ) : |truncatedTriangleWave x - truncatedTriangleWave y| ≤ 2 * |x - y| := by
  grw [← abs_evenDist_sub_le x y, truncatedTriangleWave_eq_max, truncatedTriangleWave_eq_max]
  grind

theorem periodic_truncatedTriangleWave : Function.Periodic truncatedTriangleWave 2 := fun y => by
  rw [truncatedTriangleWave_eq_max, periodic_evenDist, truncatedTriangleWave_eq_max]

@[fun_prop] theorem continuous_truncatedTriangleWave : Continuous truncatedTriangleWave := by
  rw [funext truncatedTriangleWave_eq_max]
  fun_prop

theorem wave_eq_evenDist_sub (y : ℝ) : truncatedTriangleWave y = evenDist y - evenDist (2 * y) / 2 := by
  rw [truncatedTriangleWave_eq_max, evenDist_two_mul]
  grind

theorem wave_eq_evenDist_sq_sub (y : ℝ) : truncatedTriangleWave y = evenDist y ^ 2 - evenDist (2 * y) ^ 2 / 4 := by
  rw [wave_eq_evenDist_sub, evenDist_two_mul, min_def]
  split_ifs <;> ring

def hinge (u : ℝ) : ℝ := max (1 - exp u) 0

@[fun_prop] theorem continuous_hinge : Continuous hinge := by unfold hinge; fun_prop

theorem hinge_eq_zero (h : 0 ≤ u) : hinge u = 0 := by simpa [hinge]

theorem hinge_of_nonpos (h : u ≤ 0) : hinge u = 1 - exp u := by simpa [hinge]

theorem hinge_mem (u : ℝ) : hinge u ∈ Icc 0 1 := by simp [hinge, exp_nonneg]

def arches (u : ℝ) : ℝ := exp u * evenDist (exp (-u)) ^ 2

@[fun_prop] theorem continuous_arches : Continuous arches := by unfold arches; fun_prop

theorem abs_arches_le (u : ℝ) : |arches u| ≤ exp u := by
  rw [arches, abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (exp_nonneg u) (pow_le_one₀ (evenDist_nonneg _) (evenDist_le_one _))

theorem hasSum_hinge (u : ℝ) :
    HasSum (fun n : ℕ => oddOne n * hinge (u + log n)) ((exp (-u) - arches u) / 4) := by
  convert! (hasSum_odd_posPart (y := exp (-u)) (by linarith [exp_pos (-u)])).mul_left (exp u)
    using 1
  · ext n
    obtain rfl | pos := n.eq_zero_or_pos
    · simp
    rw [mul_left_comm, mul_max_of_nonneg _ _ (exp_nonneg u), hinge, exp_add, exp_log (by simpa)]
    simp [mul_sub, ← exp_add]
  · rw [arches, exp_neg]
    field_simp

end FontaineMazurTheory.Weil
