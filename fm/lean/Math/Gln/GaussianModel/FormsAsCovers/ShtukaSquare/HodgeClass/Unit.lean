import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.HodgeClass.Height

noncomputable section
namespace FormsAsCovers.Blur.Hodge
open Grand Chain 𝔸 MeasureTheory
variable {n a k : ℕ} {c : Chain n} {R : ℝ}

variable (n) in
def termUnit (a j : ℕ) : Exponent n := ⟨term n a j - term n a j 0 • bell n, by simp, by rw [← Test.mirror_apply_zero, map_sub, map_smul, mirror_term]; simp⟩

theorem level_widen_dvd (R) (φ : Test (Fin n) ℝ) : (widen R φ).level ∣ φ.level := by
  unfold widen; split_ifs
  · rfl
  · simpa using Test.level_dilate_dvd (a := idele _ 1) one_ne_zero (by simp [one_mem]) (by simp [one_mem]) φ

theorem seminorm_widen_le (p : 0 < R) (φ : Test (Fin n) ℝ) (k) : (widen R φ).seminorm k ≤ (max 1 R * max 1 R⁻¹) ^ k * φ.seminorm k := by
  simpa [widen, p.ne', abs_of_pos p] using Test.seminorm_dilate_le (idele (.mk0 R p.ne') 1) φ k

theorem level_termUnit (a j) : (termUnit n a j).val.level ∣ 1 := by
  have h : (spread (2 ^ j) (bell n)).level ∣ 1 := (Test.level_smul_dvd ..).trans ((level_widen_dvd ..).trans (by simp))
  exact Test.level_sub_dvd ((Test.level_smul_dvd ..).trans (Test.level_add_dvd h ((Test.level_mirror_dvd _).trans h))) ((Test.level_smul_dvd ..).trans (by simp))

theorem summable_gauge (l : k < a) : Summable fun j => (termUnit n a j).gauge k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le l.le
  refine ((((summable_dyadic (a := d) (by omega)).mul_left (2 * factor n (k + d))).add (hasSum_term_zero (n := n) l.ne_bot).summable).mul_right ((bell n).seminorm k)).of_nonneg_of_le
    (fun _ => Test.gauge_nonneg ..) fun j => (Test.gauge_le (level_termUnit ..) one_ne_zero le_rfl).trans ?_
  have o : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ one_le_two
  have := factor_nonneg (n := n) (a := k + d); have := (bell n).seminorm_nonneg k
  rw [Nat.cast_one, one_pow, one_mul, add_mul]
  refine (Test.seminorm_sub_le ..).trans (add_le_add ?_ (by rw [Test.seminorm_smul, Real.norm_of_nonneg ((isTheta_term ..).nonneg 0)]))
  rw [term, mirror_spread (by positivity), mirror_bell, Test.seminorm_smul, Real.norm_of_nonneg (by positivity), spread]
  grw [Test.seminorm_add_le, Test.seminorm_smul, Real.norm_of_nonneg (by positivity), seminorm_widen_le (by positivity), seminorm_widen_le (by positivity)]
  rw [inv_inv, max_eq_right o, max_eq_left (inv_le_one_of_one_le₀ o)]
  grw [inv_le_one_of_one_le₀ (one_le_pow₀ (n := n) o), pow_add]; exact le_of_eq (by field_simp; ring)

theorem IsGeneric.hasSum_val [HasField n] (h : IsGeneric c) (z : a ≠ 0) : HasSum (fun j => c.val (termUnit n a j)) (height a c - divisor c (bell n)) := by
  simpa only [h.val_eq, termUnit, h.proper.divisor_sub, h.proper.divisor_smul, one_mul] using!
    (h.hasHeight z).summable.hasSum.sub ((hasSum_term_zero (n := n) z).mul_right (divisor c (bell n)))

end FormsAsCovers.Blur.Hodge
