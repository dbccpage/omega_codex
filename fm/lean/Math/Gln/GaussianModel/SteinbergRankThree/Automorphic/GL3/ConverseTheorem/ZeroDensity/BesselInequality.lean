import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.ZeroDensity.Exponential
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.ZeroDensity.TuranPowerSums

namespace AutomorphicGLn.Density
open Finset ComplexConjugate AutomorphicGLn.Converse.Zeros
open scoped ComplexOrder

variable {ι : Type} [Fintype ι] {B : ℕ} {ε : ℝ}

open Matrix in
theorem halasz_montgomery_inequality₂ {G H : Matrix ι ι ℂ} (hG : G.PosSemidef) (hH : (H - G).PosSemidef) (o : ι) (μ : ℝ) :
    2 * μ * ∑ j, ‖G o j‖ ≤ μ ^ 2 * ‖G o o‖ + ∑ i, ∑ j, ‖H i j‖ := by
  classical
  choose u one hu using fun j => Complex.exists_norm_eq_mul_self (G o j)
  have row : (G *ᵥ u) o = (∑ j, ‖G o j‖ : ℝ) := by simp [mulVec, dotProduct, hu, mul_comm]
  have col : star u ⬝ᵥ G.col o = (∑ j, ‖G o j‖ : ℝ) := by
    rw [← Complex.conj_ofReal, ← row]
    simp [mulVec, dotProduct, ← hG.1.apply _ o, mul_comm]
  have top : (star u ⬝ᵥ H *ᵥ u).re ≤ ∑ i, ∑ j, ‖H i j‖ := (Complex.re_le_norm _).trans <| norm_sum_le_of_le _ fun i _ => by
    simpa [one, mulVec, dotProduct] using norm_sum_le univ fun j => H i j * u j
  have a := (hH.dotProduct_mulVec_nonneg u).1
  have b := (hG.dotProduct_mulVec_nonneg (u - (μ : ℂ) • Pi.single o 1)).1
  generalize ∑ j, ‖G o j‖ = S at row col
  simp [sub_mulVec] at a
  simp [mulVec_sub, mulVec_smul, row, col] at b
  nlinarith [mul_le_mul_of_nonneg_left (G o o).re_le_norm (sq_nonneg μ)]

theorem detect {g W z} (h : IsNeg ε 0 B g W) (ε0 : 0 ≤ ε) (ε1 : ε ≤ 1) (hz : z ∈ W) (big : 1 / 2 ≤ ‖z‖) :
    1 ≤ (2 ^ B) ^ 16 * (∑ l ∈ range B, ‖g (2 * B + l)‖ + B * ε ^ B) := by
  have le : #(univ : Finset W) ≤ B := by simpa using h.card
  let a : W := ⟨z, 0, Multiset.count_pos.2 hz⟩
  have B1 : 1 ≤ B := (card_pos.2 ⟨a, mem_univ _⟩).trans_le le
  refine (turan (z := fun i : W => (i : ℂ)) univ (fun _ _ => h.norm _ Multiset.coe_mem) (mem_univ a) big (2 * B) fun l hl => ?_).trans
    (mul_le_mul_of_nonneg_right ?_ (by positivity))
  · rw [sum_eq_multiset_sum, Multiset.map_univ W (· ^ (2 * B + l + 1))]
    grw [norm_le_add_norm_add' (g (2 * B + l)) (Multiset.sum _), h.error, zero_mul, add_zero,
      pow_le_pow_of_le_one ε0 ε1 (show B ≤ 2 * B + l + 1 by omega),
      ← single_le_sum (f := fun l => ‖g (2 * B + l)‖) (fun _ _ => norm_nonneg _) (mem_range.2 (hl.trans_le le))]
    linarith
  · calc _ ≤ (5 : ℝ) ^ (3 * B) * 440 ^ B := by gcongr <;> first | omega | norm_num
      _ ≤ _ := by rw [pow_mul, ← mul_pow, pow_right_comm]; gcongr; norm_num

theorem sum_norm_expCoeff_le {g : ι → ℕ → ℂ} {near : Finset ι} (ε0 : 0 < ε) (ε1 : ε ≤ 1 / 2) (bound : ∀ j l, ‖g j l‖ ≤ B)
    (far : ∀ j ∉ near, ∃ W, IsNeg ε 0 B (g j) W) {l : ℕ} (lo : 2 * B ≤ l) (hi : l ≤ 3 * B) :
    ∑ j, ‖expo (g j) l * l‖ ≤ (2 ^ B) ^ 7 * (#near + Fintype.card ι * ε ^ B) := by
  classical
  have each (j) : ‖expo (g j) l‖ ≤ 2 ^ (B + l) * ((if j ∈ near then 1 else 0) + ε ^ B) := by
    split_ifs with h
    · grw [norm_coeffOfLogDeriv_le (B := B) one_pos (by simpa using bound j), one_pow, ← pow_nonneg ε0.le, add_zero]
    obtain ⟨W, h⟩ := far j h
    refine le_of_mul_le_mul_left ((norm_expCoeff_le_of_isNeg ε0 ε1 h l).trans ?_) (pow_pos ε0 B)
    grw [pow_le_pow_of_le_one ε0.le (by linarith) lo]
    exact le_of_eq (by ring)
  have size : (2 ^ (B + l) * l : ℝ) ≤ (2 ^ B) ^ 7 := calc
    _ ≤ (2 ^ (B + l) * 2 ^ l : ℝ) := by gcongr; exact mod_cast Nat.lt_two_pow_self.le
    _ ≤ _ := by rw [← pow_add, ← pow_mul]; exact pow_le_pow_right₀ one_le_two (by omega)
  simp only [norm_mul, Complex.norm_natCast, ← sum_mul]
  grw [sum_le_sum fun j _ => each j, ← size, ← mul_sum, mul_right_comm]
  simp [sum_add_distrib]

theorem card_le_pow {G : ι → ι → ℕ → ℂ} (o : ι) (near : ι → Finset ι) (B1 : 1 ≤ B) (hε : ε = (2 ^ 46)⁻¹)
    (pos : ∀ l, (Matrix.of (G · · l)).PosSemidef) (bound : ∀ i j l, ‖G i j l‖ ≤ B) (few : ∀ i, #(near i) ≤ B)
    (far : ∀ i, ∀ j ∉ near i, ∃ W, IsNeg ε 0 B (G i j) W ∧ (i = o → ∃ z ∈ W, 1 / 2 ≤ ‖z‖)) :
    (Fintype.card ι : ℝ) ≤ (2 ^ B) ^ 46 := by
  classical
  have ε0 : 0 < ε := by rw [hε]; positivity
  have ε1 : ε ≤ 1 / 2 := by rw [hε]; norm_num
  have e : ε ^ B = ((2 ^ B) ^ 46)⁻¹ := by rw [hε, inv_pow, pow_right_comm]
  have two : (2 : ℝ) ≤ 2 ^ B := le_self_pow₀ one_le_two (by omega)
  have hB : (B : ℝ) ≤ 2 ^ B := mod_cast Nat.lt_two_pow_self.le
  obtain ⟨μ, μ0, hμ⟩ : ∃ μ > (0 : ℝ), Fintype.card ι = μ * (2 ^ B) ^ 20 :=
    have : Nonempty ι := ⟨o⟩; ⟨Fintype.card ι / (2 ^ B) ^ 20, by positivity, by field_simp⟩
  have upper : ∀ l ∈ range B, 2 * μ * ∑ j, ‖G o j (2 * B + l)‖ ≤ μ ^ 2 * 2 ^ B + (2 ^ B) ^ 7 * (2 ^ B + Fintype.card ι * ε ^ B) * Fintype.card ι := by
    refine fun l hl => (halasz_montgomery_inequality₂ (H := .of fun i j => expo (G i j) (2 * B + l + 1) * (2 * B + l + 1 : ℕ)) (pos (2 * B + l))
      (by simp only [Nat.cast_add_one]; exact posSemidef_expCoeff_sub pos _) o μ).trans (add_le_add (by grw [Matrix.of_apply, bound, hB]) ?_)
    refine (sum_le_card_nsmul _ _ _ fun i _ => ?_).trans (nsmul_eq_mul' _ _).le
    exact (sum_norm_expCoeff_le ε0 ε1 (bound i) (fun j h => (far i j h).imp fun _ => And.left) (by omega) (by grind)).trans (by grw [few, hB])
  have lower : ∀ j ∈ univ, 1 ≤ (if j ∈ near o then 1 else 0) + (2 ^ B) ^ 16 * (∑ l ∈ range B, ‖G o j (2 * B + l)‖ + 2 ^ B * ε ^ B) := fun j _ => by
    split_ifs with h
    · exact le_add_of_nonneg_right (by positivity)
    obtain ⟨W, h, big⟩ := far o j h
    obtain ⟨z, hz, big⟩ := big rfl
    exact (detect h ε0.le (by linarith) hz big).trans (by grw [hB, zero_add])
  replace upper := sum_le_sum upper
  replace lower := sum_le_sum lower
  rw [← mul_sum, sum_comm, sum_const, card_range, nsmul_eq_mul] at upper
  simp only [sum_add_distrib, ← mul_sum, sum_boole, sum_const, nsmul_eq_mul, card_univ, filter_mem_eq_inter, univ_inter] at lower
  grw [hB, hμ, e] at upper
  grw [few, hB, hμ, e] at lower
  rw [hμ]
  generalize ∑ j, ∑ l ∈ range B, ‖G o j (2 * B + l)‖ = S at upper lower
  generalize (2 : ℝ) ^ B = X at two upper lower
  have X1 := one_le_two.trans two
  have X0 := two_pos.trans_le two
  have hS : S ≤ X ^ 2 * μ + X ^ 29 / 2 := le_of_mul_le_mul_left (upper.trans (le_of_eq (by field_simp; ring))) (by positivity)
  have : μ * X ^ 20 ≤ X + X ^ 18 * μ + X ^ 45 / 2 + μ / X ^ 9 := by
    grw [hS, mul_one] at lower
    exact lower.trans (le_of_eq (by field_simp; ring))
  linarith [div_le_self μ0.le (one_le_pow₀ (n := 9) X1), le_mul_of_one_le_left μ0.le (one_le_pow₀ (n := 18) X1),
    show 2 ^ 2 * (X ^ 18 * μ) ≤ X ^ 2 * (X ^ 18 * μ) by gcongr, show 2 * X ^ 45 ≤ X * X ^ 45 by gcongr,
    show 2 ^ 44 * X ≤ X ^ 44 * X by gcongr]

end AutomorphicGLn.Density
