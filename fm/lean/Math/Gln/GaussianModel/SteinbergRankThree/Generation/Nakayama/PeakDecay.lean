import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Building.Peaks
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Analytic.Polydiscs

namespace SteinbergRankThree.CoordinateGeneration.Global
open Half Finset
open scoped NNReal

variable [Datum]

theorem exists_median {J : Type} [Fintype J] [Nonempty J] (x : J → Hs) :
    ∃ j, ∀ y, spread (x j) y ^ Fintype.card J ≤ (∏ i, spread (x i) y) ^ 3 := by
  obtain ⟨j, h⟩ := Finite.exists_min fun j => ∏ i, spread (x i) (x j)
  refine ⟨j, fun y => ?_⟩
  obtain ⟨k, l⟩ := Finite.exists_min fun i => spread (x i) y
  calc _ = ∏ _ : J, spread (x j) y := by simp
    _ ≤ ∏ i, spread (x i) (x j) * spread (x i) y := by gcongr with i; rw [spread_comm (x i)]; exact spread_triangle ..
    _ ≤ ∏ i, spread (x i) (x k) * spread (x i) y := by grw [prod_mul_distrib, prod_mul_distrib, h k]
    _ ≤ _ := by rw [← prod_pow]; gcongr with i; grw [spread_triangle _ y (x k), spread_comm y, l i, pow_three']

theorem exists_peaks (R) : ∃ s : Finset (GL (Fin 3) ℚ_[ℓ]), ∀ y ∈ region Hs R, ∃ γ : s, canon y ^ 2 ≤ ‖slash 2 γ peak y‖₊ := by
  obtain ⟨s, h⟩ := (Hs.peak_eq ▸ Hs.finitelyManyUpToPow_slash_bump Hs.peak_unit R).exists_le
  refine ⟨s, fun y r => ?_⟩
  obtain ⟨γ, c⟩ := exists_smul_mem_chamber y
  obtain ⟨δ, m, l⟩ := h γ.toGL y r
  exact ⟨⟨δ, m⟩, by simpa [nnnorm_slash γ.toGL, ← Hs.sl_smul, nnnorm_peak c] using l⟩

theorem exists_centres : ∃ K > (0 : ℝ≥0), ∃ x : GL (Fin 3) ℚ_[ℓ] → Hs, ∀ k ≠ 0, ∀ γ : Fin (18 * k) → GL (Fin 3) ℚ_[ℓ], ∃ j, ∀ y,
    (∏ i, ‖slash 2 (γ i) peak y‖₊) * (1 ⊔ spread (x (γ j)) y / K) ^ k ≤ canon y ^ (36 * k) := by
  obtain ⟨o⟩ := Leaf.nonempty (P := Hs)
  have p := ell_pos; have q := height_pos o
  have D (γ y) : ‖slash 2 γ peak y‖₊ ^ 6 * spread (γ⁻¹ • o) y ≤ (height o * ℓ) ^ 2 * canon y ^ 12 := by
    grw [← spread_smul γ, smul_inv_smul, spread_le_height, nnnorm_slash]
    refine le_trans (le_of_eq ?_) (by grw [peak_pow_mul_height] :
      (height o * ((‖peak (γ • y)‖₊ / canon (γ • y) ^ 2) ^ 3 * height (γ • y))) ^ 2 * canon y ^ 12 ≤ _)
    ring
  refine ⟨(height o * ℓ) ^ 6, by positivity, (·⁻¹ • o), fun k n γ => ?_⟩
  have : NeZero k := ⟨n⟩
  refine (exists_median fun i => (γ i)⁻¹ • o).imp fun j h y => ?_
  rcases le_total (spread ((γ j)⁻¹ • o) y / (height o * ℓ) ^ 6) 1 with l | l
  · grw [sup_of_le_left l, prod_le_pow_card _ _ _ fun i _ => slash_peak_le (γ i) y, card_fin]; apply le_of_eq; ring
  rw [sup_of_le_right l, div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  refine le_of_pow_le_pow_left₀ (n := 18) (by simp) zero_le ?_
  have E := pow_le_pow_left' (prod_le_pow_card univ _ _ fun i _ => D (γ i) y) 3
  grw [prod_mul_distrib, prod_pow, mul_pow, ← h, card_fin, Fintype.card_fin] at E
  convert E using 1 <;> ring

end SteinbergRankThree.CoordinateGeneration.Global
