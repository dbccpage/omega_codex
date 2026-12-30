import Mathlib

open Finset Real

namespace FontaineMazurTheory.DeRham.Tate

theorem exists_slow {J : ℕ} (hJ : 2 ≤ J) (g : Finset ℕ → ℝ) {a K : ℝ} (hK : 0 < K)
    (upper : g (range J) ≤ J ^ 2 * a) (lower : ∀ A ⊆ range J, #A ^ 2 * (a - K * log J) ≤ g A) :
    ∃ A ⊆ range J, A.Nonempty ∧ (#A - 2) * g A + #A * a - ∑ i ∈ A, g (A.erase i) ≤ 4 * K * #A ^ 2 := by
  have all : range J ∈ (range J).powerset.filter (·.Nonempty) := by simp; omega
  obtain ⟨A, mem, best⟩ := exists_max_image _ (fun A => 2 * K * log #A - g A / #A ^ 2) ⟨_, all⟩
  obtain ⟨sub, ne⟩ : A ⊆ range J ∧ A.Nonempty := by simpa using mem
  have pos : (0 : ℝ) < #A := by exact_mod_cast ne.card_pos
  have hJ' : (1 : ℝ) < J := by exact_mod_cast hJ
  obtain ⟨f, hf⟩ : ∃ f, g A = #A ^ 2 * f := ⟨g A / #A ^ 2, by field_simp⟩
  have low : a - K * log J ≤ f := le_of_mul_le_mul_left (hf ▸ lower A sub) (by positivity)
  simp only [hf, mul_div_cancel_left₀ _ (pow_pos pos 2).ne'] at best
  have large : K * log J ≤ 2 * K * log #A := by
    have := best _ all
    rw [card_range] at this
    linarith [(div_le_iff₀' (by positivity)).2 upper]
  have one : (1 : ℝ) < #A := (log_pos_iff pos.le).1 (by nlinarith [log_pos hJ'])
  have each (i) (hi : i ∈ A) : (#A - 1) ^ 2 * f - 2 * K * (#A - 1) ≤ g (A.erase i) := by
    have p : (0 : ℝ) < #A - 1 := by linarith
    have card : (#(A.erase i) : ℝ) = #A - 1 := cast_card_erase_of_mem hi
    have h := best (A.erase i) (mem_filter.2 ⟨mem_powerset.2 ((erase_subset _ _).trans sub),
      card_pos.1 (by exact_mod_cast card ▸ p)⟩)
    have l := log_le_sub_one_of_pos (div_pos pos p)
    rw [log_div pos.ne' p.ne'] at l
    rw [card] at h
    have : f - 2 * K * (#A / (#A - 1) - 1) ≤ g (A.erase i) / (#A - 1) ^ 2 := by nlinarith
    refine le_trans (le_of_eq ?_) ((le_div_iff₀ (by positivity)).1 this)
    field_simp
    ring
  have total := card_nsmul_le_sum _ _ _ each
  rw [nsmul_eq_mul] at total
  have : a - f ≤ 2 * K * #A := by nlinarith [log_le_self pos.le]
  refine ⟨A, sub, ne, ?_⟩
  rw [hf]
  nlinarith [mul_le_mul_of_nonneg_left this pos.le, mul_pos hK pos]

end FontaineMazurTheory.DeRham.Tate
