import Gln.GaussianModel.RankTwo.Lift.TwistedBlock.LatticeIsTwistedBlock
import Gln.GaussianModel.RankTwo.Lift.TwistedBlock.Twisted
import Gln.GaussianModel.RankTwo.Lift.MatchedUnits.Main

noncomputable section

namespace RankTwoForms.Lift

open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField

variable {Θ L : ℝ}

@[simps] def Numbers.chosen (Θ L : ℝ) : Numbers := ⟨Θ, L⁻¹ - L⁻¹ ^ 12, L ^ 63, L ^ 156, L ^ 312⟩

private theorem less (l : 99 ≤ L) (i j : ℕ) (h : i < j := by norm_num) : 99 * L ^ i ≤ L ^ j ∧ 0 < L ^ i :=
  ⟨le_trans (by rw [pow_succ']; gcongr) (pow_le_pow_right₀ (by linarith) (Nat.succ_le_of_lt h)), by positivity⟩

theorem Numbers.chosen_ordered (h : 2 ≤ Θ) (l : 99 ≤ L) (l' : Θ ≤ L) : (chosen Θ L).Ordered := by
  have : 0 < L := by positivity
  refine ⟨h, ⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> dsimp only [chosen, Numbers.m, Numbers.θ]
  · field_simp; linarith [less l 0 62, less l 51 62]
  · exact (sub_le_self _ (by positivity)).trans (inv_le_one_of_one_le₀ (by linarith))
  · grw [l']; linarith [less l 2 63]
  · linarith [less l 63 156]
  · linarith [less l 156 312]

theorem twistedBlocks : TwistedBlocks := by
  obtain ⟨C, hC⟩ : ∃ C, C = 14 * 313 * 99 := ⟨_, rfl⟩
  refine ⟨C, fun Θ h => ?_⟩
  have c : 99 ≤ C := by omega
  have Θ1 : 1 ≤ Θ := by linarith
  have big : 999 * Θ ^ 4 ≤ Θ ^ 14 := by rw [pow_add Θ 10 4]; gcongr; exact le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two h 10)
  have l : 99 ≤ Θ ^ 14 := by linarith [one_le_pow₀ (n := 4) Θ1]
  have o := Numbers.chosen_ordered h l (le_self_pow₀ Θ1 (by norm_num))
  have cube : Θ ^ 30 ≤ (Θ ^ 14) ^ 3 := by rw [← pow_mul]; exact pow_le_pow_right₀ Θ1 (by norm_num)
  rw [show Θ ^ C = ((Θ ^ 14) ^ 313) ^ 99 by rw [hC, pow_mul, pow_mul]]
  generalize Θ ^ 14 = L at *
  have L0 : 0 < L := by positivity
  have top : L ^ 313 ≤ (L ^ 313) ^ 99 := le_self_pow₀ (by linarith only [less l 0 313]) (by norm_num)
  refine ⟨.chosen Θ L, rfl, o, le_trans (by rw [Numbers.chosen_A]; linarith only [less l 312 313]) top, fun K _ _ P 𝒦 hH hη mass r => ?_⟩
  have η0 := 𝒦.η_pos
  have η (k) (h : k ≤ 99) : 𝒦.η * 𝒦.H ^ k ≤ 1 := le_trans (by gcongr; exacts [𝒦.one_le, h.trans c]) hη
  have two : L ^ 156 + L ^ 63 + 2 ≤ 2 * L ^ 156 := by linarith only [less l 63 156, less l 0 156]
  have one : L ^ 156 ≤ L ^ 156 + L ^ 63 + 2 := by linarith only [less l 63 156]
  have sq : L ^ 312 ≤ (L ^ 156 + L ^ 63 + 2) ^ 2 := by rw [pow_mul L 156 2]; gcongr
  have fits : 𝒦.Fits (.chosen Θ L) L⁻¹ (L ^ 156 + L ^ 63 + 2) := by
    refine ⟨𝒦.hasDivision, 𝒦.hasMatched, ⟨o, ⟨by positivity, pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith only [l]))⟩, ?_,
      (pow_mul L 156 2).ge, ?_, η 30 (by norm_num), mass⟩, ⟨by linarith only [sq, less l 0 312], le_trans ?_ hH, η 99 le_rfl⟩, by positivity, ?_,
      sub_add_cancel .., rfl, ?_, ?_, sq⟩ <;> try dsimp only [Numbers.chosen]
    · exact cube.trans_eq (by field_simp)
    · linarith only [less l 312 313, top.trans hH]
    · gcongr; grw [two]; linarith only [less l 312 313]
    · rwa [mul_inv_le_iff₀ L0, one_mul]
    · grw [← one]; exact le_of_eq (by field_simp)
    · linarith only [two, less l 156 312]
  refine (fits.block r).twisted r.sample ⟨one, ?_⟩ (by omega)
  rw [Numbers.chosen_n, show (1 + L⁻¹) * L ^ 156 = L ^ 156 + L ^ 155 by field_simp]
  linarith only [less l 63 155, less l 0 155]

end RankTwoForms.Lift
