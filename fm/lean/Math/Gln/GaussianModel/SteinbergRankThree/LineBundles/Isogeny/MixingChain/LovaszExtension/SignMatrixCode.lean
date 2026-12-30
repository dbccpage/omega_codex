import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.MixingChain.LovaszExtension.Defs
import Gln.GaussianModel.MaassForms.HardSubspace.Permutations.PermutationCode
namespace SteinbergRankThree.Isogeny.GaussianMixingBounds
open Finset Filter
open Maass.HardSubspace₂.Permutations (exists_greedy card_ball_le)
variable {b : ℕ}

namespace Questions
def signs (v : Fin b × Fin b → Bool) (i j : Fin b) : ℤ := if v (i, j) then 1 else -1

def fourth (v : Fin b × Fin b → Bool) : ℤ := ∑ i, ∑ i', (∑ j, signs v i j * signs v i' j) ^ 2

theorem sum_rectangle (i i' j j' : Fin b) :
    ∑ v, signs v i j * signs v i' j * (signs v i j' * signs v i' j') ≤ (if i = i' then 2 ^ (b * b) else 0) + if j = j' then 2 ^ (b * b) else 0 := by
  by_cases h : i = i' ∨ j = j'
  · refine (sum_le_card_nsmul _ _ 1 fun v _ => by unfold signs; split_ifs <;> decide).trans ?_
    rcases h with h | h <;> simp [h] <;> positivity
  refine (sum_ninvolution (fun v => Function.update v (i, j) !v (i, j)) (fun v => ?_) (by simp) (by simp) (by simp)).trans_le (by positivity)
  obtain ⟨p, q⟩ := not_or.1 h
  have : signs (Function.update v (i, j) !v (i, j)) i j = -signs v i j := by cases e : v (i, j) <;> simp [signs, e]
  rw [this]; simp only [signs, Function.update_apply, Prod.mk.injEq, Ne.symm p, Ne.symm q, false_and, and_false, ite_false]; ring

theorem sum_fourth : ∑ v, fourth (b := b) v ≤ 2 * b ^ 3 * 2 ^ (b * b) := by
  simp only [fourth, sq, sum_mul_sum, sum_comm (γ := Fin b × Fin b → Bool) (α := Fin b)]
  grw [sum_rectangle]; simp [sum_add_distrib, ← mul_sum]; linarith

theorem card_fourth (p : 0 < b) : 2 ^ (b * b) ≤ 2 * #{v | fourth (b := b) v ≤ 4 * b ^ 3} := by
  have h (v : Fin b × Fin b → Bool) : 4 * b ^ 3 * (1 - if fourth v ≤ 4 * b ^ 3 then 1 else 0) ≤ fourth v := by
    have : 0 ≤ fourth v := by unfold fourth; positivity
    split_ifs <;> linarith
  have := (sum_le_sum fun v _ => h v).trans sum_fourth
  rw [← mul_sum, sum_sub_distrib] at this; simp at this
  zify; exact le_of_mul_le_mul_left (a := (b : ℤ) ^ 3) (by linarith) (by positivity)
end Questions
open Questions

theorem exists_code : ∀ᶠ b : ℕ in atTop, ∀ (A : Type) [Fintype A], Fintype.card A ≤ 2 ^ (b ^ 2 / 4) →
    ∃ ω : A → Matrix (Fin b) (Fin b) ℤ, IsCode ω ∧ ∀ a, ∑ i, ∑ i', (∑ j, ω a i j * ω a i' j) ^ 2 ≤ 4 * b ^ 3 := by
  filter_upwards [eventually_ge_atTop 2] with b two A _ l
  have e : Fintype.card (Fin b × Fin b) = b ^ 2 := by simp [sq]
  have half := card_fourth (b := b) (by omega)
  rw [← Fintype.card_subtype] at half
  have : Nonempty {v // fourth (b := b) v ≤ 4 * b ^ 3} := Fintype.card_pos_iff.1 (by linarith [Nat.two_pow_pos (b * b)])
  refine (exists_greedy (α := A) (V := {v // fourth (b := b) v ≤ 4 * b ^ 3}) (fun v w => 16 * hammingDist v.1 w.1 < Fintype.card (Fin b × Fin b))
    (fun _ _ => by rw [hammingDist_comm]; exact id) (d := (4 / 3) ^ Fintype.card (Fin b × Fin b)) (by positivity)
    (fun v => ?_) ?_).elim fun f h => ⟨fun a => signs (f a).1, ⟨by simp [signs], fun a a' n => ?_⟩, fun a => (f a).2⟩
  · refine le_trans ?_ (card_ball_le v.1)
    exact Nat.cast_le.2 (card_le_card_of_injOn Subtype.val (fun q m => mem_filter.2 ⟨mem_univ _, (mem_filter.1 m).2⟩) Subtype.val_injective.injOn)
  · calc _ ≤ ((5 / 4 : ℝ) ^ 4) ^ (b ^ 2 / 4) * (4 / 3) ^ b ^ 2 := by rw [e]; gcongr; exact (Nat.cast_le.2 l).trans (by push_cast; gcongr; norm_num)
      _ ≤ (5 / 4) ^ b ^ 2 * (4 / 3) ^ b ^ 2 := by rw [← pow_mul]; gcongr; norm_num; omega
      _ ≤ (5 / 4) ^ b ^ 2 * (4 / 3) ^ b ^ 2 * (6 / 5) ^ b ^ 2 / 2 := by
        rw [le_div_iff₀ two_pos]; gcongr; exact le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_left two 2))
      _ ≤ _ := by
        have := (Nat.cast_le (α := ℝ)).2 half; push_cast at this
        rw [← mul_pow, ← mul_pow, sq]; norm_num; linarith
  · refine (e.ge.trans (not_lt.1 (h n))).trans (Nat.mul_le_mul_left _ (card_le_card (monotone_filter_right _ fun p _ => ?_)))
    simp only [signs]; grind
