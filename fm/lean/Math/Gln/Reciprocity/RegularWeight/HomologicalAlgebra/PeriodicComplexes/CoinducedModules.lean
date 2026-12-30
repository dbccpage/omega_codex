import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Abel

namespace ChangeOfWeight.CommutingOperatorCoinvariants

section
variable {ι : Type} [DecidableEq ι] {M : ℕ} [NeZero M] {Y : Type} [AddCommGroup Y]

theorem coord_good (l : ι) (S : Finset ι) (hl : l ∉ S) (x : (ι → ZMod M) → Y) (b : ι → (ι → ZMod M) → Y)
    (hb : ∀ e, x (e - Pi.single l 1) - x e = ∑ k ∈ S, (b k (e - Pi.single k 1) - b k e)) :
    ∃ (c : (ι → ZMod M) → Y) (b' : ι → (ι → ZMod M) → Y), ∀ e,
      x e - ∑ i ∈ Finset.range M, c (e - i • Pi.single l 1) =
        ∑ k ∈ S, (b' k (e - Pi.single k 1) - b' k e) := by
  refine ⟨fun e => if e l = 0 then x e else 0,
    fun k e => -∑ i ∈ Finset.range (e l).val, b k (e - i • Pi.single l 1), fun e => ?_⟩
  have hN : ∑ i ∈ Finset.range M, (fun e => if e l = 0 then x e else 0) (e - i • Pi.single l 1)
      = x (e - (e l).val • Pi.single l 1) := by
    rw [Finset.sum_eq_single (e l).val]
    · simp
    · intro i hi hne
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul, mul_one, ite_eq_right_iff]
      intro h
      exfalso
      apply hne
      have h2 : ((i : ℕ) : ZMod M) = e l := (sub_eq_zero.1 h).symm
      rw [← h2, ZMod.val_cast_of_lt (Finset.mem_range.1 hi)]
    · intro h
      exact absurd (Finset.mem_range.2 (ZMod.val_lt _)) h
  have hT : x e - x (e - (e l).val • Pi.single l 1) =
      -∑ i ∈ Finset.range (e l).val,
        (x (e - i • Pi.single l 1 - Pi.single l 1) - x (e - i • Pi.single l 1)) := by
    have := Finset.sum_range_sub (fun i => x (e - i • Pi.single l 1)) (e l).val
    simp only [succ_nsmul, ← sub_sub, zero_smul, sub_zero] at this
    rw [this]
    abel
  rw [hN, hT]
  simp only [hb]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hv : (e - Pi.single k (1 : ZMod M) : ι → ZMod M) l = e l := by
    rw [Pi.sub_apply, Pi.single_eq_of_ne (show l ≠ k by rintro rfl; exact hl hk), sub_zero]
  rw [hv, Finset.sum_sub_distrib]
  simp only [sub_right_comm e _ (Pi.single k 1)]
  abel

end
end ChangeOfWeight.CommutingOperatorCoinvariants
