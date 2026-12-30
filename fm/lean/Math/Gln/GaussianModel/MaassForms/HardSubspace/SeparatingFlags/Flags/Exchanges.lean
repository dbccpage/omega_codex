import Gln.GaussianModel.MaassForms.HardSubspace.Scales.BlockSwaps
import Gln.GaussianModel.MaassForms.HardSubspace.Conditioning.BiasFlagCovariance

noncomputable section
namespace Maass.HardSubspace₂.SeparatingFlags₂.Flags
open GaussianFoundations GaussianFoundations.Flag Lin.Sub Scales Function
open scoped symmDiff

theorem enflo_inequality {α : Type} [Lattice α] [BoundedOrder α] [RankLattice α] {f g : Map α α} (e : f.IsEmb) (e' : g.IsEmb) (i : ∀ X, f (f X) = X)
    (c : ∀ X, f (g X) = g (f X)) (y : GaussianFoundations.Flag α) : d2 y ((y.map g).map f) ^ 2 ≤ d2 y (y.map f) ^ 2 + d2 y (y.map g) ^ 2 := by
  have q := quadrilateral y (y.map f) ((y.map g).map f) (y.map g)
  have u : d2 (y.map f) (y.map g) = d2 y ((y.map g).map f) := by rw [← e.d2]; congr; ext1; exact i _
  have v : d2 ((y.map g).map f) (y.map g) = d2 y (y.map f) := by rw [← e'.d2 y, d2_comm]; congr 1; ext1; exact c _
  rw [u, v, e.d2, d2_comm (y.map g)] at q; linarith

variable {L : Lin} [Ranked L] {ι κ : Type} [Finite ι] [Finite κ] {M i j : ℕ} {C l : ℝ}

theorem moved_le {f : Map (L.Sub ι) (L.Sub ι)} (e : f.IsEmb) (y x : SubspaceFlag₂ L ι) : measureRootMeanSquare (gap y (y.map f)) ≤ 2 * measureRootMeanSquare (gap y x) + measureRootMeanSquare (gap x (x.map f)) := by
  have : measureRootMeanSquare (gap (x.map f) (y.map f)) = measureRootMeanSquare (gap y x) := by rw [rootMeanSquare_gap, rootMeanSquare_gap, e.d2, d2_comm]
  linarith [rootMeanSquare_triangle y x (y.map f), rootMeanSquare_triangle x (x.map f) (y.map f)]

theorem pair_nonpos {y : SubspaceFlag₂ L ι} (h : Condition.Semistable y) (x : SubspaceFlag₂ L κ) : (y.map (spread (.prodComm ι κ))).pair (x.map (spread (.refl _))) ≤ 0 := by
  rw [show y.map (spread (.prodComm ι κ)) = y.map (repeats κ) by ext; exact .trans (by simp) mem_right.symm]
  refine (integrates_pair ..).le .zero fun t => ?_
  have z := Condition.bias_top (κ := κ) y
  rw [Condition.bias, show (⊤ : L.Sub κ).left ι = ⊤ by ext; simp, meanOn_top, h.mean, mul_zero] at z
  rw [z, ite_self, sub_zero, show x.map (spread (.refl (κ × ι))) t = (x t).left ι by ext; simp]; exact h.le _

theorem norm_le_whole [Nonempty ι] {y : SubspaceFlag₂ L ι} (h : Condition.Semistable y) : ‖y‖ ^ 2 ≤ whole y ^ 2 * Nat.card ι := by
  linarith [displacement_eq y ▸ h.far, sq_nonneg ‖y‖]

theorem whole_le [Nonempty ι] (y : SubspaceFlag₂ L ι) {x : SubspaceFlag₂ L ι} (h : ∀ t, ∃ Y : L.Sub Unit, Y.pow ι = x t) : whole y ≤ 2 * measureRootMeanSquare (gap y x) := by
  have : x.map (spread (.prodComm ι ι)) = x.map (spread (.refl _)) := by
    ext t; obtain ⟨Y, e⟩ := h t; simpa [← e] using forall_comm
  refine (rootMeanSquare_triangle _ (x.map (spread (.prodComm ι ι))) _).trans_eq ?_
  rw [gap_spread, this, gap_spread, rootMeanSquare_comm x, two_mul]

theorem block_double (o : 2 ^ (i + 1) ≤ M) : (block 0 (2 ^ (i + 1)) : Set (Fin M)) = block 0 (2 ^ i) ∆ (blockSwap (2 ^ i) (2 ^ i) ⁻¹' block 0 (2 ^ i)) := by
  ext; simp only [Set.mem_symmDiff]; grind [swapNat]

def halves (y : SubspaceFlag₂ L (Bits M)) (i : ℕ) : ℝ := measureRootMeanSquare (gap (y.map (push (blockSwap (2 ^ i) (2 ^ i)))) y)

theorem disp_block_le_add_sum_halves (y : SubspaceFlag₂ L (Bits M)) (l : i ≤ j) (o : 2 ^ j ≤ M) :
    exchangeDisplacement y (block 0 (2 ^ j)) / √2 ^ j ≤ exchangeDisplacement y (block 0 (2 ^ i)) / √2 ^ i + 2 * ∑ l ∈ .Ico i j, halves y l / √2 ^ l := by
  induction j, l using Nat.le_induction with
  | base => simp
  | succ j l ih =>
    have p : 0 ≤ halves y j := measureRootMeanSquare_nonneg _
    have q : 0 ≤ exchangeDisplacement y (block 0 (2 ^ j)) := measureRootMeanSquare_nonneg _
    have a := disp_le_add_rms_gap (y.map (push (blockSwap (2 ^ j) (2 ^ j)))) y (block 0 (2 ^ j))
    rw [exchangeDisplacement, ex_push] at a
    have b : exchangeDisplacement y (block 0 (2 ^ (j + 1))) ≤ √2 * (exchangeDisplacement y (block 0 (2 ^ j)) + 2 * halves y j) := by
      refine le_of_sq_le_sq ?_ (by positivity)
      grw [block_double o, disp_symmDiff_sq_le, mul_pow, Real.sq_sqrt zero_le_two, two_mul]
      exact add_le_add (pow_le_pow_left₀ q (le_add_of_nonneg_right (by positivity)) _) (pow_le_pow_left₀ (measureRootMeanSquare_nonneg _) a _)
    grw [b, pow_succ', mul_div_mul_left _ _ (by positivity), add_div, ih (by omega), Finset.sum_Ico_succ_top l]; exact le_of_eq (by ring)

theorem close_of_swap {a m} {y : SubspaceFlag₂ L (Bits M)} (h : Scales.Lowers y (.pull (· ∘ blockSwap a m)) l) : Close (y.map (push (blockSwap a m))) y l :=
  have i : Involutive (blockSwap (M := M) a m) := fun p => Fin.ext (by simp only [blockSwap_val, swapNat]; grind)
  close_of_le i fun t v k => (mem_push_equiv (e := i.toPerm)).2 (by simpa using h t v k)

theorem close_of_bit {P : Type} [Finite P] [DecidableEq P] {y : SubspaceFlag₂ L (P → Bool)} {p : P}
    (h : ∀ a b t, ∀ v ∈ y t, (fun u => if u p = a then v (update u p b) else 0) ∈ y (t - l)) :
    Close (y.map (push (side ∅))) (y.map (push (side {p}))) l := by
  have {e f : P ↪ P ⊕ P} (A : Apart {p} e f) t : push e (y t) ≤ push f (y (t - l)) := fun v m => mem_push.2 fun z => by
    convert sum_mem (t := .univ) fun a _ => h a (z (e p)) t _ (mem_push.1 m (update z (f p) a)) with u
    simp only [Finset.sum_apply, Finset.sum_ite_eq, Finset.mem_univ, ite_true]; congr 1
    have n q : e q ≠ f p := by simp [A q p]
    refine extend_eq (fun q => ?_) fun q k => ?_
    · rcases eq_or_ne q p with rfl | o
      · rw [extend_apply' _ _ _ (by simpa), update_self]
      · rw [← (A q q).2 ⟨rfl, o⟩, extend_at, update_of_ne o]
    by_cases o : ∃ r, e r = q
    · obtain ⟨r, rfl⟩ := o
      obtain rfl : r = p := by_contra fun o => k ⟨r, ((A r r).2 ⟨rfl, o⟩).symm⟩
      simp
    · rw [extend_apply' _ _ _ o, update_of_ne fun o => k ⟨p, o.symm⟩]
  exact fun t => ⟨this (apart_base _) t, this (apart_base _).symm t⟩

variable [NeZero M]

def unit (a b : Bool) : Mat (Bits M) (Bits M) := .of fun v u => if u 0 = a then v (update u 0 b) else 0

structure Regular (y : SubspaceFlag₂ L (Bits M)) (C : ℝ) : Prop where
  pos : 0 < C
  bit (a b) : Scales.Lowers y (unit a b) C
  half (i : ℕ) : 2 ^ i < M → Scales.Lowers y (.pull (· ∘ blockSwap (2 ^ i) (2 ^ i))) (C * Real.log (2 * 2 ^ i))

namespace Regular
variable {y : SubspaceFlag₂ L (Bits M)} (h : Regular y C)
include h

theorem close (o : 2 ^ i < M) : Close (y.map (push (blockSwap (2 ^ i) (2 ^ i)))) y ((i + 1) * C) := (close_of_swap (h.half i o)).mono <| by
  have := h.pos
  grw [← pow_succ', Real.log_pow, Real.log_le_sub_one_of_pos two_pos]; push_cast; linarith

theorem doublingTower_block_of_le (o : 2 ^ i ≤ M) : IsDoublingTower y (fun i => block 0 (2 ^ i)) (fun i => blockSwap (2 ^ i) (2 ^ i)) i C where
  pos := h.pos
  succ j k := block_double ((Nat.pow_le_pow_right two_pos k).trans o)
  sub := by have := i.two_pow_pos; grind
  fix j k p n := Fin.ext (by have := Nat.pow_le_pow_right two_pos k; simp only [blockSwap_val, swapNat, mem_block] at n ⊢; split_ifs <;> omega)
  zero := by convert close_of_bit (y := y) (p := 0) (l := C) fun a b t v m => by simpa [unit] using h.bit a b t v m
             ext; simp
  half j k := h.close ((Nat.pow_lt_pow_right one_lt_two k).trans_le o)

theorem upper (o : 2 ^ i ≤ M) : exchangeDisplacement y (block 0 (2 ^ i)) ≤ 31 * C * √2 ^ i := (h.doublingTower_block_of_le o).tower.upper

end Regular
end Maass.HardSubspace₂.SeparatingFlags₂.Flags
