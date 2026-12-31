import Gln.GaussianModel.MaassForms.HardSubspace.Scales.BitExchange
import Gln.GaussianModel.MaassForms.HardSubspace.Scales.Clipping

noncomputable section
namespace Maass.HardSubspace₂.Scales
open GaussianFoundations GaussianFoundations.Flag MeasureTheory Set Lin.Sub Function
open scoped symmDiff
variable {L : Lin} [Ranked L] {P Q : Type} [Finite P] [Finite Q] {l b : ℝ} {y : SubspaceFlag₂ L (P → Bool)} {S : ℕ → Set P} {h : ℕ → P ↪ P} {N i : ℕ}

structure Tower (y : SubspaceFlag₂ L (P → Bool)) (S : ℕ → Set P) (h : ℕ → P ↪ P) (N : ℕ) (l : ℝ) : Prop where
  succ : ∀ i < N, S (i + 1) = S i ∆ (h i ⁻¹' S i)
  zero : exchangeDisplacement y (S 0) ≤ l
  half : ∀ i < N, measureRootMeanSquare (gap (y.map (push (h i))) y) ≤ (i + 1) * l

theorem disp_le_add_rms_gap (y z : SubspaceFlag₂ L (P → Bool)) (S) : exchangeDisplacement y S ≤ exchangeDisplacement z S + 2 * measureRootMeanSquare (gap y z) := by
  have (e f : P ↪ S ⊕ P) := (rootMeanSquare_triangle (y.map (push e)) (z.map (push e)) (y.map (push f))).trans (add_le_add le_rfl (rootMeanSquare_triangle _ (z.map (push f)) _))
  simp only [gap_push, rootMeanSquare_comm z y] at this
  exact (this _ _).trans_eq (by rw [exchangeDisplacement, ex]; ring)

namespace Tower
variable (T : Tower y S h N l)
include T

theorem le (o : i ≤ N) : (exchangeDisplacement y (S N) + (8 * N + 30) * l) / √2 ^ N ≤ (exchangeDisplacement y (S i) + (8 * i + 30) * l) / √2 ^ i := by
  induction o using Nat.decreasingInduction with
  | self => rfl
  | of_succ i o k =>
    have p : 0 ≤ l := (measureRootMeanSquare_nonneg _).trans T.zero
    have q : 0 ≤ exchangeDisplacement y (S i) := measureRootMeanSquare_nonneg _
    have a := disp_le_add_rms_gap (y.map (push (h i))) y (S i)
    grw [T.half i o, exchangeDisplacement, ex_push] at a
    have b : exchangeDisplacement y (S (i + 1)) ≤ √2 * (exchangeDisplacement y (S i) + 2 * ((i + 1) * l)) := by
      refine le_of_sq_le_sq ?_ (by positivity)
      grw [T.succ i o, disp_symmDiff_sq_le, mul_pow, Real.sq_sqrt zero_le_two, two_mul]
      exact add_le_add (pow_le_pow_left₀ q (le_add_of_nonneg_right (by positivity)) _) (pow_le_pow_left₀ (measureRootMeanSquare_nonneg _) a _)
    have c : 1.4 * ((6 * i + 28) * l) ≤ √2 * ((6 * i + 28) * l) := by gcongr; exact Real.le_sqrt_of_sq_le (by norm_num)
    grw [k, pow_succ', ← div_div]; gcongr ?_ / _
    rw [div_le_iff₀ (by positivity)]; push_cast; linarith [mul_nonneg i.cast_nonneg p]

theorem upper : exchangeDisplacement y (S N) ≤ 31 * l * √2 ^ N := by
  have p : 0 ≤ l := (measureRootMeanSquare_nonneg _).trans T.zero
  have := T.le N.zero_le
  grw [T.zero, div_le_iff₀ (by positivity)] at this; norm_num at this; linarith [mul_nonneg N.cast_nonneg p]

end Tower

theorem succ_le_root (N : ℕ) : (N + 1 : ℝ) ≤ 3 * √2 ^ N := by
  grw [← Real.le_sqrt_of_sq_le (x := 1 + 0.4) (by norm_num), ← one_add_mul_le_pow (by norm_num)]; linarith [N.cast_nonneg (α := ℝ)]

structure IsDoublingTower (y : SubspaceFlag₂ L (P → Bool)) (S : ℕ → Set P) (h : ℕ → P ↪ P) (N : ℕ) (l : ℝ) : Prop where
  pos : 0 < l
  succ : ∀ i < N, S (i + 1) = S i ∆ (h i ⁻¹' S i)
  sub : S 0 ⊆ S N
  fix : ∀ i < N, ∀ p ∉ S N, h i p = p
  zero : Close (y.map (push (side ∅))) (y.map (push (side (S 0)))) l
  half : ∀ i < N, Close (y.map (push (h i))) y ((i + 1) * l)

theorem apart_base {P : Type} (S : Set P) : Apart S (side ∅) (side S) := by simpa [Set.symmDiff_def] using apart_side ∅ S

namespace IsDoublingTower
variable (T : IsDoublingTower y S h N l)
include T

theorem tower : Tower y S h N l := ⟨T.succ, by simpa only [(apart_base _).gap_eq] using T.zero.rms_gap_le, fun i o => (T.half i o).rms_gap_le⟩

theorem step (o : (N + 1) * l ≤ b) : b ^ 2 * tail (ex y (S N)) (7 * b) ≤ (62 * l * √2 ^ N) ^ 2 * tail (ex y (S N)) b := by
  have q := T.pos
  have p : 0 < b := lt_of_lt_of_le (by positivity) o
  have A := apart_base (S N)
  let Y := clip (y.map (push (side (S N)))) (y.map (push (side ∅))) (3 * b)
  have key {Q : Type} [Finite Q] {e f : P ↪ Q} {m} (c : Close (y.map (push e)) (y.map (push f)) m) (k : ∀ p ∉ S N, e p = f p) (m0 : 0 ≤ m) (mb : m ≤ b) :
      measureRootMeanSquare (gap (Y.map (push (.sumMap (.refl P) e))) (Y.map (push (.sumMap (.refl P) f)))) ≤ m * √(4 * tail (ex y (S N)) b / b) := by
    have a (e : P ↪ Q) : (y.map (push (side ∅))).map (push (.sumMap (.refl P) e)) = (y.map (push e)).map (push .inr) := by
      simp only [map_push]; congr 2; ext; simp [side_apply]
    have x : (y.map (push (side (S N)))).map (push (.sumMap (.refl P) e)) = (y.map (push (side (S N)))).map (push (.sumMap (.refl P) f)) := by
      simp only [map_push]; congr 2; ext p; by_cases n : p ∈ S N <;> simp [side_apply, n, k]
    have c := c.map (push (.inr : Q ↪ P ⊕ Q)); rw [← a, ← a] at c
    have d (e : P ⊕ P ↪ P ⊕ Q) : Y.map (push e) = clip (.map _ (push e)) (.map _ (push e)) _ := map_clip _
    rw [d, d, x]
    exact c.rms_gap_clip_le_sqrt_tail _ p m0 mb (by simp only [← x, gap_push, A.gap_eq, A.symm.gap_eq, and_self]) (by simp only [gap_push, A.gap_eq, A.symm.gap_eq, and_self])
  have U : Tower Y (fun i => Sum.inr '' S i) (fun i => .sumMap (.refl P) (h i)) N (l * √(4 * tail (ex y (S N)) b / b)) := by
    refine ⟨fun i k => ?_, ?_, fun i k => ?_⟩
    · ext (p | p) <;> simp [T.succ i k, mem_symmDiff]
    · refine le_trans ?_ (key T.zero (fun p n => by simp [side_apply, mt (@T.sub p) n]) q.le (by nlinarith [N.cast_nonneg (α := ℝ)]))
      rw [Apart.gap_eq]; rintro (p | p) (q | q) <;> simp [apart_base (S 0) _ _]
    · have := key (f := .refl P) (m := (i + 1) * l) (by simpa using T.half i k) (T.fix i k) (by positivity) (by grw [← o, k])
      rwa [show Embedding.sumMap (.refl P) (.refl P) = .refl _ by ext (p | p) <;> rfl, map_push_refl, mul_assoc] at this
  have c : Close (y.map (push (side ∅))) Y (3 * b) := close_clip_of_nonneg (by positivity)
  have t := c.tail_ex_le (Sum.inr '' S N) (a := 7 * b) (b := b) (by linarith)
  rw [ex_push, show side ∅ ⁻¹' (Sum.inr '' S N) = S N by ext; simp [side_apply]] at t
  have r : b * tail (ex Y (Sum.inr '' S N)) b ≤ _ := (tail_le_rootMeanSquare _ _ p.le).trans (pow_le_pow_left₀ (measureRootMeanSquare_nonneg _) U.upper 2)
  have := tail_nonneg (ex y (S N)) b
  grw [t, sq b, mul_assoc, r]
  simp only [mul_pow]; rw [Real.sq_sqrt (by positivity)]; exact le_of_eq (by field_simp; ring)

theorem thin : Thin (ex y (S N)) (49 * (62 * l * √2 ^ N)) := by
  have q := T.pos
  have p : 0 < l * √2 ^ N := by positivity
  exact thin_of_step (by positivity) (T.tower.upper.trans (by linarith)) fun b o => T.step (by grw [succ_le_root]; linarith)

end IsDoublingTower
end Maass.HardSubspace₂.Scales
