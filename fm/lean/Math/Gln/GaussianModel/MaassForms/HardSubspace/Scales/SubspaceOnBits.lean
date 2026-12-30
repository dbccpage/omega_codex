import Gln.GaussianModel.MaassForms.HardSubspace.Scales.Defs
import Gln.GaussianModel.MaassForms.HardSubspace.Scales.BlockSwaps
import Gln.GaussianModel.MaassForms.HardSubspace.Scales.SeparatingSubspace

noncomputable section
namespace Maass.HardSubspace₂.Scales
open GaussianFoundations Set Lin.Sub Filter Function MeasureTheory
variable {L : Lin} [World L] {M J k n : ℕ} {c u : ℝ}

theorem tail_zero_le {ι : Type} [Finite ι] [Nonempty ι] {y z : SubspaceFlag₂ L ι} (p : 0 < u) (h : measureRootMeanSquare (gap y z) ≤ u) : tail (gap y z) 0 ≤ u := by
  have : ∫ x, 2 * u * max (x - 0) 0 ∂gap y z ≤ ∫ x, x ^ 2 + u ^ 2 ∂gap y z := integral_mono ((integrable_tail ..).const_mul _) (by fun_prop) fun x => by
    simp only [max_def]; split <;> nlinarith [sq_nonneg (x - u)]
  rw [integral_const_mul, integral_add (by fun_prop) (by fun_prop), ← measureRootMeanSquare_sq, ← tail] at this
  simp only [integral_const, probReal_univ, one_smul] at this; nlinarith [measureRootMeanSquare_nonneg (gap y z)]

theorem Long.tail_le {g} {y : SubspaceFlag₂ L (Bits (2 ^ J))} (h : Long c g y) (o : k ≤ 2 ^ J) : tail (ex y (block 0 k)) 0 ≤ 1116 * (1 + √k) := by
  have a : 2 ^ Nat.clog 2 k ≤ 2 * k + 1 := by
    rcases le_or_gt k 1 with e | e
    · simp [Nat.clog_of_right_le_one e]
    have := Nat.pow_pred_clog_lt_self one_lt_two e
    rw [← Nat.succ_pred_eq_of_pos (Nat.clog_pos one_lt_two e), Nat.pow_succ]; omega
  have b : √2 ^ Nat.clog 2 k ≤ 2 * (1 + √k) := le_of_sq_le_sq (by rify at a; rw [sq_root]; nlinarith [Real.sq_sqrt k.cast_nonneg, Real.sqrt_nonneg k]) (by positivity)
  refine tail_zero_le (by positivity) ((disp_le_two_mul_of_subset y (T := block 0 (2 ^ Nat.clog 2 k)) ?_).trans (by linarith [h.upper (Nat.clog_le_of_le_pow o)]))
  have := Nat.le_pow_clog one_lt_two k; grind

def place (h : k ≤ n ∧ 2 * n ≤ M) : Fin k ⊕ Fin n ↪ Fin M :=
  ⟨Sum.elim (fun b => ⟨b, by omega⟩) fun a => ⟨n + a, by omega⟩, by rintro (a | a) (b | b) <;> grind⟩

@[simp] theorem place_inl (h : k ≤ n ∧ 2 * n ≤ M) (b) : (place h (.inl b)).1 = b := rfl
@[simp] theorem place_inr (h : k ≤ n ∧ 2 * n ≤ M) (a) : (place h (.inr a)).1 = n + a := rfl

theorem range_place_inl (h : k ≤ n ∧ 2 * n ≤ M) : range (fun b => place h (.inl b)) = block 0 k :=
  Set.ext fun p => ⟨by rintro ⟨b, rfl⟩; simp, fun m => ⟨⟨p, by grind⟩, rfl⟩⟩

theorem range_place_inr (h : k ≤ n ∧ 2 * n ≤ M) : range (Embedding.inr.trans (place h)) = block (1 * n) n :=
  Set.ext fun p => ⟨by rintro ⟨b, rfl⟩; simp, fun m => ⟨⟨p - n, by grind⟩, Fin.ext (Nat.add_sub_cancel' (by grind))⟩⟩

def letters (r : Request) (J j : ℕ) : Mat (Bits (2 ^ J)) (Bits (2 ^ J)) :=
  if o : j < r.J then if h : r.k ⟨j, o⟩ ≤ 2 ^ r.level ∧ 2 * 2 ^ r.level ≤ 2 ^ J then onBits (place h) (r.g ⟨j, o⟩) else 0 else 0

theorem exists_neutral_met (p : 0 < c) : ∃ c' > (0 : ℝ), ∃ j₀, ∀ (L : Lin) [World L] (r : Request) (J) (y : SubspaceFlag₂ L _), (Neutral : Class L).HasSwaps →
    Long c (letters r J) y → j₀ ≤ r.level → r.level < J → ∃ X : L.Sub _, Neutral X ∧ r.IsSeparatingSubspace c' X := by
  have small (a : ℝ) {b : ℝ} (p : 0 < b) {n} (h : n ≠ 0) := ((tendsto_pow_atTop h).const_div_atTop a).eventually_le_const p
  obtain ⟨A, A0, hA⟩ := ((eventually_gt_atTop 0).and (small (109368 ^ 5) (b := c ^ 2 / 16) (by positivity) three_ne_zero)).exists
  obtain ⟨d, d0, hd⟩ : ∃ d > 0, A * d = c ^ 2 / 128 := ⟨c ^ 2 / 128 / A, by positivity, by field_simp⟩
  obtain ⟨K, K0, hK⟩ := ((eventually_gt_atTop 1125).and (small (109368 ^ 5) d0 four_ne_zero)).exists
  have Kp : 0 < K := by linarith
  obtain ⟨j₀, big⟩ := eventually_atTop.1 (eventually_le_root 576 p)
  refine ⟨min 1 (d / K), by positivity, j₀, fun L _ r J y w h lo hi => ?_⟩
  have o : 2 * 2 ^ r.level ≤ 2 ^ J := pow_succ' 2 _ ▸ Nat.pow_le_pow_right two_pos hi
  have close : Close (y.map (push (blockSwap (1 * 2 ^ r.level) (2 ^ r.level)))) y ((r.level + 1) * 9) := by simpa only [one_mul] using h.half r.level
  have thin := h.thin (a := 1) hi.le o close (by linarith [succ_le_root r.level])
  have far : c * √2 ^ r.level / 2 ≤ exchangeDisplacement y (block (1 * 2 ^ r.level) (2 ^ r.level)) := by
    rw [exchangeDisplacement, ex_block y o]; linarith [h.lower hi.le, big _ lo, close.symm.exchangeDisplacement_le_add (block 0 (2 ^ r.level))]
  have R0 : 0 < √2 ^ r.level := by positivity
  have e : √(2 ^ r.level) = √2 ^ r.level := by rw [← sq_root, Real.sqrt_sq R0.le]
  generalize √2 ^ r.level = R at *
  obtain ⟨X, n, sw, up⟩ := exists_separating w h.bounded h.neutral (Embedding.inr.trans (place ⟨Nat.zero_le _, o⟩)) (mul_pos Kp R0)
  rw [range_place_inr] at sw
  refine ⟨X, n, (min_le_right ..).trans ?_, fun j => ?_⟩
  · generalize (block _ _ : Set (Fin (2 ^ J))) = S at thin far sw
    have a := Thin.rms_gap_sq_le_tail ((apart_base S).gap_eq y ▸ thin) (by rw [(apart_base S).gap_eq, (apart_base S).symm.gap_eq]) (mul_pos A0 R0)
    rw [(apart_base S).gap_eq, show (109368 * R) ^ 5 / (A * R) ^ 3 = 109368 ^ 5 / A ^ 3 * R ^ 2 by field_simp] at a
    replace a := (pow_le_pow_left₀ (by positivity) far 2).trans a; grw [hA] at a
    have b : 4 * d * R ≤ tail (ex y S) 0 := le_of_mul_le_mul_left (by linarith [congr($hd * R ^ 2), sq_nonneg (c * R)]) (mul_pos A0 R0)
    have t := (le_div_iff₀' (by positivity)).2 (thin _ (mul_pos Kp R0))
    grw [show (109368 * R) ^ 5 / (K * R) ^ 4 = 109368 ^ 5 / K ^ 4 * R by field_simp, hK] at t
    exact (div_le_iff₀ Kp).2 (le_of_mul_le_mul_left (by linarith) R0)
  refine (mul_le_of_le_one_left (div_nonneg (exc_nonneg ..) (by positivity)) (min_le_left ..)).trans (show moved X _ ≤ _ from ?_)
  rcases le_total (r.k j) (2 ^ r.level) with k | k
  · have := up (place ⟨k, o⟩) (r.g j) ((j + 1) * 9) (fun _ => rfl) (by positivity) (by simpa [letters, k, o, Lowers] using h.lowers j)
    grw [range_place_inl, h.tail_le (by omega)] at this
    have l : (j + 1 : ℝ) ≤ r.J := mod_cast j.2
    have m : 0 ≤ moved X (r.g j) := div_nonneg (exc_nonneg ..) (by positivity)
    grw [← K0.le] at this
    rw [e, le_div_iff₀ R0]; linarith [j.1.cast_nonneg (α := ℝ), Real.sqrt_nonneg (r.k j)]
  exact (moved_le_one ..).trans ((one_le_div (e ▸ R0)).2 (le_add_of_nonneg_of_le (by positivity) (Real.sqrt_le_sqrt (mod_cast k))))

end Maass.HardSubspace₂.Scales
