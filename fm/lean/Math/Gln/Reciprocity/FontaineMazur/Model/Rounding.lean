import Gln.Reciprocity.FontaineMazur.Model.Volume

open ValuedModule RankModule PlaceModule
open Fintype (card)

namespace FontaineMazurTheory.Model.Volume

variable {O K R ι : Type} [CommRing O] [Field K] [Algebra O K] [CommRing R] [Algebra O R]
  [Fintype ι] {P : PlaceModule R} {M : RankModule K} (L : P.IntegralStructure O M)

theorem exists_rounding (a : ι → ℝ) {e : ℕ} (pos : 0 < e) :
    ∃ (C : ℝ) (d : ι → ℕ), ∀ i, |a i - (C - (d i * e : ℕ))| ≤ e := by
  obtain ⟨C, le⟩ := Finite.exists_le a
  have he : (0 : ℝ) < e := mod_cast pos
  refine ⟨C, fun i => ⌈(C - a i) / e⌉₊, fun i => ?_⟩
  have h₁ := (div_le_iff₀' he).1 (Nat.le_ceil ((C - a i) / e))
  have h₂ := mul_lt_mul_of_pos_left (Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.2 (le i)) he.le)) he
  rw [mul_add, mul_div_cancel₀ _ he.ne'] at h₂
  push_cast
  rw [abs_le]
  constructor <;> linarith

theorem volume_sub_natCast (C : ℝ) (d : ι → ℕ) (S : M.Sub ι) :
    volume L (fun i => C - d i) S = C * dim S - length L d S := by
  simp only [sub_eq_neg_add, ← volume_neg_natCast, volume_add_const]

theorem abs_volume_sub_length_le {a : ι → ℝ} {C ε : ℝ} {d : ι → ℕ} (h : ∀ i, |a i - (C - d i)| ≤ ε)
    (S : M.Sub ι) : |volume L a S - (C * dim S - length L d S)| ≤ card ι * ε := by
  rw [← volume_sub_natCast]
  exact (abs_volume_sub_le ..).trans ((Finset.sum_le_sum fun i _ => h i).trans (by simp))

theorem length_eq_neg_volume (d : ι → ℕ) (S : M.Sub ι) :
    length L d S = -volume L (fun i => -(d i : ℝ)) S := by rw [volume_neg_natCast, neg_neg]

theorem length_add_const (d : ι → ℕ) (c : ℕ) (S : M.Sub ι) :
    length L (fun i => d i + c) S = length L d S + c * dim S := by
  simp only [length_eq_neg_volume, Nat.cast_add, neg_add, volume_add_const]
  ring

end FontaineMazurTheory.Model.Volume
