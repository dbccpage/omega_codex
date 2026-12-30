import Gln.Reciprocity.FontaineMazur.Traces.Size.BoxConsequences
import Gln.Reciprocity.FontaineMazur.Traces.Size.Monomials

open Finset Real Filter

namespace FontaineMazurTheory.Traces.Rep

open Size

variable {R : Rep}

variable (R) in
def SizesLE (O : Size.Order ℤ_[R.ℓ]) (x D : ℕ) : Prop :=
  ∀ q j, R.Good q → 1 ≤ j → q ^ j ≤ 2 ^ x → O.HasSize (R.trace q j) D

theorem SizesLE.mono {O x x' D D'} (h : R.SizesLE O x D) (hx : x' ≤ x) (hD : D ≤ D') :
    R.SizesLE O x' D' :=
  fun q j hq hj le => (h q j hq hj (le.trans (Nat.pow_le_pow_right two_pos hx))).mono hD

theorem SizesLE.prime {O x D p} (h : R.SizesLE O x D) (hp : R.Good p) (le : p ≤ 2 ^ x) :
    O.HasSize (R.trace p 1) D := h p 1 hp le_rfl (by simpa)

theorem BoundedConductor.exists_quotient (h : R.BoundedConductor) :
    ∃ C : ℕ, ∀ Λ : ℕ, C < Λ → ∀ {ι : Type} [Fintype ι] [Nonempty ι] {μ : ι → ℤ_[R.ℓ]} {B : ℝ},
      LinearIndependent ℤ μ → 1 ≤ B → 26 ≤ log B → NearlyKeeps μ B ((Λ ^ C : ℕ) : ℝ)⁻¹ 1 →
      (∀ p, R.Good p → p ≤ Λ ^ C → NearlyKeeps μ B ((Λ ^ C : ℕ) : ℝ)⁻¹ (R.trace p 1)) →
      ∀ q j, R.Good q → 1 ≤ j → q ^ j ≤ 2 ^ Λ →
        ∃ y ∈ boundedSpan μ B, R.trace q j * y ∈ boundedSpan μ B ∧ y ≠ 0 := by
  refine h.spread_le_half.imp fun C hC Λ lt ι _ _ μ B independent hB large one keeps q j hq hj le => ?_
  obtain ⟨k₀, flat⟩ := hC Λ lt
  by_contra! none
  obtain ⟨ξ, ⟨n, S, hn, tops, short, spread⟩, many⟩ :=
    ((Digits.eventually_exists_le_spread independent hB none).and
      (Multipliers.eventually_le R.ℓ (k₀ * log R.ℓ))).exists
  have card : (1 : ℝ) ≤ Fintype.card ι := mod_cast Fintype.card_pos
  have pos : (0 : ℝ) < ξ.m := mod_cast ξ.pos
  have hk : (k₀ : ℝ) ≤ S.k := by
    refine le_of_mul_le_mul_right ?_ (log_pos (x := R.ℓ) (mod_cast R.prime.out.one_lt))
    grw [many, ← tops, ← short.le_logCardTops, ← large, ← card]
    linarith
  have := flat S (mod_cast hk) hn (by simpa [inv_mul_eq_div, ← Set.image_smul] using one short)
    (fun p hp le => by simpa [inv_mul_eq_div] using keeps p hp le short) q j hq hj le
  nlinarith [short.logCardTops_le, mul_pos (one_pos.trans_le card) pos]

theorem BoundedConductor.sizesLE_step (h : R.BoundedConductor) :
    ∃ C : ℕ, ∀ O : Size.Order ℤ_[R.ℓ], ∃ c : ℕ, ∀ Λ D₀ : ℕ, C < Λ → 0 < D₀ →
      (∀ p, R.Good p → p ≤ Λ ^ C → O.HasSize (R.trace p 1) D₀) →
      R.SizesLE O Λ (c * ((Λ ^ C) ^ 2 * D₀)) := by
  refine h.exists_quotient.imp fun C hC O => ?_
  obtain ⟨c, keeps⟩ := O.exists_nearlyKeeps
  obtain ⟨c', quotient⟩ := O.exists_hasSize_quotient
  set d := Fintype.card O.σ
  refine ⟨c' * (c ^ 2 + (d + 2) * c + 61), fun Λ D₀ lt pos sizes q j hq hj le => ?_⟩
  have hN : 0 < Λ ^ C := Nat.pow_pos (by omega)
  set N := Λ ^ C
  set D := c * N * D₀ with hD
  set H := c * N * (D + 1) + 60 with hH
  have large : 26 ≤ log (2 ^ H) := by
    grw [log_pow, ← log_two_gt_d9, ← show 60 ≤ H by omega]
    norm_num
  obtain ⟨y, hy, hx, ne⟩ := hC Λ lt (O.linearIndependent_monomials D) (one_le_pow₀ one_le_two) large
    (keeps (O.hasSize_one (D := D₀)) hN le_rfl (Nat.le_add_right ..))
    (fun p hp le => keeps (sizes p hp le) hN le_rfl (Nat.le_add_right ..)) q j hq hj le
  refine (quotient (D := D + (H + d * D))
    ((O.holds_of_mem hy).mono (Nat.le_add_right ..) (Nat.le_add_left ..)) ne
    ((O.holds_of_mem hx).mono (Nat.le_add_right ..) (Nat.le_add_left ..))).mono ?_
  have h₁ : N * D₀ ≤ N ^ 2 * D₀ := Nat.mul_le_mul_right _ (Nat.le_self_pow two_ne_zero N)
  have h₂ : N ≤ N ^ 2 * D₀ := (Nat.le_mul_of_pos_right N pos).trans h₁
  rw [mul_assoc c', hH, hD]
  refine Nat.mul_le_mul_left _ ?_
  linarith [Nat.mul_le_mul_left ((d + 1) * c) h₁, Nat.mul_le_mul_left c h₂]

theorem BoundedConductor.exists_sizesLE (h : R.BoundedConductor) :
    ∃ (O : Size.Order ℤ_[R.ℓ]) (C : ℕ), ∀ x, R.SizesLE O x ((x + 2) ^ C) := by
  classical
  obtain ⟨C, step⟩ := h.sizesLE_step
  obtain ⟨Λ₀, large⟩ := eventually_atTop.1 <| (eventually_ge_atTop (C + 2)).and <|
    IsModerate.eventually_le_two_pow (f := fun Λ => (Λ ^ 2) ^ C) (by moderate)
  obtain ⟨O, D, first⟩ := Size.Order.exists_hasSize (image₂ R.trace (Iic (2 ^ Λ₀)) (Iic (2 ^ Λ₀)))
  obtain ⟨c, step⟩ := step O
  have two := (large Λ₀ le_rfl).1
  have all (x : ℕ) : ∃ Λ, Λ₀ ≤ Λ ∧ x ≤ Λ ∧ Λ ≤ Λ₀ + x ^ 2 ∧ R.SizesLE O Λ (Λ ^ (D + c + 4 * C)) := by
    induction x with
    | zero =>
      refine ⟨Λ₀, le_rfl, by simp, by simp, fun q j hq hj le =>
        (first _ (mem_image₂_of_mem (mem_Iic.2 ?_) (mem_Iic.2 ?_))).mono ?_⟩
      · exact (Nat.le_self_pow (by omega) q).trans le
      · exact (Nat.lt_pow_self hq.1.one_lt).le.trans le
      · exact le_trans (by omega) (Nat.lt_pow_self (by omega)).le
    | succ x ih =>
      obtain ⟨Λ, ge, le, le', sizes⟩ := ih
      rcases le.lt_or_eq with lt | rfl
      · exact ⟨Λ, ge, lt, by linarith, sizes⟩
      have lt : x < x ^ 2 := by nlinarith
      refine ⟨x ^ 2, by omega, lt, by linarith, (step (x ^ 2) _ (by omega) (Nat.pow_pos (by omega))
        fun p hp le => sizes.prime hp (le.trans (large x ge).2)).mono le_rfl ?_⟩
      have : c ≤ x ^ (D + c) := le_trans (by omega) (Nat.lt_pow_self (by omega)).le
      exact (Nat.mul_le_mul_right _ this).trans_eq (by ring)
  obtain ⟨C', hC'⟩ : IsModerate fun x => (Λ₀ + x ^ 2) ^ (D + c + 4 * C) := by moderate
  refine ⟨O, C', fun x => ?_⟩
  obtain ⟨Λ, -, le, le', sizes⟩ := all x
  exact sizes.mono le ((Nat.pow_le_pow_left le' _).trans (hC' x))

end FontaineMazurTheory.Traces.Rep
