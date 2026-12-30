import Mathlib
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section

open Finset Real Function
open scoped BigOperators

namespace FontaineMazurTheory.Traces.Poles

def collision {Ω α : Type} [Fintype Ω] [DecidableEq α] (f : Ω → α) : ℝ :=
  𝔼 s, 𝔼 s', if f s = f s' then 1 else 0

variable {ι G Seed : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup G] [DecidableEq G]
  [Fintype Seed] [DecidableEq Seed] {A : ι → Type} [∀ p, Fintype (A p)] [∀ p, Nonempty (A p)]

theorem expect_update (s : ι → Seed) (F : (∀ p, Seed → A p) → ℝ) :
    𝔼 ω, F ω = 𝔼 ω : ∀ p, Seed → A p, 𝔼 x : ∀ p, A p, F fun p => update (ω p) (s p) (x p) := by
  let e (y : (∀ p, Seed → A p) × ∀ p, A p) : (∀ p, Seed → A p) × ∀ p, A p :=
    (fun p => update (y.1 p) (s p) (y.2 p), fun p => y.1 p (s p))
  have inv : Involutive e := fun y => by simp [e]
  have := Fintype.expect_bijective e inv.bijective (fun y => F (e y).1) (fun y => F y.1) fun _ => rfl
  simp only [← univ_product_univ, expect_product, Fintype.expect_const] at this
  exact this.symm

theorem expect_agree_le [Nonempty Seed] (s : ι → Seed) :
    𝔼 s' : ι → Seed, ∏ p, (if s p = s' p then (Fintype.card Seed : ℝ) else 1) ≤ 2 ^ Fintype.card ι := by
  rw [Fintype.expect_eq_sum_div_card, div_le_iff₀ (mod_cast Fintype.card_pos),
    ← Fintype.prod_sum fun p a => if s p = a then (Fintype.card Seed : ℝ) else 1]
  calc _ ≤ ∏ p, ∑ a, ((if s p = a then (Fintype.card Seed : ℝ) else 0) + 1) := by
        refine prod_le_prod₀ (fun _ _ => by positivity) fun p _ => sum_le_sum fun a _ => ?_
        split_ifs <;> simp
    _ = _ := by simp [sum_add_distrib, ← two_mul, mul_pow]

variable (Seed) in
theorem exists_seeds [Nonempty Seed] (z : ∀ p, A p → G) {q c : ℝ} (hq : 0 ≤ q)
    (large : 2 * c ≤ Fintype.card ι * log (Fintype.card Seed))
    (atoms : ∀ t : Finset ι, Fintype.card ι < 2 * #t → ∀ g,
      ({x : ∀ p, A p | ∑ p ∈ t, z p (x p) = g}.ncard : ℝ) ≤ Nat.card (∀ p, A p) * q) :
    ∃ ω : ∀ p, Seed → A p,
      collision (fun s : ι → Seed => ∑ p, z p (ω p (s p))) ≤ q + exp (-c) * 2 ^ Fintype.card ι := by
  have key (s s' : ι → Seed) :
      𝔼 ω : ∀ p, Seed → A p, (if ∑ p, z p (ω p (s p)) = ∑ p, z p (ω p (s' p)) then (1 : ℝ) else 0) ≤
        q + exp (-c) * ∏ p, if s p = s' p then (Fintype.card Seed : ℝ) else 1 := by
    set t : Finset ι := {p | ¬s p = s' p} with ht
    obtain many | few := lt_or_ge (Fintype.card ι) (2 * #t)
    · refine le_add_of_le_of_nonneg ?_ (by positivity)
      rw [expect_update s]
      refine expect_le univ_nonempty fun ω _ => ?_
      have event (x : ∀ p, A p) : ∑ p, z p (x p) = ∑ p, z p (update (ω p) (s p) (x p) (s' p)) ↔
          ∑ p ∈ t, z p (x p) = ∑ p ∈ t, z p (ω p (s' p)) := by
        rw [← sub_eq_zero, ← sum_sub_distrib, ← sub_eq_zero (a := ∑ p ∈ t, _), ← sum_sub_distrib, ht,
          sum_filter]
        refine Eq.congr_left (sum_congr rfl fun p _ => ?_)
        by_cases h : s p = s' p
        · simp [h]
        · simp [h, update_of_ne (Ne.symm h)]
      simp only [update_self, event]
      rw [Fintype.expect_eq_sum_div_card, div_le_iff₀' (mod_cast Fintype.card_pos), sum_boole,
        ← Nat.card_eq_fintype_card]
      refine le_of_eq_of_le ?_ (atoms t many (∑ p ∈ t, z p (ω p (s' p))))
      rw [← Set.ncard_coe_finset]
      simp
    · refine le_add_of_nonneg_of_le hq ((expect_le (a := 1) univ_nonempty fun ω _ => ?_).trans ?_)
      · split_ifs <;> simp
      have total := card_filter_add_card_filter_not (s := univ) fun p => s p = s' p
      rw [← ht, card_univ] at total
      have half : (Fintype.card ι : ℝ) ≤ 2 * #{p | s p = s' p} := by norm_cast; omega
      rw [← prod_filter, prod_const, ← exp_log (x := Fintype.card Seed) (mod_cast Fintype.card_pos),
        ← exp_nat_mul, ← exp_add]
      exact one_le_exp (by nlinarith [log_natCast_nonneg (Fintype.card Seed)])
  refine (exists_le_of_expect_le univ_nonempty ?_).imp fun _ h => h.2
  simp only [collision]
  rw [expect_comm]
  refine expect_le univ_nonempty fun s _ => ?_
  rw [expect_comm]
  refine (expect_le_expect fun s' _ => key s s').trans ?_
  rw [expect_add_distrib, Fintype.expect_const, ← mul_expect]
  grw [expect_agree_le]

end FontaineMazurTheory.Traces.Poles
