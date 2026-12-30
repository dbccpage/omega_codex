import Gln.Reciprocity.FontaineMazur.Automorphy.EllipticTwists.Means

noncomputable section

open NumberField Filter
open scoped ComplexConjugate

namespace FontaineMazurTheory.Automorphy.EllipticTwists

open Completion Completion.Descent Character Character.Euler

theorem primeMean_of_obtuse {X : Type} {T : ℕ → Finset X} {c : X → ℝ} {w : ℕ → X → ℝ} {u : ℕ → ℝ} {A B m : ℝ} {I : Set ℕ} (many : I.Infinite)
    (hc : MeanLE (fun p => ∑ z ∈ T p, c z ^ 2) A) (hw : ∀ j k, MeanLE (fun p => ∑ z ∈ T p, w j z * w k z) (if j = k then B else 0))
    (mean : ∀ k ∈ I, PrimeMean (fun p => u p + ∑ z ∈ T p, c z * w k z) m) : PrimeMean u m := primeMean_of_near fun δ pos => by
  obtain ⟨n, small, hn⟩ := (((tendsto_const_div_atTop_nhds_zero_nat (A + B)).eventually_le_const pos).and (eventually_gt_atTop 0)).exists
  obtain ⟨J, sub, card⟩ := many.exists_subset_card_eq (n ^ 2)
  refine ⟨fun p => u p + ((n : ℝ) ^ 3)⁻¹ * ∑ z ∈ T p, n * c z * ∑ k ∈ J, w k z, ?_, ?_⟩
  · have all := (PrimeMean.sum J fun k hk => mean k (sub hk)).const_mul ((n : ℝ) ^ 2)⁻¹
    rw [Finset.sum_const, card, nsmul_eq_mul, Nat.cast_pow, inv_mul_cancel_left₀ (by positivity)] at all
    refine all.congr (.of_forall fun p _ => ?_)
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    simp only [Finset.sum_const, card, nsmul_eq_mul, Nat.cast_pow, mul_assoc, ← Finset.mul_sum]
    field_simp
  refine (((hc.const_mul (sq_nonneg (n : ℝ))).add (.sum J fun j => .sum J (hw j))).const_mul (c := ((n : ℝ) ^ 3)⁻¹) (by positivity)).mono
    (.of_forall fun p _ => ?_) (le_of_eq_of_le ?_ small)
  · rw [sub_add_cancel_left, abs_neg, abs_mul, abs_of_nonneg (by positivity)]
    gcongr
    simp only [Finset.sum_comm (s := J) (t := T p), ← Finset.sum_mul_sum]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun z _ => abs_le.2 ?_)
    constructor <;> nlinarith [sq_nonneg (n * c z + ∑ k ∈ J, w k z), sq_nonneg (n * c z - ∑ k ∈ J, w k z)]
  · simp [card]
    field_simp

variable {F : Type} [Field F] [NumberField F]

theorem meanLE_pairs {f : Place F × Place F → ℝ} {P : Place F → Prop} {B : ℝ} (hB : 0 ≤ B) (h : ∀ᶠ v in cofinite, P v)
    (le : ∀ u v, P u → P v → f (u, v) ≤ B) :
    MeanLE (fun p => ∑ z ∈ degreeOneAbove F p ×ˢ degreeOneAbove F p, f z) (B * Module.finrank ℚ F) := by
  refine (MeanLE.of_primeMean ((primeMean_card_degreeOneAbove F).const_mul _)).mono ((eventually_degreeOneAbove h).mono fun p k hp => ?_) (mul_one _).le
  refine (Finset.sum_le_card_nsmul _ _ B fun z hz => le _ _ (k _ (Finset.mem_product.1 hz).1) (k _ (Finset.mem_product.1 hz).2)).trans ?_
  rw [Finset.card_product, nsmul_eq_mul', Nat.cast_mul, ← mul_assoc]
  gcongr
  exact card_degreeOneAbove_le F hp

theorem exists_nat_hasInner {x y : Place F → ℂ} (hx : ∃ C, ∀ v, ‖x v‖ ≤ C) (hy : ∃ C, ∀ v, ‖y v‖ ≤ C) {e : ℕ → Place F → ℝ}
    (bound : ∀ k, ∀ᶠ v in cofinite, |e k v| ≤ 2) (square : ∀ k, ∃ m ≥ 1, PrimeMean (inducedTrace (e k ^ 2)) m)
    (independent : Pairwise fun j k => PrimeMean (fun p => inducedTrace (e j * e k) p ^ 2) 1)
    (nat : ∀ k, ∃ m : ℕ, PrimeMean (fun p => (inducedTrace (fun v => x v * e k v) p * conj (inducedTrace (fun v => y v * e k v) p)).re) m) :
    ∃ m : ℕ, HasInner x y m := by
  classical
  have sums {R : Type} [AddCommMonoid R] (f : Place F → R) (p) : inducedTrace f p = ∑ v ∈ degreeOneAbove F p, f v := rfl
  let c (z : Place F × Place F) := (x z.1 * conj (y z.2)).re
  obtain ⟨C, C0, hC⟩ : ∃ C ≥ 0, ∀ z, |c z| ≤ C := ⟨max (hx.choose * hy.choose) 0, le_max_right .., fun z => le_max_of_le_left <|
    (Complex.abs_re_le_norm _).trans (norm_mul_le_of_le (hx.choose_spec _) ((Complex.norm_conj _).trans_le (hy.choose_spec _)))⟩
  have four {a b : ℝ} (ha : |a| ≤ 2) (hb : |b| ≤ 2) : |a * b| ≤ 2 * 2 := norm_mul_le_of_le (a₁ := a) ha hb
  choose m mean using nat
  replace mean (k) : PrimeMean (fun p => ∑ z ∈ degreeOneAbove F p ×ˢ degreeOneAbove F p, c z * (e k z.1 * e k z.2)) (m k) :=
    (mean k).congr <| .of_forall fun p _ => by
      simp only [sums, map_sum, Finset.sum_mul_sum, Complex.re_sum, Finset.sum_product]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by simp [c]; ring
  obtain ⟨n, -, many⟩ : ∃ n ∈ Finset.Iic ⌊C * (2 * 2) * Module.finrank ℚ F⌋₊, ∃ᶠ k in cofinite, m k = n :=
    (Finset.frequently_exists _).1 <| .of_forall fun k => ⟨_, Finset.mem_Iic.2 (Nat.le_floor (MeanLE.le (meanLE_pairs (by positivity) (bound k)
      fun u v hu hv => (le_abs_self _).trans (norm_mul_le_of_le (a₁ := c _) (hC _) (four hu hv))) (mean k))), rfl⟩
  refine ⟨n, primeMean_of_obtuse (c := c) (w := fun k z => e k z.1 * e k z.2 - if z.1 = z.2 then 1 else 0) (B := 25 * Module.finrank ℚ F)
    (frequently_cofinite_iff_infinite.1 many) (meanLE_pairs (sq_nonneg C) (bound 0) fun u v _ _ => sq_le_sq.2 ((hC _).trans (le_abs_self C)))
    (fun j k => ?_) fun k (hk : m k = n) => hk ▸ (mean k).congr (.of_forall fun p _ => ?_)⟩
  · obtain rfl | ne := eq_or_ne j k
    · rw [if_pos rfl]
      refine meanLE_pairs (by norm_num) (bound j) fun u v hu hv => ?_
      obtain ⟨lower, upper⟩ := abs_le.1 (four hu hv)
      dsimp only
      split_ifs <;> nlinarith
    obtain ⟨a, ha, first⟩ := square j
    obtain ⟨b, hb, second⟩ := square k
    refine (MeanLE.of_primeMean (((independent ne).add ((first.add second).const_mul (-1))).add (primeMean_card_degreeOneAbove F))).mono
      (.of_forall fun p _ => le_of_eq ?_) (by rw [if_neg ne]; linarith)
    simp +contextual [sums, sub_mul, mul_sub, Finset.sum_product, sq, Finset.sum_mul_sum, mul_mul_mul_comm (e j _) (e j _), -Finset.sum_boole]
    ring
  · have diagonal : (∑ v ∈ primesAbove F {p} with residueDegree v = 1, x v * conj (y v)).re = ∑ v ∈ degreeOneAbove F p, c (v, v) := Complex.re_sum ..
    rw [diagonal]
    simp [mul_sub, Finset.sum_product]

end FontaineMazurTheory.Automorphy.EllipticTwists
