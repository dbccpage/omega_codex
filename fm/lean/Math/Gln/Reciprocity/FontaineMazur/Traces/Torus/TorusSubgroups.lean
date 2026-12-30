import Mathlib

noncomputable section

open Finset Real MeasureTheory
open scoped BigOperators ComplexConjugate

namespace FontaineMazurTheory.Traces

variable {ι G : Type*} [Fintype ι] [AddCommGroup G] {f : G →+ ι → UnitAddCircle} {B ρ : ℝ}

def Fills (f : G →+ ι → UnitAddCircle) (B : ℝ) : Prop :=
  ∀ c : ι → ℤ, (∀ i, |(c i : ℝ)| ≤ B) → (∀ g, ∑ i, c i • f g i = 0) → c = 0

namespace Torus

def char : AddChar UnitAddCircle ℂ := Circle.coeHom.compAddChar AddCircle.toCircle_addChar

theorem char_apply (x : UnitAddCircle) : char x = AddCircle.toCircle x := rfl

@[simp] theorem norm_char (x : UnitAddCircle) : ‖char x‖ = 1 := Circle.norm_coe _

theorem conj_char (x : UnitAddCircle) : conj (char x) = char (-x) := by
  rw [AddChar.map_neg_eq_inv, Complex.inv_eq_conj (norm_char x)]

theorem char_sum {α : Type*} (s : Finset α) (x : α → UnitAddCircle) :
    char (∑ a ∈ s, x a) = ∏ a ∈ s, char (x a) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s h ih => rw [sum_cons, prod_cons, AddChar.map_add_eq_mul, ih]

theorem four_mul_norm_le (x : UnitAddCircle) : 4 * ‖x‖ ≤ ‖char x - 1‖ := by
  obtain ⟨t, rfl, ht⟩ : ∃ t : ℝ, (t : UnitAddCircle) = x ∧ |t| ≤ 1 / 2 := by
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    refine ⟨t - round t, ?_, abs_sub_round t⟩
    rw [AddCircle.coe_sub, sub_eq_self, AddCircle.coe_eq_zero_iff]
    exact ⟨round t, by simp⟩
  have h := Real.mul_abs_le_abs_sin (x := π * t)
    (by rw [abs_mul, abs_of_pos pi_pos]; nlinarith [pi_pos])
  rw [abs_mul, abs_of_pos pi_pos, ← mul_assoc, div_mul_cancel₀ _ pi_ne_zero] at h
  rw [(AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2 (by simpa using ht), char_apply,
    AddCircle.toCircle_apply_mk, Circle.coe_exp, mul_comm _ Complex.I,
    Complex.norm_exp_I_mul_ofReal_sub_one, show 2 * π / 1 * t / 2 = π * t by ring,
    Real.norm_eq_abs, abs_mul, abs_two]
  linarith

def trigonometricPolynomial (b : ℕ) (w : ℕ → ℝ) (x : UnitAddCircle) : ℂ := ∑ j ∈ range b, w j * char x ^ j

theorem norm_trig_sq_eq_sum_char (b : ℕ) (w : ℕ → ℝ) (x : UnitAddCircle) :
    ((‖trigonometricPolynomial b w x‖ : ℂ) ^ 2) =
      ∑ a ∈ range b ×ˢ range b, w a.1 * w a.2 * char (((a.1 : ℤ) - a.2) • x) := by
  rw [← Complex.mul_conj', trigonometricPolynomial, map_sum, sum_mul_sum, sum_product]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [sub_smul, sub_eq_add_neg, AddChar.map_add_eq_mul, ← conj_char]
  simp only [natCast_zsmul, AddChar.map_nsmul_eq_pow, map_mul, Complex.conj_ofReal]
  ring

theorem exists_kernel {b : ℕ} (hb : 2 ≤ b) : ∃ w w' : ℕ → ℝ, 0 < ∑ j ∈ range b, w j ^ 2 ∧
    ∑ j ∈ range b, w' j ^ 2 = 10 / (b ^ 2 + 1) * ∑ j ∈ range b, w j ^ 2 ∧
    ∀ x, ‖trigonometricPolynomial b w' x‖ = ‖char x - 1‖ * ‖trigonometricPolynomial b w x‖ := by
  refine ⟨fun j => j * (b - j), fun j => b - 2 * j - 1, ?_, ?_, fun x => ?_⟩
  · have : (2 : ℝ) ≤ b := mod_cast hb
    exact sum_pos' (fun _ _ => sq_nonneg _) ⟨1, mem_range.2 hb, by push_cast; nlinarith⟩
  · have h1 (N : ℕ) : ∑ j ∈ range N, ((b : ℝ) - 2 * j - 1) ^ 2 =
        (b : ℝ) ^ 2 * N - 2 * b * N ^ 2 + N * (4 * N ^ 2 - 1) / 3 := by
      induction N with
      | zero => simp
      | succ N ih => rw [sum_range_succ, ih]; push_cast; ring
    have h2 (N : ℕ) : ∑ j ∈ range N, ((j : ℝ) * (b - j)) ^ 2 =
        b ^ 2 * (N * (N - 1) * (2 * N - 1) / 6) - 2 * b * (N * (N - 1) / 2) ^ 2 +
          N * (N - 1) * (2 * N - 1) * (3 * N ^ 2 - 3 * N - 1) / 30 := by
      induction N with
      | zero => simp
      | succ N ih => rw [sum_range_succ, ih]; push_cast; ring
    rw [h1, h2]
    field_simp
    ring
  · have h (N : ℕ) : char x * trigonometricPolynomial N (fun j => b - 2 * j - 1) x =
        (1 - char x) * trigonometricPolynomial N (fun j => j * (b - j)) x + N * (b - N) * char x ^ N := by
      unfold trigonometricPolynomial
      induction N with
      | zero => simp
      | succ N ih => rw [sum_range_succ, sum_range_succ, mul_add, ih]; push_cast; ring
    simpa [norm_sub_rev] using congrArg norm (h b)

theorem integral_exp_le {R : ℝ} (hR : 0 < R) : ∫ y : UnitAddCircle, exp (-R⁻¹ * ‖y‖) ≤ 2 * R := by
  have h : ∫ t : ℝ, exp (-R⁻¹ * |t|) = 2 * R := by
    rw [integral_comp_abs (f := fun t => exp (-R⁻¹ * t)), integral_exp_mul_Ioi (by simpa)]
    simp
  rw [← UnitAddCircle.integral_preimage (-(1 / 2)), ← h]
  refine le_trans (le_of_eq ?_) (setIntegral_le_integral (s := Set.Ioc (-(1 / 2)) (-(1 / 2) + 1))
    (.of_integral_ne_zero (by rw [h]; positivity)) (.of_forall fun _ => (exp_pos _).le))
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  rw [(AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2]
  rw [abs_one, abs_le]
  constructor <;> linarith [ht.1, ht.2]

end Torus

open Torus

theorem Fills.sum_char [Fintype G] (h : Fills f B) (x : ι → UnitAddCircle) {c : ι → ℤ}
    (hc : ∀ i, |(c i : ℝ)| ≤ B) :
    ∑ g, ∏ i, char (c i • (f g i - x i)) = Fintype.card G * ∏ i, if c i = 0 then (1 : ℂ) else 0 := by
  by_cases zero : c = 0
  · simp [zero]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 zero
  obtain ⟨g₀, hg⟩ := not_forall.1 (mt (h c hc) zero)
  rw [prod_eq_zero (mem_univ i) (if_neg hi), mul_zero]
  refine eq_zero_of_mul_eq_self_left (b := char (∑ i, c i • f g₀ i)) (fun e => hg ?_) ?_
  · have := four_mul_norm_le (∑ i, c i • f g₀ i)
    rw [e, sub_self, norm_zero] at this
    exact norm_le_zero_iff.1 (by linarith)
  · rw [mul_sum]
    refine Fintype.sum_equiv (Equiv.addLeft g₀) _ _ fun g => ?_
    simp only [char_sum, Equiv.coe_addLeft, map_add, Pi.add_apply, add_sub_assoc, smul_add,
      AddChar.map_add_eq_mul, prod_mul_distrib]

theorem Fills.parseval [Fintype G] (h : Fills f B) (x : ι → UnitAddCircle) {b : ℕ} (hb : b ≤ B + 1)
    (w : ι → ℕ → ℝ) : ∑ g, ∏ i, ‖trigonometricPolynomial b (w i) (f g i - x i)‖ ^ 2 =
      Fintype.card G * ∏ i, ∑ j ∈ range b, w i j ^ 2 := by
  classical
  have diag (i : ι) : ∑ j ∈ range b, (w i j : ℂ) ^ 2 =
      ∑ a ∈ range b ×ˢ range b, w i a.1 * w i a.2 * if (a.1 : ℤ) - a.2 = 0 then (1 : ℂ) else 0 := by
    rw [sum_product]
    exact sum_congr rfl fun j hj => by simp [sub_eq_zero, mem_range.1 hj, sq]
  apply Complex.ofReal_injective
  push_cast
  simp only [norm_trig_sq_eq_sum_char, diag, prod_univ_sum]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun a ha => ?_
  simp only [prod_mul_distrib, ← mul_sum]
  rw [h.sum_char x fun i => ?_]
  · ring
  have mem := mem_product.1 (Fintype.mem_piFinset.1 ha i)
  have h1 : ((a i).1 : ℝ) + 1 ≤ b := mod_cast mem_range.1 mem.1
  have h2 : ((a i).2 : ℝ) + 1 ≤ b := mod_cast mem_range.1 mem.2
  push_cast
  exact abs_sub_le_of_nonneg_of_le (by positivity) (by linarith) (by positivity) (by linarith)

theorem Fills.exists_near [Finite G] (h : Fills f B) (hB : 0 < B) (x : ι → UnitAddCircle) :
    ∃ g, 𝔼 i, ‖f g i - x i‖ ≤ 1 / B := by
  classical
  have := Fintype.ofFinite G
  cases isEmpty_or_nonempty ι
  · exact ⟨0, by simp [hB.le]⟩
  rcases le_total B 1 with small | large
  · exact ⟨0, expect_le univ_nonempty fun i _ => (AddCircle.norm_le_half_period 1 one_ne_zero).trans
      (by rw [abs_one]; gcongr; linarith)⟩
  obtain ⟨b, two, hb, hb'⟩ : ∃ b : ℕ, 2 ≤ b ∧ b ≤ B + 1 ∧ B ≤ b :=
    ⟨⌊B⌋₊ + 1, by simpa using large, by simpa using Nat.floor_le hB.le,
      by simpa using (Nat.lt_floor_add_one B).le⟩
  obtain ⟨w, w', pos, hw, hnorm⟩ := exists_kernel two
  set F : G → ℝ := fun g => ∏ i, ‖trigonometricPolynomial b w (f g i - x i)‖ ^ 2
  have nonneg (g) : 0 ≤ F g := prod_nonneg fun _ _ => sq_nonneg _
  have total : ∑ g, F g = _ := h.parseval x hb fun _ => w
  have total_pos : 0 < ∑ g, F g := by
    rw [total]; exact mul_pos (mod_cast Fintype.card_pos) (prod_pos fun _ _ => pos)
  have second (i) : ∑ g, ‖char (f g i - x i) - 1‖ ^ 2 * F g = 10 / (b ^ 2 + 1) * ∑ g, F g := by
    have e1 (j y) : ‖trigonometricPolynomial b (if j = i then w' else w) y‖ ^ 2 =
        (if j = i then ‖char y - 1‖ ^ 2 else 1) * ‖trigonometricPolynomial b w y‖ ^ 2 := by
      split_ifs <;> simp [hnorm, mul_pow]
    have e2 (j) : ∑ a ∈ range b, (if j = i then w' else w) a ^ 2 =
        (if j = i then 10 / ((b : ℝ) ^ 2 + 1) else 1) * ∑ a ∈ range b, w a ^ 2 := by
      split_ifs <;> simp [hw]
    have := h.parseval x hb fun j => if j = i then w' else w
    simp only [e1, e2, prod_mul_distrib, prod_ite_eq', mem_univ, if_true] at this
    rw [total, mul_left_comm]
    exact this
  have first (i) : ∑ g, ‖f g i - x i‖ * F g ≤ 1 / B * ∑ g, F g := by
    have le (y : UnitAddCircle) : ‖y‖ ≤ B / 32 * ‖char y - 1‖ ^ 2 + 1 / (2 * B) := by
      have := four_mul_norm_le y
      field_simp
      nlinarith [sq_nonneg (B * ‖char y - 1‖ - 4)]
    calc _ ≤ ∑ g, (B / 32 * ‖char (f g i - x i) - 1‖ ^ 2 + 1 / (2 * B)) * F g :=
          sum_le_sum fun g _ => mul_le_mul_of_nonneg_right (le _) (nonneg g)
      _ = (B / 32 * (10 / (b ^ 2 + 1)) + 1 / (2 * B)) * ∑ g, F g := by
          simp only [add_mul, sum_add_distrib, mul_assoc, ← mul_sum, second]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ total_pos.le
          field_simp
          nlinarith
  obtain ⟨g₀, min⟩ := Finite.exists_min fun g => 𝔼 i, ‖f g i - x i‖
  refine ⟨g₀, le_of_mul_le_mul_right (le_trans ?_ (expect_le univ_nonempty fun i _ => first i))
    total_pos⟩
  rw [expect_sum_comm, mul_sum]
  exact sum_le_sum fun g _ => by
    rw [← expect_mul]; exact mul_le_mul_of_nonneg_right (min g) (nonneg g)

theorem Fills.ncard_near_le [Finite G] (h : Fills f B) (hB : 0 < B) (hρ : 0 ≤ ρ)
    (x : ι → UnitAddCircle) : ({g | 𝔼 i, ‖f g i - x i‖ ≤ ρ}.ncard : ℝ) ≤
      Nat.card G * (6 * (ρ + 1 / B)) ^ Fintype.card ι := by
  classical
  have := Fintype.ofFinite G
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
  set R := ρ + 1 / B
  have hR : 0 < R := by positivity
  set φ : UnitAddCircle → ℝ := fun y => exp 1 * exp (-R⁻¹ * ‖y‖)
  have lower (y : ι → UnitAddCircle) :
      ({g | 𝔼 i, ‖f g i - x i‖ ≤ ρ}.ncard : ℝ) ≤ ∑ g, ∏ i, φ (y i - f g i) := by
    obtain ⟨g₀, near⟩ := h.exists_near hB (y - x)
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_setOf, natCast_card_filter,
      ← Equiv.sum_comp (Equiv.addRight g₀) fun g => ∏ i, φ (y i - f g i)]
    refine sum_le_sum fun g _ => ?_
    simp only [φ, ← exp_add, ← exp_sum]
    split_ifs with hg
    · have le : 𝔼 i, ‖y i - f (g + g₀) i‖ ≤ R := by
        refine le_trans ?_ (add_le_add hg near)
        rw [← expect_add_distrib]
        refine expect_le_expect fun i _ => le_trans (le_of_eq ?_) (norm_add_le _ _)
        rw [norm_sub_rev, map_add, Pi.add_apply, Pi.sub_apply]
        congr 1
        abel
      rw [one_le_exp_iff, sum_add_distrib, ← mul_sum, ← Fintype.card_mul_expect fun i => ‖_‖]
      have := mul_le_mul_of_nonneg_left (inv_mul_le_one_of_le₀ le hR.le)
        (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))
      simp only [sum_const, card_univ, nsmul_eq_mul, Equiv.coe_addRight]
      linarith
    · positivity
  have int (g) : Integrable fun y : ι → UnitAddCircle => ∏ i, φ (y i - f g i) :=
    Continuous.integrable_of_hasCompactSupport (by simp only [φ]; fun_prop) (.of_compactSpace _)
  have le := integral_mono (integrable_const _) (integrable_finset_sum univ fun g _ => int g) lower
  have each (g) : ∫ y : ι → UnitAddCircle, ∏ i, φ (y i - f g i) = (∫ y, φ y) ^ Fintype.card ι := by
    rw [integral_fintype_prod_volume_eq_prod fun i y => φ (y - f g i)]
    simp only [integral_sub_right_eq_self φ, prod_const, card_univ]
  rw [integral_finset_sum _ fun g _ => int g] at le
  simp only [each, integral_const, probReal_univ, one_smul, sum_const, card_univ, nsmul_eq_mul] at le
  rw [Nat.card_eq_fintype_card]
  refine le.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (integral_nonneg fun y => by simp only [φ]; positivity) ?_ _) (by positivity))
  rw [integral_const_mul]
  nlinarith [integral_exp_le hR, exp_one_lt_d9, exp_pos 1]

end FontaineMazurTheory.Traces
