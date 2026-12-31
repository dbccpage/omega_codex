import Gln.Reciprocity.FontaineMazur.Heights.Excess
import Gln.Reciprocity.FontaineMazur.Heights.Contact.FixedDigitsCost

open Finset Filter Topology NumberField Discrete CatZeroCone EuclideanCone ModP FiltrationCone
open scoped NNReal RealInnerProductSpace Matrix
noncomputable section
namespace FontaineMazurTheory.Heights

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F} {ι κ Γ Δ : Type} [Fintype ι]
  [Fintype κ] [Finite Γ] [Nonempty Γ] [Finite Δ] [Nonempty Δ]

variable (X) in
theorem excessLE_add : ∃ p₀ : ℕ, ∀ (a b : ℝ → ℝ) (C s t t' q q' : ℝ) (S : Finset ℕ),
    IsDivisor C a → IsDivisor C b → 0 < s → s ≤ t → (∀ μ, a μ ≠ 0 → μ ≤ s) →
    (∀ μ, b μ ≠ 0 → μ ∈ Set.Ioc t t') → (∀ p ∈ S, p.Prime ∧ p₀ ≤ p ∧ t' ≤ p * t) →
    ExcessLE X a q → ExcessLE X b q' →
    ExcessLE X (a + b) (q + q' + (deg a * wt b + wt a * deg b) -
      ∑ p ∈ S, Real.log p * ∫ μ in Set.Ioc (s / p) s, a μ * ∑' i : ℕ, b (p ^ i * μ)) := by
  refine ⟨(discr F).natAbs + 1, fun a b C s t t' q q' S ha hb hs sep lowA highB hS ea eb =>
    excessLE_of_penalty (ha.add hb) fun ε hε => ?_⟩
  lift s to ℝ≥0 using hs.le
  have nat := tendsto_natCast_atTop_atTop (R := ℝ)
  obtain ⟨c, hc, bound⟩ := (nat.eventually (ha.add hb).eventually).exists
  have hε' : 0 < ε / 6 := by positivity
  set W := ∑ p ∈ S, Real.log p with hW
  have W₀ : 0 ≤ W := sum_nonneg fun p _ => Real.log_natCast_nonneg p
  obtain ⟨τ, hτ, small₁⟩ := ((eventually_gt_atTop 0).and
    ((nat.const_div_atTop ((deg a + deg b) * W * (2 * c * s) ^ 2 / 2)).eventually_le_const hε')).exists
  have grow : Tendsto (fun L : ℕ => Real.exp (L / 4)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (nat.atTop_div_const four_pos)
  have pos (p) (mem : p ∈ S) : (0 : ℝ) < s / p := div_pos hs (mod_cast (hS p mem).1.pos)
  have above (p) (mem : p ∈ S) (μ) (ne : b μ ≠ 0) : s / p < μ :=
    ((div_le_self hs.le (mod_cast (hS p mem).1.pos)).trans sep).trans_lt (highB μ ne).1
  filter_upwards [ea _ hε', eb _ hε', eventually_gt_atTop c, eventually_ge_atTop (6 * c * ∏ p ∈ S, p),
    grow.eventually_ge_atTop 6,
    (grow.const_div_atTop ((deg a + deg b) * 2 * W ^ 2 * (2 * c * s + τ) ^ 2)).eventually_le_const hε',
    S.eventually_all.2 fun p mem => (Real.tendsto_exp_neg_atTop_nhds_zero.comp nat).eventually_le_const (pos p mem)]
    with L ea eb hL large six small₂ low
  have limit := tendsto_finset_sum S fun p mem => (contactAt_eq (hS p mem).1.one_lt (pos p mem) ha hb (above p mem) ▸
    tendsto_contactAt (hS p mem).1.one_lt (pos p mem) ha hb (above p mem) (low p mem)).const_mul (Real.log p)
  rw [sum_congr rfl fun p mem => by rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (hS p mem).1.ne_zero)]] at limit
  filter_upwards [ea, eb, eventually_gt_atTop 0, limit.eventually_const_le (sub_lt_self _ hε'),
    (nat.const_div_atTop (768 * Real.exp (L / 4))).eventually_le_const hε'] with N ea eb hN near small₃
  have le {f} {D} (hf : IsDivisor D f) (μ) : read L N f μ ≤ N * f μ := by
    have := mul_nonneg N.cast_nonneg (hf.nonneg μ)
    rw [read]; split_ifs; exacts [Nat.floor_le this, mod_cast this]
  have ne {f : ℝ → ℝ} {μ} (h : read L N f μ ≠ 0) : f μ ≠ 0 := fun zero => h (by simp [read, zero])
  have meas {f} {D} (hf : IsDivisor D f) : Measurable (read L N f) :=
    .ite measurableSet_Ioi (hf.measurable.const_mul _).nat_floor measurable_const
  have count : IsCount (c * N : ℕ) (Real.exp (-L)) c (read L N (a + b)) :=
    ⟨meas hc, fun μ => by grw [le hc, bound, Nat.cast_mul, mul_comm],
      fun μ h => ⟨(ite_ne_right_iff.1 h).1, (hc.support μ (ne h)).2⟩⟩
  have sum : read L N (a + b) = read L N a + read L N b := funext fun μ => by
    have : a μ = 0 ∨ b μ = 0 := by by_contra! h; linarith [lowA μ h.1, (highB μ h.2).1]
    rcases this with h | h <;> simp [read, h]
  rw [sum] at count ⊢
  have ratio : c ≤ 2 ^ (3 * L) * Real.exp (-L) := by
    rw [Real.exp_neg, le_mul_inv_iff₀ (Real.exp_pos _), ← Real.exp_one_pow, pow_mul, pow_succ', mul_pow]
    gcongr
    exacts [mod_cast (hL.trans Nat.lt_two_pow_self).le, by linarith [Real.exp_one_lt_d9]]
  have key := cost_penalisedHeight_add_contact X (meas ha) (meas hb) sep (fun μ h => lowA μ (ne h)) (fun μ h => (highB μ (ne h)).1)
    (Real.exp_pos _) hs count (T := τ * N) (by positivity) (by omega) ratio (S := S)
    (fun p mem => ⟨(hS p mem).1, not_dvd_discr_of_lt (by have := (hS p mem).2.1; rw [Int.abs_eq_natAbs]; omega)⟩)
    (fun p mem μ h => (highB μ (ne h)).2.trans (hS p mem).2.2) (z := L ^ 2 * N)
    (by linarith [Nat.mul_le_mul_right (L * N) large]) (Λ := Real.exp (L / 4) * N) (by positivity)
  have penalty (α) := cost_penalisedHeight_mono (x := boxPoint X (fun _ : Unit => α) fun _ => L ^ 2 * N)
    (Λ := 6 * (Real.exp (L / 4) * N)) (Λ' := Real.exp (L / 2) * N) (by positivity)
    (by grw [six, ← mul_assoc, ← Real.exp_add]; exact le_of_eq (by ring_nf))
  have tameA := (count.below (meas ha) fun _ => Nat.le_add_right ..).tame (Real.exp_pos _)
  have tameB := (count.below (meas hb) fun _ => Nat.le_add_left ..).tame (Real.exp_pos _)
  have degLE {f} (hf : IsDivisor C f) (h : Tame (read L N f ·)) : deg (read L N f ·) ≤ N * deg f :=
    (h.deg_mono (hf.tame.mul N) fun μ _ => le hf μ).trans_eq (Tame.deg_mul ..)
  have cross {f g} (hf : IsDivisor C f) (hg : IsDivisor C g) (h : Tame (read L N f ·)) (h' : Tame (read L N g ·)) :
      deg (read L N f ·) * wt (read L N g ·) ≤ N * deg f * (N * wt g) :=
    mul_le_mul (degLE hf h) ((h'.wt_mono (hg.tame.mul N) fun μ _ => le hg μ).trans_eq (Tame.wt_mul ..))
      (Tame.wt_nonneg fun _ => Nat.cast_nonneg _) (mul_nonneg N.cast_nonneg (Tame.deg_nonneg hf.nonneg))
  simp only [excess, Fintype.sum_unique, Pi.add_apply, Nat.cast_add, tameA.deg_add tameB, tameA.wt_add tameB,
    ← hW, NNReal.coe_mul, NNReal.coe_natCast, Nat.cast_mul] at key ea eb ⊢
  have errors : 768 * (Real.exp (L / 4) * N) + (deg (read L N a ·) + deg (read L N b ·)) *
      (W * (2 * (c * N) * s) ^ 2 / (2 * (τ * N)) + 2 * W ^ 2 * (2 * (c * N) * s + τ * N) ^ 2 / (Real.exp (L / 4) * N)) ≤
        (ε / 6 + ε / 6 + ε / 6) * N ^ 2 := by
    grw [degLE ha tameA, degLE hb tameB]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (add_le_add_three small₁ small₂ small₃) (sq_nonneg _))
    field_simp
    ring
  simp only [← mul_div_assoc, ← sum_div] at near
  rw [le_div_iff₀ (by positivity)] at near
  linear_combination key + ea + eb + errors + near + penalty (digits (read L N a)) + penalty (digits (read L N b)) +
    cross ha hb tameA tameB + cross hb ha tameB tameA

end FontaineMazurTheory.Heights
