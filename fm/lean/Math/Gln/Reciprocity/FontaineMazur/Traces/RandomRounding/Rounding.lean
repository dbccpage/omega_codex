import Gln.Reciprocity.FontaineMazur.Traces.Information
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section

open Finset Real CatZeroCone EuclideanCone
open scoped BigOperators

namespace FontaineMazurTheory.Traces.Unseen

variable {m K : ℕ} [NeZero m] [NeZero K] {ι Ω : Type} [Fintype ι]

theorem sum_div_sub (N : ℤ) (k : ℕ) : ∑ d : Fin K, ((N + k + d.1) / K - (N + d.1) / K) = k := by
  rw [Fin.sum_univ_eq_sum_range fun d => (N + k + d) / K - (N + d) / K]
  induction k with
  | zero => simp
  | succ k ih =>
    have step := sum_range_sub (fun d : ℕ => (N + k + d) / K) K
    rw [Int.add_ediv_of_dvd_right dvd_rfl, Int.ediv_self (NeZero.ne _)] at step
    simp only [sum_sub_distrib, Nat.cast_succ, Nat.cast_zero, add_zero, ← add_assoc,
      add_right_comm _ (1 : ℤ)] at ih step ⊢
    linarith

theorem sum_div_ne_le (N N' : ℤ) :
    ∑ d : Fin K, (if (N' + d.1) / K = (N + d.1) / K then 0 else 1) ≤ |N' - N| := by
  wlog le : N ≤ N' generalizing N N'
  · simpa only [eq_comm, abs_sub_comm] using this N' N (by omega)
  obtain ⟨k, rfl⟩ := Int.le.dest le
  refine le_trans (sum_le_sum fun d _ => ?_) ((sum_div_sub (K := K) N k).le.trans (by simp))
  have : (N + d.1) / K ≤ (N + k + d.1) / K := Int.ediv_le_ediv (mod_cast NeZero.pos K) (by omega)
  split_ifs <;> omega

variable (m) in
def digit (d : Fin K) (x : UnitAddCircle) : ZMod m := ((⌊m * K * x.out⌋ + d.1) / K : ℤ)

theorem floor_add_div (t : ℝ) (a d : ℤ) :
    (⌊m * K * (t + a / m)⌋ + d) / K = (⌊m * K * t⌋ + d) / K + a := by
  have := NeZero.ne (m : ℝ)
  rw [show m * K * (t + a / m) = m * K * t + (a * K : ℤ) by push_cast; field_simp,
    Int.floor_add_intCast, add_right_comm, Int.add_mul_ediv_right _ _ (NeZero.ne _)]

theorem digit_coe (d : Fin K) (t : ℝ) : digit m d t = ((⌊m * K * t⌋ + d.1) / K : ℤ) := by
  obtain ⟨⟨_, a, rfl⟩, e⟩ := QuotientAddGroup.mk_out_eq_mul (AddSubgroup.zmultiples (1 : ℝ)) t
  replace e : (t : UnitAddCircle).out = t + (a * m : ℤ) / m := by simpa [NeZero.ne m] using e
  rw [digit, e, floor_add_div]
  simp

theorem expect_digit_ne_le (x y : UnitAddCircle) (a : ZMod m) :
    𝔼 d : Fin K, (if digit m d (x + y) = digit m d x + a then 0 else 1 : ℝ) ≤
      m * ‖y - ((a.val / m : ℝ) : UnitAddCircle)‖ + (K : ℝ)⁻¹ := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨r, e, norm⟩ : ∃ r : ℝ, y - ((a.val / m : ℝ) : UnitAddCircle) = r ∧
      ‖(r : UnitAddCircle)‖ = |r| := by
    obtain ⟨r, e⟩ := QuotientAddGroup.mk_surjective (y - ((a.val / m : ℝ) : UnitAddCircle))
    have : ((r - round r : ℝ) : UnitAddCircle) = r := by
      rw [AddCircle.coe_sub, sub_eq_self, AddCircle.coe_eq_zero_iff]
      exact ⟨round r, by simp⟩
    exact ⟨r - round r, by rw [this, e], by rw [this, UnitAddCircle.norm_eq]⟩
  rw [e, norm, eq_add_of_sub_eq e, ← add_assoc, ← AddCircle.coe_add, ← AddCircle.coe_add,
    ← Int.cast_natCast a.val]
  simp only [digit_coe, floor_add_div]
  simp only [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val, add_left_inj]
  have pos : (0 : ℝ) < K := mod_cast NeZero.pos K
  have le := (Int.cast_le (R := ℝ)).2 (sum_div_ne_le (K := K) ⌊m * K * t⌋ ⌊m * K * (t + r)⌋)
  push_cast at le
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, div_le_iff₀ pos, add_mul,
    inv_mul_cancel₀ pos.ne']
  refine le_trans (sum_le_sum fun d _ => by split_ifs <;> simp_all) (le.trans ?_)
  have := abs_le.1 (show |m * K * r| ≤ m * K * |r| by simp)
  rw [abs_le]
  constructor <;> linarith [Int.floor_le (m * K * t), Int.floor_le (m * K * (t + r)),
    Int.lt_floor_add_one (m * K * t), Int.lt_floor_add_one (m * K * (t + r))]

theorem entropy_le_of_sparse [Fintype Ω] [Nonempty Ω] (c : Ω → ι → ZMod m) {θ : ℝ} (pos : 0 < θ)
    (h : m * 𝔼 ω, 𝔼 i, (if c ω i = 0 then 0 else 1 : ℝ) ≤ θ ^ 2) :
    univ.entropy c ≤ Fintype.card ι * (2 * θ) := by
  classical
  have hm := NeZero.pos m
  let code (a : ZMod m) : ℝ := θ + m / θ * if a = 0 then 0 else 1
  have kraft : ∑ a, exp (-code a) ≤ 1 := by
    have each (a : ZMod m) : exp (-code a) ≤ exp (-θ) * (θ / m + if a = 0 then 1 else 0) := by
      simp only [code, neg_add, exp_add]
      gcongr
      split_ifs
      · simp only [mul_zero, neg_zero, exp_zero, CompatibilityTheory.le_add_iff_nonneg_left]; positivity
      · rw [mul_one, add_zero, exp_neg, ← inv_div (m : ℝ) θ]
        exact inv_anti₀ (by positivity) (by linarith [add_one_le_exp (m / θ)])
    refine (sum_le_sum fun a _ => each a).trans ?_
    rw [← mul_sum, exp_neg, inv_mul_le_one₀ (exp_pos θ)]
    simpa [sum_add_distrib, mul_div_cancel₀ θ (NeZero.ne (m : ℝ))] using add_one_le_exp θ
  refine (entropy_le_expect univ_nonempty (t := univ) (fun _ _ => mem_univ _)
    (fun a => ∑ i, code (a i)) ?_).trans ?_
  · simp only [← sum_neg_distrib, exp_sum]
    rw [← Fintype.prod_sum fun (_ : ι) a => exp (-code a)]
    exact prod_le_one₀ (fun _ _ => by positivity) fun _ _ => kraft
  cases isEmpty_or_nonempty ι
  · simp
  simp only [← Fintype.card_mul_expect, ← mul_expect, code, expect_add_distrib, Fintype.expect_const]
  gcongr
  rw [two_mul, add_le_add_iff_left, div_mul_eq_mul_div, div_le_iff₀ pos, ← sq]
  exact h

variable (K) in
def rounded (x : Ω → ι → UnitAddCircle) (a : Ω → ι → ZMod m) (ω : (Ω × Fin K) × (ι → ZMod m)) :
    ι → ZMod m := ω.2 + fun i => digit m ω.1.2 (x ω.1.1 i) - a ω.1.1 i

variable [Finite Ω] [Nonempty Ω] (x : Ω → ι → UnitAddCircle) (a : Ω → ι → ZMod m)

theorem isUniform_rounded : IsUniform (rounded K x a) :=
  isUniform_snd.comp_equiv (.prodShear (.refl _) fun ω : Ω × Fin K =>
    .addRight fun i => digit m ω.2 (x ω.1 i) - a ω.1 i)

theorem logRange_rounded : logRange (rounded K x a) = Fintype.card ι * log m := by
  obtain ⟨ω⟩ := ‹Nonempty Ω›
  rw [logRange_of_surjective fun z => ⟨((ω, 0), z - rounded K x a ((ω, 0), 0)), by simp [rounded]⟩,
    Nat.card_fun]
  simp

theorem dist_info_rounded_sq_le [Nonempty ι] (P : Points) {x' : Ω → ι → UnitAddCircle} {ε θ : ℝ}
    (near : ∀ ω, 𝔼 i, ‖x' ω i - x ω i - (((a ω i).val / m : ℝ) : UnitAddCircle)‖ ≤ ε) (pos : 0 < θ)
    (le : m * (m * ε + (K : ℝ)⁻¹) ≤ θ ^ 2) :
    dist (P.info (rounded (m := m) K x 0)) (P.info (rounded K x' a)) ^ 2 ≤
      4 * (Fintype.card ι * (2 * θ)) := by
  classical
  have := Fintype.ofFinite Ω
  refine (P.dist_info_sq_le_entropy (isUniform_rounded _ _) (isUniform_rounded _ _)
    (fun ω => rounded K x 0 ω - rounded K x' a ω) fun _ _ => Points.eq_iff_eq_of_sub_eq).trans ?_
  gcongr
  refine entropy_le_of_sparse _ pos (le_trans (mul_le_mul_of_nonneg_left ?_ m.cast_nonneg) le)
  have iff (ω i) : (rounded K x 0 ω - rounded K x' a ω) i = 0 ↔
      digit m ω.1.2 (x ω.1.1 i + (x' ω.1.1 i - x ω.1.1 i)) = digit m ω.1.2 (x ω.1.1 i) + a ω.1.1 i := by
    simp only [rounded, Pi.sub_apply, Pi.add_apply, Pi.zero_apply, add_sub_cancel]
    constructor <;> intro h <;> linear_combination -h
  simp only [iff]
  rw [← univ_product_univ, expect_product, expect_comm]
  refine expect_le univ_nonempty fun z _ => ?_
  rw [← univ_product_univ, expect_product]
  refine expect_le univ_nonempty fun ω _ => ?_
  rw [expect_comm]
  refine le_trans (expect_le_expect fun i _ =>
    expect_digit_ne_le (K := K) (x ω i) (x' ω i - x ω i) (a ω i)) ?_
  grw [expect_add_distrib, ← mul_expect, Fintype.expect_const, near ω]

theorem isFrame_rounded {V : Type} [AddCommGroup V] (χ : V → ι → UnitAddCircle)
    (u : (ι → ZMod m) → V) : IsFrame (rounded K (fun ω : V × _ => χ (ω.1 + u ω.2)) Prod.snd)
      fun ω => (ω.1.1.1 + u ω.1.1.2, ω.1.2, ω.2) where
  exists_pair ω ω' := by
    generalize rounded K _ _ ω = Z
    obtain ⟨⟨⟨v, s⟩, d⟩, z⟩ := ω'
    let s' (i) := z i + digit m d (χ (v + u s) i) - Z i
    refine ⟨(((v + u s - u s', s'), d), z), funext fun i => ?_, by simp⟩
    simp only [rounded, Pi.add_apply, sub_add_cancel, s']
    ring
  eq := by
    rintro ⟨⟨⟨v, s⟩, d⟩, z⟩ ⟨⟨⟨v', s'⟩, d'⟩, z'⟩ same kept
    simp only [Prod.mk.injEq] at kept
    obtain ⟨e, rfl, rfl⟩ := kept
    obtain rfl : s = s' := funext fun i => by simpa [rounded, e] using congrFun same i
    simpa using e

end FontaineMazurTheory.Traces.Unseen
