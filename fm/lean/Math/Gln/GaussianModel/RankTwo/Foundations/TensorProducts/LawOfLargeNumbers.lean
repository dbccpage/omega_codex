import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.Independence
import Mathlib.Probability.Moments.SubGaussian

noncomputable section
namespace RankTwoForms.ValuedField
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub MeasureTheory Real
open scoped Finset

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ β : Type} [Finite ι] [Finite κ] {M Y Z : K.Mod ι} {I J N N' : K.Mod Unit} {B E : K.Sub ι}
  {A A' : K.Sub Unit} {a b m m' v v' x : ℝ}

theorem gens_inf_target (m : M ≤ sub E) (y : Y ≤ sub E) (B : K.Sub ι) : gens ((M ⊔ sub B) ⊓ sub E) Y = gens M (Y ⊔ sub B) := by
  rw [sup_inf_assoc_of_le _ m, ← Hom.map_inf, gens_sup_sub, Hom.map_inf, ← sup_inf_assoc_of_le _ y, ← gens_inf, inf_comm _ (sub E), ← inf_assoc,
    inf_of_le_left m, gens_inf]

theorem inf_target (m : M ≤ sub E) (B : K.Sub ι) : frk ((M ⊔ sub B) ⊓ sub E) = frk (M ⊔ sub B) := by
  rw [← gens_bot_eq_fibreRank, gens_inf_target m bot_le, ← gens_sup_sub, gens_bot_eq_fibreRank]

theorem expProb_inf_target (m : M ≤ sub E) (y : Y ≤ sub E) (B : K.Sub ι) : expProb ((M ⊔ sub B) ⊓ sub E) Y = expProb (M ⊔ sub B) Y := by
  ext t; simp [expProb, inf_target m, gens_inf_target (twist_le_sub.2 m) y, gens_sup_sub]

theorem smul_le_target (g : I ≲ N ⊔ sub A) (y : Y ≲ M ⊔ sub B) : I • Y ≤ sub ((span M ⊔ B) ⊓ (span N ⊔ A).pow ι) := by
  grw [← span_le_iff, span_smul, g.span_le, y.span_le]; simp

theorem fibreRank_smul_target (h : Apart (N.prod (sub A)) (M.prod (sub B)) := by sites) : frk (N • M ⊔ sub (B ⊔ A.pow ι)) = frk (N ⊔ sub A) * frk (M ⊔ sub B) := by
  rw [← fibreRank_smul _ _, sup_sub_smul_sup_sub, inf_target (smul_le_target (by within) (by within))]

theorem fibreRank_mul_target (h : Apart (N.prod (sub A)) (N'.prod (sub A')) := by sites) : frk (N * N' ⊔ sub (A ⊔ A')) = frk (N ⊔ sub A) * frk (N' ⊔ sub A') := by
  rw [← fibreRank_smul_target h, pow_unit, sup_comm A]; rfl

theorem expLaw_smul_target (g : I ≲ N ⊔ sub A := by within) (y : Y ≲ M ⊔ sub B := by within)
    (h : Apart (I.prod (N.prod (sub A))) (Y.prod (M.prod (sub B))) := by sites) :
    expLaw (N • M ⊔ sub (B ⊔ A.pow ι)) (I • Y) = expLaw (N ⊔ sub A) I ∗ expLaw (M ⊔ sub B) Y := by
  rw [← expLaw_smul g y, sup_sub_smul_sup_sub, expLaw_congr (expProb_inf_target (smul_le_target (by within) (by within)) (smul_le_target g y) _)]

theorem expLaw_mul_target (g : I ≲ N ⊔ sub A := by within) (y : J ≲ N' ⊔ sub A' := by within)
    (h : Apart (I.prod (N.prod (sub A))) (J.prod (N'.prod (sub A'))) := by sites) :
    expLaw (N * N' ⊔ sub (A ⊔ A')) (I * J) = expLaw (N ⊔ sub A) I ∗ expLaw (N' ⊔ sub A') J := by
  rw [← expLaw_smul_target g y h, pow_unit, sup_comm A]; rfl

theorem len_smul_target (N : K.Mod Unit) (A : K.Sub Unit) (Y Z : K.Mod ι) (B : K.Sub ι) (w : Y ≲ Z ⊔ sub B := by within)
    (h : Apart (N.prod (sub A)) (Y.prod (Z.prod (sub B))) := by sites) : len (N • Y) (N • Z ⊔ sub (B ⊔ A.pow ι)) = frk (N ⊔ sub A) * len Y (Z ⊔ sub B) := by
  rw [← len_smul_right _ _ _ w, sup_sub_smul_sup_sub, len_inf_of_le (smul_le_target .rfl w), sup_smul_eq, len_sup_of_le]
  simp; order

theorem len_mul_target (N : K.Mod Unit) (A : K.Sub Unit) (I J : K.Mod Unit) (A' : K.Sub Unit) (w : I ≲ J ⊔ sub A' := by within)
    (h : Apart (N.prod (sub A)) (I.prod (J.prod (sub A'))) := by sites) : len (N * I) (N * J ⊔ sub (A ⊔ A')) = frk (N ⊔ sub A) * len I (J ⊔ sub A') := by
  rw [← len_smul_target N A I J A', pow_unit, sup_comm A]; rfl

def expMean (M Y : K.Mod ι) : ℝ := vol M Y / frk M

@[simp] theorem expMean_move (g) (M Y : K.Mod ι) : expMean (move g M) (move g Y) = expMean M Y := by simp [expMean]

theorem expMean_eq_integral (M Y : K.Mod ι) (w : M ≋ Y := by within) : expMean M Y = ∫ e, e ∂expLaw M Y := by
  obtain n | n := eq_or_ne (frk M) 0
  · simp [expMean, n, expLaw_of_frk_eq_zero n w.2]
  · rw [expMean, vol_eq_mean M Y, mul_div_cancel_left₀ _ n]

theorem vol_smul_smul (g : N ≋ I := by within) (y : M ≋ Y := by within) (h : Apart (N.prod I) (M.prod Y) := by sites) :
    vol (N • M) (I • Y) = vol N I * frk M + frk N * vol M Y := by
  rw [← vol_add_vol _ (I • M) _ ⟨g.1.smul .rfl, g.2.smul .rfl⟩ ⟨.smul .rfl y.1, .smul .rfl y.2⟩, g.freeRk_eq]
  unfold vol
  rw [len_smul_left N I M, len_smul_left I N M, len_smul_right I M Y, len_smul_right I Y M]; ring

theorem expMean_smul (n : frk N ≠ 0) (m : frk M ≠ 0) (g : N ≋ I := by within) (y : M ≋ Y := by within) (h : Apart (N.prod I) (M.prod Y) := by sites) :
    expMean (N • M) (I • Y) = expMean N I + expMean M Y := by rw [expMean, vol_smul_smul, fibreRank_smul N M, ← div_add_div _ _ n m]; rfl

theorem expMean_mul (n : frk N ≠ 0) (m : frk N' ≠ 0) (g : N ≋ I := by within) (y : N' ≋ J := by within) (h : Apart (N.prod I) (N'.prod J) := by sites) :
    expMean (N * N') (I * J) = expMean N I + expMean N' J := expMean_smul n m

theorem relLaw_smul (g : I ≲ N := by within) (y : Y ≲ M := by within) (h : Apart (N.prod I) (M.prod Y) := by sites) :
    relLaw (N • M) (I • Y) = relLaw N I ∗ relLaw M Y := by
  rw [relLaw_eq_expLaw _ _ (g.smul y), relLaw_eq_expLaw N I, relLaw_eq_expLaw M Y, expLaw_smul, fibreRank_smul N M, Measure.conv_smul_left, Measure.conv_smul_right,
    smul_smul, ENNReal.ofReal_mul (by simp)]

structure Concentrated (M Y : K.Mod ι) (m v : ℝ) : Prop where
  comm : M ≋ Y
  mgf (l : ℝ) : ∫ e, exp (l * (e - m)) ∂expLaw M Y ≤ exp (v * l ^ 2 / 2)

theorem concentrated_of_le (l : Y ≤ twist a M) (l' : twist b M ≤ Y) : Concentrated M Y (expMean M Y) ((b - a) ^ 2 / 4) := by
  refine ⟨by within, fun t => ?_⟩
  obtain n | n := eq_or_ne (frk M) 0
  · rw [expLaw_of_frk_eq_zero n]; simp [exp_nonneg]
  have := isProbabilityMeasure_expLaw (Y := Y) n
  rw [expMean_eq_integral M Y]
  refine ((ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (X := fun e => e) (by fun_prop) ((ae_le_exponent l).and (ae_exponent_le l'))).mgf_le t).trans ?_
  norm_num [div_pow]

namespace Concentrated
variable (c : Concentrated M Y m v)
include c

protected theorem mono (l : v ≤ v') : Concentrated M Y m v' := ⟨c.comm, fun t => by grw [c.mgf, l]⟩
protected theorem move (g) : Concentrated (move g M) (move g Y) m v := ⟨⟨c.comm.1.move g, c.comm.2.move g⟩, by simpa using c.mgf⟩

theorem of_conv {G H : K.Mod κ} (d : Concentrated N I m' v') (w : H ≋ G) (e : expLaw H G = expLaw N I ∗ expLaw M Y) : Concentrated H G (m' + m) (v' + v) := by
  refine ⟨w, fun l => ?_⟩
  rw [e, integral_conv (e ▸ integrable_expLaw H G)]
  simp only [add_sub_add_comm, mul_add, add_mul, add_div, exp_add, integral_const_mul, integral_mul_const]
  gcongr
  exacts [d.mgf l, c.mgf l]

protected theorem smul (d : Concentrated N I m' v') (h : Apart (N.prod I) (M.prod Y) := by sites) : Concentrated (N • M) (I • Y) (m' + m) (v' + v) :=
  c.of_conv d ⟨d.comm.1.smul c.comm.1, d.comm.2.smul c.comm.2⟩ (expLaw_smul d.comm.2 c.comm.2)

theorem integral_le {f : ℝ → ℝ} (l C : ℝ) (n : ∀ e, 0 ≤ f e) (h : ∀ e, f e ≤ exp (C + l * (e - m))) : ∫ e, f e ∂expLaw M Y ≤ exp (C + v * l ^ 2 / 2) := by
  have := c.comm
  refine (integral_mono_of_nonneg (ae_of_all _ n) (integrable_expLaw M Y (f := fun e => exp (C + l * (e - m)))) (ae_of_all _ h)).trans ?_
  simp only [exp_add, integral_const_mul]; grw [c.mgf]

private theorem tail {S : Set ℝ} (s : ℝ) (o : s ^ 2 = 1) (k : MeasurableSet S) (l : ∀ e ∈ S, x ≤ s * (e - m)) (h : 0 ≤ x) (p : 0 < v) :
    (expLaw M Y).real S ≤ exp (-x ^ 2 / (2 * v)) := by
  rw [← integral_indicator_one k]
  refine (c.integral_le (x / v * s) (-(x / v * x)) (Set.indicator_nonneg (by simp)) fun e => Set.indicator_apply_le' (fun i => one_le_exp ?_)
    fun _ => exp_nonneg _).trans_eq (by rw [mul_pow, o]; congr 1; field)
  linear_combination x / v * l e i

private theorem integral_posPart_le_gaussian (s : ℝ) (o : s ^ 2 = 1) (h : 0 ≤ x) (p : 0 < v) : ∫ e, max (s * (e - m) - x) 0 ∂expLaw M Y ≤ √v * exp (-x ^ 2 / (2 * v)) := by
  obtain ⟨r, q, rfl⟩ : ∃ r, 0 < r ∧ r ^ 2 = v := ⟨√v, by positivity, sq_sqrt p.le⟩
  refine (c.integral_le ((x / r ^ 2 + 1 / r) * s) (log r - 1 - (x / r ^ 2 + 1 / r) * x) (by simp) fun e => ?_).trans ?_
  · refine max_le ((le_total (s * (e - m) - x) 0).elim (·.trans (exp_nonneg _)) fun y => ?_) (exp_nonneg _)
    calc _ = r * ((0 + 1 / r) * (s * (e - m) - x) - 1 + 1) := by field
      _ ≤ exp (log r) * exp ((x / r ^ 2 + 1 / r) * (s * (e - m) - x) - 1) := by grw [exp_log q, ← add_one_le_exp]; gcongr; positivity
      _ = _ := by rw [← exp_add]; congr 1; ring
  · rw [sqrt_sq q.le, mul_pow, o]
    calc _ = exp (log r + -x ^ 2 / (2 * r ^ 2) - 1 / 2) := by congr 1; field
      _ ≤ _ := by grw [sub_le_self _ one_half_pos.le, exp_add, exp_log q]

theorem expProb_le (h : 0 ≤ x) (p : 0 < v := by positivity) : expProb M Y (m - x) ≤ exp (-x ^ 2 / (2 * v)) :=
  expLaw_Iic M Y _ c.comm.2 ▸ c.tail (-1) (by simp) measurableSet_Iic (by grind) h p

theorem gens_le (h : 0 ≤ x) (p : 0 < v := by positivity) : gens (twist (m + x) M) Y ≤ frk M * exp (-x ^ 2 / (2 * v)) := by
  rw [gens_twist_eq]
  obtain n | n := eq_or_ne (frk M) 0
  · simp [n]
  have := isProbabilityMeasure_expLaw n c.comm.2 c.comm.1
  grw [← expLaw_Iic M Y _ c.comm.2, ← probReal_compl_eq_one_sub measurableSet_Iic, c.tail 1 (by simp) measurableSet_Iic.compl (by grind) h p]; simp

theorem len_twist_sub_le (h : 0 ≤ x) (p : 0 < v := by positivity) : len Y (twist (m - x) M) ≤ frk M * (√v * exp (-x ^ 2 / (2 * v))) := by
  rw [len_twist_eq_mean M Y _ c.comm.2]
  exact mul_le_mul_of_nonneg_left (by simpa [sub_right_comm] using c.integral_posPart_le_gaussian (-1) (by simp) h p) (by simp)

theorem twist_add_len_le (h : 0 ≤ x) (p : 0 < v := by positivity) : len (twist (m + x) M) Y ≤ frk M * (√v * exp (-x ^ 2 / (2 * v))) := by
  rw [twist_len_eq_mean M Y _ c.comm]
  exact mul_le_mul_of_nonneg_left (by simpa [sub_sub] using c.integral_posPart_le_gaussian 1 (by simp) h p) (by simp)

private theorem limit {y : ℝ} (h : ∀ v', 0 < v' → Concentrated M Y m v' → y ≤ frk M * √v') : y ≤ frk M * √v := by
  have : y ≤ frk M * √(max v 0) := ge_of_tendsto ((by fun_prop : Continuous fun v => frk M * √v).continuousWithinAt (s := .Ioi (max v 0)))
    (eventually_nhdsWithin_of_forall fun u l => h u (by grind) (c.mono (by grind)))
  obtain l | l := le_total v 0 <;> simpa [l, sqrt_eq_zero_of_nonpos] using this

theorem len_twist_le : len Y (twist m M) ≤ frk M * √v := c.limit fun _ p c => by simpa using c.len_twist_sub_le le_rfl p
theorem twist_len_le : len (twist m M) Y ≤ frk M * √v := c.limit fun _ p c => by simpa using c.twist_add_len_le le_rfl p

end Concentrated

theorem smul_within_target (g : I ≲ N ⊔ sub A) (y : Y ≲ M ⊔ sub B) (h : Apart (I.prod (N.prod (sub A))) (Y.prod (M.prod (sub B))) := by sites) :
    I • Y ≲ N • M ⊔ sub (B ⊔ A.pow ι) := (g.smul y).trans_le (by rw [sup_sub_smul_sup_sub]; exact inf_le_left)

theorem Concentrated.smul_target (d : Concentrated (N ⊔ sub A) (I ⊔ sub A) m' v') (c : Concentrated (M ⊔ sub B) (Y ⊔ sub B) m v)
    (h : Apart (I.prod (N.prod (sub A))) (Y.prod (M.prod (sub B))) := by sites) :
    Concentrated (N • M ⊔ sub (B ⊔ A.pow ι)) (I • Y ⊔ sub (B ⊔ A.pow ι)) (m' + m) (v' + v) := by
  have := c.comm
  have := d.comm
  refine c.of_conv d ⟨.sup (smul_within_target (by within) (by within)) le_sup_right.within, .sup (smul_within_target (by within) (by within)) le_sup_right.within⟩ ?_
  simp only [expLaw_sup_sub]; exact expLaw_smul_target

theorem Concentrated.mul_target (c : Concentrated (N ⊔ sub A) (I ⊔ sub A) m v) (d : Concentrated (N' ⊔ sub A') (J ⊔ sub A') m' v')
    (h : Apart (I.prod (N.prod (sub A))) (J.prod (N'.prod (sub A'))) := by sites) :
    Concentrated (N * N' ⊔ sub (A ⊔ A')) (I * J ⊔ sub (A ⊔ A')) (m + m') (v + v') := by
  simpa only [pow_unit, sup_comm A', mul_eq_smul] using c.smul_target d

section
variable {F : Finset β} {N I : β → K.Mod Unit} {A : β → K.Sub Unit} {H : ℝ}

theorem finsetProd_target (h : Spaced F fun a => (N a).prod (sub (A a)) := by spaced) :
    frk ((∏ a ∈ F, N a) ⊔ sub (F.sup A)) = ∏ a ∈ F, frk (N a ⊔ sub (A a)) :=
  Spaced.induction F h (by simp) fun a E n _ _ _ ih => by rw [Finset.prod_cons, Finset.prod_cons, Finset.sup_cons, fibreRank_mul_target, ih]

theorem expMean_finsetProd (n : ∀ a ∈ F, frk (N a) ≠ 0) (w : ∀ a ∈ F, N a ≋ I a) (h : Spaced F fun a => (N a).prod (I a) := by spaced) :
    expMean (∏ a ∈ F, N a) (∏ a ∈ F, I a) = ∑ a ∈ F, expMean (N a) (I a) :=
  Spaced.induction F h (by simp [expMean]) fun a E _ m e _ ih => by
    have := h.mono e
    rw [Finset.prod_cons, Finset.prod_cons, Finset.sum_cons, expMean_mul (n a m) ?_ (w a m)
      ⟨.finsetProd fun b k => (w b (e k)).1, .finsetProd fun b k => (w b (e k)).2⟩, ih]
    rw [fibreRank_finsetProd]; exact Finset.prod_ne_zero_iff.2 fun b k => n b (e k)

protected theorem Concentrated.finsetProd {m v : β → ℝ} (c : ∀ a ∈ F, Concentrated (N a ⊔ sub (A a)) (I a ⊔ sub (A a)) (m a) (v a))
    (h : Spaced F fun a => (I a).prod ((N a).prod (sub (A a))) := by spaced) :
    Concentrated ((∏ a ∈ F, N a) ⊔ sub (F.sup A)) ((∏ a ∈ F, I a) ⊔ sub (F.sup A)) (∑ a ∈ F, m a) (∑ a ∈ F, v a) :=
  Spaced.induction F h ⟨.refl _, by simp [expLaw_self]⟩ fun a E _ m _ _ ih => by
    simpa only [Finset.prod_cons, Finset.sum_cons, Finset.sup_cons] using (c a m).mul_target ih

theorem concentrated_finsetProd (l : ∀ a ∈ F, I a ≤ N a ⊔ sub (A a)) (l' : ∀ a ∈ F, twist H (N a) ≤ I a ⊔ sub (A a))
    (h : Spaced F fun a => (I a).prod ((N a).prod (sub (A a))) := by spaced) :
    Concentrated ((∏ a ∈ F, N a) ⊔ sub (F.sup A)) ((∏ a ∈ F, I a) ⊔ sub (F.sup A)) (∑ a ∈ F, expMean (N a ⊔ sub (A a)) (I a ⊔ sub (A a))) (#F * (H ^ 2 / 4)) := by
  simpa only [Finset.sum_const, nsmul_eq_mul, sub_zero] using
    Concentrated.finsetProd (fun a m => concentrated_of_le (a := 0) (b := H) (by simpa using l a m) (by simpa using l' a m)) h

end

theorem concentrated_power {S T : Set Site} {g : β → Equiv.Perm Site} {H : ℝ} (c : Copies S T g) (F : Finset β) (l : I ≤ N ⊔ sub A) (l' : twist H N ≤ I ⊔ sub A)
    (i : Lies T I := by sites) (n : Lies T N := by sites) (o : On T A := by sites) :
    Concentrated ((∏ a ∈ F, move (g a) N) ⊔ sub (F.sup fun a => perm (g a) A)) ((∏ a ∈ F, move (g a) I) ⊔ sub (F.sup fun a => perm (g a) A))
      (#F * expMean (N ⊔ sub A) (I ⊔ sub A)) (#F * (H ^ 2 / 4)) := by
  simp only [← nsmul_eq_mul, ← Finset.sum_const]
  exact .finsetProd fun a _ => by simpa using (concentrated_of_le (M := N ⊔ sub A) (Y := I ⊔ sub A) (a := 0) (b := H) (by simpa) (by simpa)).move (g a)

end RankTwoForms.ValuedField
