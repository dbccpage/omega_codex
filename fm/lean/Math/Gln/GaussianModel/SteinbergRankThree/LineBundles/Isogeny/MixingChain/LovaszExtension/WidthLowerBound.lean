import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.MixingChain.LovaszExtension.SudakovFernique
noncomputable section
namespace SteinbergRankThree.Isogeny.GaussianMixingBounds.Questions
open MeasureTheory ProbabilityTheory Finset Function
open Maass.HardSubspace₂.Permutations (gauss meanPos meanPos_pos)
variable {A : Type} {b : ℕ} {ω : A → Matrix (Fin b) (Fin b) ℤ}

theorem exists_walshMatrix (p : 0 < b) : ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (χ : J → Fin b → ℝ), Fintype.card J ≤ 2 * b ∧ (∀ j k, χ j k ^ 2 = 1) ∧
    ∀ v : Fin b → ℝ, ∑ j, (∑ k, χ j k * v k) ^ 2 = Fintype.card J * ∑ k, v k ^ 2 := by
  obtain ⟨n, l, u⟩ : ∃ n, b ≤ 2 ^ n ∧ 2 ^ n ≤ 2 * b := ⟨b.log2 + 1, Nat.lt_log2_self.le, by have := Nat.log2_self_le p.ne'; omega⟩
  obtain ⟨e⟩ : Nonempty (Fin b ↪ (Fin n → Bool)) := Embedding.nonempty_of_card_le (by simpa)
  let s (x y : Bool) : ℝ := if x ∧ y then -1 else 1
  refine ⟨Fin n → Bool, inferInstance, inferInstance, fun j k => ∏ l, s (j l) (e k l), by simpa, by simp [← prod_pow, s], fun v => ?_⟩
  have (k k' : Fin b) : ∑ j : Fin n → Bool, (∏ l, s (j l) (e k l)) * ∏ l, s (j l) (e k' l) = if k = k' then 2 ^ n else 0 := by
    have (y z : Bool) : ∑ x, s x y * s x z = if y = z then 2 else 0 := by cases y <;> cases z <;> norm_num [s]
    simp only [← prod_mul_distrib, ← Fintype.prod_sum fun l x => s x (e k l) * s x (e k' l), this]
    simp [Fintype.prod_ite_zero, ← funext_iff]
  simp only [sq, sum_mul_sum, sum_comm (γ := Fin n → Bool) (α := Fin b), mul_mul_mul_comm _ (v _), ← sum_mul, this]; simp [mul_sum]

theorem fubini {f : (Fin b ⊕ Fin b → ℝ) → ℝ} (m : Modest f) : Integrable (fun y => ∫ x, f (Sum.elim x y) ∂gauss _) (gauss _) ∧
    ∫ y, ∫ x, f (Sum.elim x y) ∂gauss _ ∂gauss _ = ∫ s, f s ∂gauss _ := by
  have p := measurePreserving_sumPiEquivProdPi_symm fun _ : Fin b ⊕ Fin b => gaussianReal 0 1
  have i := p.integrable_comp_of_integrable m.integrable
  exact ⟨i.integral_prod_right, (integral_prod_symm _ i).symm.trans (p.integral_comp' f)⟩

theorem le_increments (h : IsCode ω) (p : 0 < b) {a a'} (n : a ≠ a') {δ : ℝ} (d : 0 < δ) (y : Fin b → ℝ) :
    δ ^ 2 * (1 / 16 - (∑ k, (Set.Icc (-δ) δ).indicator 1 (y k)) / b) ≤ ∑ i, ∑ k, (ω a i k * y k / b - ω a' i k * y k / b) ^ 2 := by
  have f : (b : ℝ) ^ 2 / 16 ≤ ∑ p : Fin b × Fin b, if ω a p.1 p.2 ≠ ω a' p.1 p.2 then 1 else 0 := by
    rw [sum_boole, div_le_iff₀' (by simp)]; exact mod_cast h.far n
  have l i k : δ ^ 2 * ((if ω a i k ≠ ω a' i k then 1 else 0) - (Set.Icc (-δ) δ).indicator 1 (y k)) ≤ (ω a i k * y k - ω a' i k * y k) ^ 2 := by
    simp only [Set.indicator_apply, Pi.one_apply]; split_ifs with u v
    pick_goal 2
    · have : (1 : ℝ) ≤ (ω a i k - ω a' i k) ^ 2 := mod_cast sq_pos_of_ne_zero (sub_ne_zero.2 u)
      rw [← sub_mul, mul_pow]; grw [← this]; rw [Set.mem_Icc, ← abs_le] at v; nlinarith [sq_abs (y k)]
    all_goals exact le_trans (by linarith [sq_nonneg δ]) (sq_nonneg _)
  simp only [← sub_div, div_pow, ← sum_div]; grw [← l]; rw [Fintype.sum_prod_type] at f
  simp only [← mul_sum, sum_sub_distrib]; grw [← f]; simp only [sum_const, card_fin, nsmul_eq_mul]; exact le_of_eq (by field)

theorem exists_width_le_integral_lovasz : ∃ c > (0 : ℝ), ∀ {A : Type} [Fintype A] {b : ℕ} {ω : A → Matrix (Fin b) (Fin b) ℤ} {w : Set A → ℝ}, 0 < b → IsCode ω → IsWidth w →
    ∀ S, c * w S ≤ √b * ∫ s, lovasz w (charge ω s) ∂gauss (Fin b ⊕ Fin b) := by
  have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  obtain ⟨δ, small, (d : 0 < δ)⟩ := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (tendsto_measure_Icc (gaussianReal 0 1) 0)).eventually_le_const
    (u := 1 / 32) (by simp) |>.filter_mono (nhdsWithin_le_nhds (s := .Ioi 0)) |>.and self_mem_nhdsWithin |>.exists
  have := meanPos_pos
  refine ⟨meanPos * δ / 256, by positivity, fun {A _ b ω w} p code h S => ?_⟩
  obtain ⟨J, _, _, χ, size, sign, orth⟩ := exists_walshMatrix p
  have := modest_lovasz h.empty h.whole
  let f (j : J) (s : Fin b ⊕ Fin b → ℝ) := lovasz w (charge ω fun k => Sum.elim (fun _ => 1) (χ j) k * s k)
  have m j : Modest (f j) := by fun_prop
  let u (y : Fin b → ℝ) : ℝ := 1 / 16 - (∑ k, (Set.Icc (-δ) δ).indicator 1 (y k)) / b
  have l y : w S * meanPos * (√(Fintype.card J) * δ * u y) ≤ 4 * ∑ j, ∫ x, f j (Sum.elim x y) ∂gauss _ := by
    let Y j a i := ∑ k, χ j k * (ω a i k * y k / b)
    refine (h.sudakov_minoration_width (fun a (k : J × Fin b) => Y k.1 a k.2) (fun q a a' n => ?_) S).trans (mul_le_mul_of_nonneg_left ?_ (by simp))
    · have q : 0 < u y := pos_of_mul_pos_right q (by positivity)
      have : u y ≤ 1 / 16 := sub_le_self _ (by simp only [Set.indicator_apply, Pi.one_apply]; positivity)
      have : u y ^ 2 ≤ u y := by nlinarith
      simp only [Fintype.sum_prod_type_right, Y, ← sum_sub_distrib, ← mul_sub, orth, ← mul_sum]
      rw [mul_pow, mul_pow, Real.sq_sqrt (by simp), mul_assoc]; grw [this, ← le_increments code p n d]
    have e j x : f j (Sum.elim x y) = lovasz w (Y j · ⬝ᵥ x) := congrArg (lovasz w) <| funext fun a => by
      simp only [charge, dotProduct, Y, sum_mul, sum_div]; congr! 2; simp; ring
    simp only [e, ← fun j : J => integral_restrict (Prod.mk_right_injective j) (f := fun x => lovasz w (Y j · ⬝ᵥ x)) (by fun_prop)]
    rw [← integral_finsetSum _ fun _ _ => by modest]
    exact mean_le fun x => by simp only [dotProduct, Fintype.sum_prod_type]; exact h.lovasz_sum_le _
  have s : Measurable ((Set.Icc (-δ) δ).indicator (1 : ℝ → ℝ)) := measurable_const.indicator measurableSet_Icc
  have : Modest ((Set.Icc (-δ) δ).indicator (1 : ℝ → ℝ)) := (Modest.const (1 : ℝ)).of_le s fun _ => norm_indicator_le_norm_self ..
  have t : 1 / 32 ≤ ∫ y, u y ∂gauss _ := by
    rw [integral_sub (by modest) (by modest), integral_div (b : ℝ), integral_finsetSum _ fun _ _ => by modest]
    simp only [integral_comp_eval (μ := fun _ : Fin b => gaussianReal 0 1) s.aestronglyMeasurable]
    simp [p.ne', Measure.real] at small ⊢; linarith
  have l := integral_mono (μ := gauss _) (by modest) ((integrable_finsetSum _ fun j _ => (fubini (m j)).1).const_mul _) l
  rw [integral_const_mul 4, integral_finsetSum _ fun j _ => (fubini (m j)).1] at l
  simp only [integral_const_mul, fun j => (fubini (m j)).2.trans (integral_signs _ (by simp only [Sum.forall, Sum.elim_inr, sign]; simp) fun s => lovasz w (charge ω s)),
    sum_const, card_univ, nsmul_eq_mul] at l
  have := h.nonneg S
  have : 0 ≤ ∫ s, lovasz w (charge ω s) ∂gauss _ := integral_nonneg fun _ => h.lovasz_nonneg _
  have r : (Fintype.card J : ℝ) ≤ √(Fintype.card J) * (2 * √b) := by
    nth_rw 1 [← Real.mul_self_sqrt (Fintype.card J).cast_nonneg]; gcongr _ * ?_
    rify at size; rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt b.cast_nonneg]; linarith
  grw [← t] at l; nth_grw 2 [r] at l
  exact le_of_mul_le_mul_left (a := √(Fintype.card J)) (by linarith) (by positivity)
