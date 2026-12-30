import Gln.GaussianModel.Foundations.Motives.Readings.Values.FiniteSampleSpaces

noncomputable section
namespace GaussianFoundations.Motives.Readings.Values
open Function Finset Filter Topology
open scoped BigOperators
variable {Ω α β : Type} [Fintype Ω] [Nonempty Ω] [Finite α] {ℓ : ℕ} {η δ : ℝ}

theorem large_numbers (h : Ω → ℝ) (pos : 0 < η) : Tendsto (fun m => pr fun x : Fin m → Ω => (𝔼 a, h a + η) * m < ∑ i, h (x i)) atTop (𝓝 0) := by
  obtain ⟨g, zero, e⟩ : ∃ g : Ω → ℝ, 𝔼 a, g a = 0 ∧ ∀ a, g a = h a - 𝔼 a, h a := ⟨_, by simp [expect_sub_distrib], fun _ => rfl⟩
  have var m c : 𝔼 x : Fin m → Ω, (c + ∑ i, g (x i)) ^ 2 = c ^ 2 + m * 𝔼 a, g a ^ 2 := by
    induction m generalizing c with
    | zero => simp
    | succ m ih =>
      rw [← Fintype.expect_equiv (Fin.consEquiv fun _ => Ω) (fun x => (c + g x.1 + ∑ i, g (x.2 i)) ^ 2) _ (by simp [Fin.sum_univ_succ, add_assoc]),
        ← univ_product_univ, expect_product]
      simp only [ih]; simp [add_sq, expect_add_distrib, ← mul_expect, zero]; ring
  refine squeeze_zero' (.of_forall fun _ => prob_nonneg₇ _) ?_ (tendsto_const_div_atTop_nhds_zero_nat ((𝔼 a, g a ^ 2) / η ^ 2))
  filter_upwards [eventually_gt_atTop 0] with m p
  rw [prob_eq_expect₃, show (𝔼 a, g a ^ 2) / η ^ 2 / m = (0 ^ 2 + m * 𝔼 a, g a ^ 2) / (η * m) ^ 2 by simp [field], ← var, expect_div]
  gcongr; split_ifs with l
  · rw [one_le_div (by positivity)]; gcongr; simp [e]; linarith
  · positivity

theorem exists_above [Finite β] (f : Ω → α) {u : Ω → β} (hu : Uniform u) (pos : 0 < η) : ∃ (r : Ω → β) (ψ : β → α), Uniform r ∧
    pr (fun x => f x ≠ ψ (r x)) ≤ pr (fun x => pr (f · = f x) < η) + (η * Nat.card β)⁻¹ := by
  have := Fintype.ofFinite α; have := Fintype.ofFinite β
  have : Nonempty β := .map u ‹_›
  have big : (0 : ℝ) < Nat.card β := mod_cast Nat.card_pos
  have total : ∑ a, pr (f · = a) = 1 := by simpa using sum_prob_fiber f fun _ => True
  obtain ⟨i⟩ := Embedding.nonempty_of_card_le (α := Σ a, Fin ⌊pr (f · = a) * Nat.card β⌋₊) (β := β) <| by
    simp only [Fintype.card_sigma, Fintype.card_fin, ← Nat.cast_le (α := ℝ), Nat.cast_sum]
    exact (sum_le_sum fun a _ => Nat.floor_le (mul_nonneg (prob_nonneg₇ _) big.le)).trans (by simp [← sum_mul, total])
  let ψ := extend i (·.1) fun _ => f (Classical.arbitrary Ω)
  have large a : pr (f · = a) ≤ pr (ψ · = a) + (Nat.card β : ℝ)⁻¹ := by
    rw [pr.eq_1 (ψ · = a), ← one_div, ← add_div, le_div_iff₀ big]; refine (Nat.lt_floor_add_one _).le.trans ?_; gcongr
    exact (Nat.card_fin _).ge.trans (Nat.card_le_card_of_injective (fun k => ⟨i ⟨a, k⟩, i.injective.extend_apply ..⟩) (by simp [Injective]))
  obtain ⟨e, h⟩ := exists_coupling rfl f fun x => ψ (u x)
  have v := hu.comp (.equiv e)
  refine ⟨_, ψ, v, (prob_le_add₄ (q := fun x => pr (f · = f x) < η) (r := fun x => η ≤ pr (f · = f x) ∧ f x ≠ ψ (u (e x)))
    fun x n => (lt_or_ge ..).imp_right (⟨·, n⟩)).trans (add_le_add le_rfl ?_)⟩
  rw [← sum_prob_fiber f, ← one_div, ← total, sum_div]; gcongr with a
  by_cases l : η ≤ pr (f · = a) ∧ pr (fun x => ψ (u x) = a) < pr (f · = a)
  · have s := prob_and_add_prob_and_not (f · = a) fun x => ψ (u (e x)) = a
    rw [prob_congr₈ fun x => and_iff_right_of_imp ((h a x).2 l.2.le), v (ψ · = a)] at s
    grw [← l.1, div_mul_cancel_left₀ pos.ne']
    exact (prob_mono₈ (q := fun x => f x = a ∧ ¬ψ (u (e x)) = a) fun x k => ⟨k.2, fun e => k.1.2 (k.2.trans e.symm)⟩).trans (by linarith [large a])
  · refine ((prob_mono₈ ?_).trans_eq prob_false₂).trans (div_nonneg (prob_nonneg₇ _) (by positivity))
    rintro x ⟨k, rfl⟩; exact l ⟨k.1, not_le.1 fun l => k.2 ((h _ x).1 l rfl).symm⟩

def entropy (ℓ : ℕ) (f : Ω → α) : ℝ := 𝔼 x, -Real.logb ℓ (pr (f · = f x))

omit [Finite α] in
theorem entropy_nonneg (two : 1 < ℓ) (f : Ω → α) : 0 ≤ entropy ℓ f :=
  expect_nonneg fun _ _ => neg_nonneg.2 (Real.logb_nonpos (mod_cast two) (prob_nonneg₇ _) ((prob_mono₈ fun _ _ => trivial).trans_eq prob_true₃))

theorem above (two : 1 < ℓ) {w} (c : Nat.card Ω = ℓ ^ w) (f : Ω → α) (pos : 0 < η) (p : 0 < δ) : ∀ᶠ m : ℕ in atTop,
    ∃ (b : ℕ) (r : (Fin m → Ω) → Fin b → Fin ℓ) (ψ : _ → Fin m → α), b ≤ (entropy ℓ f + η) * m ∧ Uniform r ∧
      pr (fun x => (fun i => f (x i)) ≠ ψ (r x)) ≤ δ := by
  have : NeZero ℓ := ⟨by lia⟩
  have real : (1 : ℝ) < ℓ := mod_cast two
  obtain ⟨j, small⟩ := exists_pow_lt_of_lt_one (half_pos p) (inv_lt_one_of_one_lt₀ real)
  filter_upwards [(large_numbers (fun x => -Real.logb ℓ (pr (f · = f x))) (half_pos pos)).eventually_le_const (half_pos p),
    (tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos pos)).eventually_ge_atTop (j + 1)] with m rare big
  rw [← entropy] at rare; set t := (entropy ℓ f + η / 2) * m
  have le : (⌈t⌉₊ + j : ℕ) ≤ (entropy ℓ f + η) * m := by
    have := entropy_nonneg two f; push_cast; unfold t; linarith [Nat.ceil_lt_add_one (a := (entropy ℓ f + η / 2) * m) (by positivity)]
  have size : Nat.card (Fin m → Ω) = ℓ ^ (w * m) := by rw [Nat.card_fun, c, Nat.card_fin, pow_mul]
  obtain l | l := le_total (w * m) (⌈t⌉₊ + j)
  · obtain ⟨e⟩ := (Finite.card_eq (β := Fin (w * m) → Fin ℓ)).1 (size.trans (by simp))
    exact ⟨_, e, fun y i => f (e.symm y i), (Nat.cast_le.2 l).trans le, .equiv e, by simp [p.le]⟩
  obtain ⟨k, l⟩ := exists_add_of_le l
  obtain ⟨e⟩ := (Finite.card_eq (β := (Fin (⌈t⌉₊ + j) → Fin ℓ) × (Fin k → Fin ℓ))).1 (size.trans (by simp [l, pow_add]))
  obtain ⟨r, ψ, u, h⟩ := exists_above (η := ℓ ^ (-t)) (fun (x : Fin m → Ω) i => f (x i)) (Uniform.fst.comp (.equiv e)) (by positivity)
  refine ⟨_, r, ψ, le, u, h.trans ((add_le_add ((prob_mono₈ fun x l => ?_).trans rare) (small.le.trans' ?_)).trans_eq (add_halves δ))⟩
  · rw [← Real.logb_lt_iff_lt_rpow real (prob_pos₅ (x := x) (by rfl))] at l; simp only [funext_iff] at l
    rwa [prob_pi₃ fun i y => f y = f (x i), Real.logb_prod _ _ fun i _ => (prob_pos₅ (p := (f · = f (x i))) rfl).ne', lt_neg, ← sum_neg_distrib] at l
  · rw [inv_pow]; gcongr
    simp only [Nat.card_fun, Nat.card_fin, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_add (one_pos.trans real)]
    exact Real.rpow_le_rpow_of_exponent_le real.le (by push_cast; linarith [Nat.le_ceil t])

end GaussianFoundations.Motives.Readings.Values
