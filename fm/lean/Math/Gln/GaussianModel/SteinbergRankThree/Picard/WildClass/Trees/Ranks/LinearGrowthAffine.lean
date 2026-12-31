import Gln.GaussianModel.SteinbergRankThree.Lamination.ExactSequences.RegularModules.PolynomialFunctions

namespace SteinbergRankThree.Lam

open Filter Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {o w : ι → ℝ} {E : (ι → ℝ) → ℝ} {A : ℝ}

omit [Fintype ι] in
theorem le_add_single {v : ℝ} (p : 0 ≤ v) (w : ι → ℝ) (b) : w ≤ w + Pi.single b v := le_add_of_nonneg_right (Pi.single_nonneg.2 p)

theorem orthant_induction {p : (ι → ℝ) → Prop} (large : ∀ᶠ w in atTop, p w)
    (step : ∀ w, (∀ b, o b < w b) → ∀ b, (∀ᶠ v in atTop, p (w + Pi.single b v)) → p w) (l : ∀ b, o b < w b) : p w := by
  obtain ⟨u, h⟩ := eventually_atTop.1 large
  suffices ∀ S : Finset ι, (∀ b ∉ S, u b ≤ w b) → p w from this univ (by simp)
  intro S k
  induction S using Finset.induction generalizing w with
  | empty => exact h w (k · (by simp))
  | insert b S _ ih =>
    refine step w l b ?_
    filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop (u b - w b)] with v p q
    exact ih (fun c => (l c).trans_le (le_add_single p w b c)) fun c n => by have := k c; simp only [Pi.add_apply, Pi.single_apply]; grind

theorem abs_slope_le {a c B : ℝ} (h : ∀ v ≥ 0, |c + a * v| ≤ B + A * v) : |a| ≤ A := not_lt.1 fun l => by
  obtain ⟨v, p, k⟩ := ((eventually_ge_atTop 0).and ((tendsto_id.const_mul_atTop (sub_pos.2 l)).eventually_gt_atTop (B + |c|))).exists
  have := abs_sub (c + a * v) c
  rw [add_sub_cancel_left, abs_mul, abs_of_nonneg p] at this
  rw [id] at k; linarith [h v p]

theorem PolyOn.exists_slope {n f B} (h : PolyOn n (Set.Ici 0) f) (l : ∀ v ≥ 0, |f v| ≤ B + A * v) : ∃ a, |a| ≤ A ∧ ∀ v ≥ 0, f v = f 0 + a * v := by
  obtain ⟨p, d, e⟩ := h.of_le (Ici_mem_atTop 0) (C := A + 1) (d := 1)
    (((eventually_ge_atTop 0).and (eventually_ge_atTop B)).frequently.mono fun v k => by linarith [l v k.1, k.2])
  have k (v) (o : v ≥ 0) : f v = f 0 + p.coeff 1 * v := by
    rw [e v o, e 0 Set.self_mem_Ici, Polynomial.eq_X_add_C_of_degree_le_one (Order.le_of_lt_succ d)]; simp [add_comm]
  exact ⟨_, abs_slope_le fun v o => k v o ▸ l v o, k⟩

theorem exists_affine (h : ∀ w : ι → ℝ, (∀ b, o b < w b) → ∀ b, ∃ n, PolyOn n (Set.Ici 0) fun v => E (w + Pi.single b v))
    (l : ∀ᶠ w in atTop, |E w| ≤ A * ∑ b, w b) : ∃ (a : ι → ℝ) (c : ℝ), (∀ b, |a b| ≤ A) ∧ ∀ w, (∀ b, o b < w b) → E w = ∑ b, a b * w b + c := by
  obtain ⟨u, l⟩ := eventually_atTop.1 (l.and (eventually_ge_atTop (o + 1)))
  have up {w v} (m : u ≤ w) (p : 0 ≤ v) (b) := m.trans (le_add_single p w b)
  choose! a le e using fun w (m : u ≤ w) b => (h w (fun b => (lt_add_one _).trans_le ((l w m).2 b)) b).choose_spec.exists_slope (A := A)
    (B := A * ∑ b, w b) fun v p => by simpa [sum_add_distrib, mul_add] using (l _ (up m p b)).1
  simp only [Pi.single_zero, add_zero] at e
  have same {w v} (m : u ≤ w) (p : 0 ≤ v) (c) : a (w + Pi.single c v) = a w := funext fun b => sub_eq_zero.1 <| abs_nonpos_iff.1 <|
    abs_slope_le (c := a w c * v) (B := A * v) fun t q => by
      have := e _ (up m p c) b t q
      rw [add_right_comm, e _ (up m q b) c v p, e w m b t q, e w m c v p] at this
      grw [zero_mul, add_zero, ← le _ (up m q b) c, ← abs_of_nonneg p, ← abs_mul, abs_of_nonneg p]
      exact (congrArg _ (by linarith)).le
  refine ⟨a u, E u - ∑ b, a u b * u b, le u le_rfl, fun w => orthant_induction (p := fun w => E w = ∑ b, a u b * w b + _) ?_ fun w m b k => ?_⟩
  · filter_upwards [eventually_ge_atTop u] with w m
    have (S : Finset ι) : letI x := u + ∑ b ∈ S, Pi.single b (w b - u b); u ≤ x ∧ a x = a u ∧ E x = E u + ∑ b ∈ S, a u b * (w b - u b) := by
      induction S using Finset.induction with
      | empty => simp
      | insert b S n ih =>
        have p := sub_nonneg.2 (m b)
        rw [sum_insert n, sum_insert n, add_comm (Pi.single b _ : ι → ℝ), ← add_assoc, same ih.1 p, e _ ih.1 b _ p, ih.2.1, ih.2.2]
        exact ⟨up ih.1 p b, rfl, by ring⟩
    have := (this univ).2.2
    simp only [show ∑ b, Pi.single b (w b - u b) = w - u from univ_sum_single _, add_sub_cancel, mul_sub, sum_sub_distrib] at this; linarith
  · have q (c d : ℝ) : PolyOn 2 (Set.Ici 0) (c * · + d) := ⟨_, Polynomial.degree_linear_lt (a := c) (b := d), by simp⟩
    simpa using (h w m b).choose_spec.eqOn (q (a u b) (∑ b, a u b * w b + (E u - ∑ b, a u b * u b))) (Ici_mem_atTop 0)
      (k.frequently.mono fun v e => e.trans (by simp [mul_add, sum_add_distrib, Pi.single_apply]; ring)) Set.self_mem_Ici

end SteinbergRankThree.Lam
