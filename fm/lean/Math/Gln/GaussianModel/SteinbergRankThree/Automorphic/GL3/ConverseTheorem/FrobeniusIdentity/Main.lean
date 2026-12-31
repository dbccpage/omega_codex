import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.FrobeniusIdentity.Characters

namespace AutomorphicGLn.Converse
open Filter Frobenius

theorem frobenius_stable {g : ℝ → ℂ} {K : ℕ} {C B ε : ℝ} (hK : 0 < K) (meas : Measurable g)
    (growth : g =O[atTop] fun x => Real.exp (C * x))
    (bounded : ∀ᶠ x in atTop, ∀ y : Fin K → ℝ, (∀ i, y i ∈ Set.Icc x (2 * x)) → ‖Fr g .univ y‖ ≤ B) (hε : 0 < ε) :
    ∃ l : Multiset ℂ, (fun x : ℝ => g x - (l.map fun s => Complex.exp (-s * x)).sum) =O[atTop] fun x => Real.exp (ε * x) := by
  obtain ⟨c, hc, growth⟩ := growth.exists_pos
  obtain ⟨x₀, h₀⟩ := eventually_atTop.1 (growth.bound.and (eventually_ge_atTop 0))
  let f := (Set.Ici x₀).indicator g
  have eq {x} (h : x₀ ≤ x) : f x = g x := Set.indicator_of_mem (Set.mem_Ici.2 h) g
  have stable : IsStable K f := fun R => ⟨B, by
    filter_upwards [(tendsto_atTop_add_const_right _ (-R) tendsto_id).eventually
      (bounded.and ((eventually_ge_atTop x₀).and (eventually_ge_atTop (2 * R))))] with l ⟨b, h, h'⟩ x hx
    simp only [id, abs_le] at b h h' hx
    have le (i) : x₀ ≤ x i := by linarith [hx i]
    rw [Fr_congr (g' := g) (x' := x) fun s _ ⟨i, hi⟩ => eq ((le i).trans (Finset.single_le_sum (fun j _ => (h₀ _ (le j)).2) hi))]
    exact b x fun i => ⟨by linarith [hx i], by linarith [hx i]⟩⟩
  have loc (ρ : ℝ) (hρ : 1 < ρ) : f ∈ early ρ := mem_early.2 fun l => ⟨c * Real.exp (|C| * l), fun x => by
    have := one_pos.trans hρ
    simp only [trunc_apply, f, Set.indicator_apply]
    split_ifs with lt ge
    · obtain ⟨b, pos⟩ := h₀ x ge
      grw [b, ← Real.one_le_rpow hρ.le pos, ← lt.le, ← le_abs_self C]; simp
    all_goals rw [norm_zero]; positivity⟩
  obtain ⟨ρ, hρ, l, c, b⟩ := stable.exponentials hK loc (meas.indicator measurableSet_Ici) (Real.one_lt_exp_iff.2 hε)
  refine ⟨l, .of_bound c (eventually_atTop.2 ⟨x₀, fun x hx => ?_⟩)⟩
  rw [← eq hx, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_mul]
  exact (b x).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (one_pos.trans hρ.1).le hρ.2.le (h₀ x hx).2) b.nonneg)

end AutomorphicGLn.Converse
