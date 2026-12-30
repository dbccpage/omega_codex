import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FirstSlices.LeadingTerms
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Analysis.SpecialFunctions.Choose

noncomputable section

namespace FormsAsCovers.Summit.Products.First

open QuaternionForms Finset Filter Topology
open scoped ENNReal

theorem card_monomials₂ (e m : ℕ) : #(mons e m) = (m + e).choose e := by
  have := card_finsuppAntidiag_nat_eq_choose (s := (univ : Finset (Fin (e + 1)))) m
  rw [finsuppAntidiag, card_map, card_attach, piAntidiag_univ_fin_eq_antidiagonalTuple] at this
  rw [mons, this, ← Nat.choose_symm_add]; congr 1; simp; omega

theorem tendsto_card_monomials_div_pow (e j : ℕ) : Tendsto (fun n : ℕ => (#(mons e (n - j)) : ℝ) / n ^ e) atTop (𝓝 (1 / e.factorial)) := by
  have t : Tendsto (fun n : ℕ => n - j + e) atTop atTop := (tendsto_add_atTop_nat e).comp (tendsto_sub_atTop_nat j)
  simp only [card_monomials₂]
  refine (((isEquivalent_choose e).comp_tendsto t).div (.refl (u := fun n : ℕ => (n : ℝ) ^ e))).symm.tendsto_nhds ?_
  have := (((tendsto_const_div_atTop_nhds_zero_nat ((e : ℝ) - j)).const_add 1).pow e).div_const e.factorial
  rw [add_zero, one_pow] at this
  refine this.congr' ((eventually_gt_atTop j).mono fun n l => ?_)
  have p : (0 : ℝ) < n := mod_cast l.pos
  simp only [Pi.div_apply, Function.comp, Nat.cast_add, Nat.cast_sub l.le]
  rw [div_right_comm, ← div_pow]; congr 2; field_simp; ring

variable {ε : ℝ}

theorem exists_rank (e k : ℕ) (pos : 0 < ε) : ∃ n₁, ∀ T, ∀ᶠ top : ℕ in atTop, ∀ ⦃R : Type⦄ [Ring R] ⦃G : Gauge R⦄ ⦃V : Graded R e⦄ ⦃N⦄, V.Keeps N →
    (∀ {n} (X Y : Submodule R (V.obj n)), G X Y ≠ ∞) → ∀ Y : Submodule R (V.obj k), ∃ u ≥ (0 : ℝ),
      (∀ ⦃m n A⦄, n ≤ T → k + m = n → A ⊆ mons e m → #A * u ≤ (G (V.span A n Y) (N n)).toReal) ∧
      ∀ n ≥ n₁, ((G (V.gen top Y) (N top)).toReal / top ^ e - ε * (G Y (N k)).toReal) * (n : ℕ) ^ e ≤ #(mons e (n - k)) * u := by
  have t j := Metric.tendsto_nhds.1 (tendsto_card_monomials_div_pow e j) (ε / 3) (by positivity)
  obtain ⟨n₁, H⟩ := eventually_atTop.1 ((t k).and (eventually_gt_atTop 0))
  refine ⟨n₁, fun T => ?_⟩
  filter_upwards [t k, t (k + (e + 1) * T), eventually_ge_atTop (k + (e + 1) * T)] with top b b' far R _ G V N keeps fin Y
  obtain ⟨u, l, early, late⟩ := keeps.exists_lead G Y T
  have f := fin Y (N k)
  have g := ne_top_of_le_ne_top f l
  refine ⟨u.toReal, by positivity, fun _ _ _ x y z => by simpa using ENNReal.toReal_mono (fin _ _) (early (by omega) y z), fun n big => ?_⟩
  obtain ⟨a, q⟩ := H n big
  replace l := ENNReal.toReal_mono f l
  have := ENNReal.toReal_mono (by finiteness) (late (m := top - (k + (e + 1) * T)) (n := top) (by omega))
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), show top - (k + (e + 1) * T) + (e + 1) * T = top - k by omega] at this
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast] at this
  rw [Nat.cast_sub (by simp only [card_monomials₂]; exact Nat.choose_le_choose _ (by omega))] at this
  replace this := div_le_div_of_nonneg_right this (show (0 : ℝ) ≤ top ^ e by positivity)
  rw [add_div, mul_div_right_comm, mul_div_right_comm, sub_div] at this
  rw [← le_div_iff₀ (by positivity), mul_div_right_comm]
  linarith [mul_le_mul_of_nonneg_right (abs_lt.1 b').1.le (sub_nonneg.2 l), mul_le_mul_of_nonneg_right (abs_lt.1 b).2.le (u.toReal_nonneg.trans l),
    mul_le_mul_of_nonneg_right (abs_lt.1 a).1.le u.toReal_nonneg, mul_nonneg pos.le (u.toReal_nonneg.trans l)]

end FormsAsCovers.Summit.Products.First
