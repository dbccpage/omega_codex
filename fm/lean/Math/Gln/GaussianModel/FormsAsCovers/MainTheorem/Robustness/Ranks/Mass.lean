import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Ranks.LeastSubobject

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Ranks
open CategoryTheory Limits RamanujanBound RamanujanBound.Slicing Real
open RamanujanBound.Descent (cone toCone tri_cone ext_cone ext_comp)

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
  (σ : Stability D) {A Q Q₀ X Y Z O W : D} {θ a b : ℝ}

theorem cos_step : 1 / 2000 ≤ 1 - cos (1 / 20) := by
  have := (abs_le.1 (cos_bound (x := 1 / 20) (by norm_num [abs_le]))).2
  rw [abs_of_pos (by norm_num)] at this; linarith

theorem hi_ext (t : IsExt X Y Z) (a b : ℝ) (l : a + 1 / 20 ≤ b := by angles) : σ.mass (σ.hi b Y) ≤ 4000 * (σ.mass (σ.hi a X) + σ.mass (σ.hi a Z)) := by
  nlinarith only [σ.mass_hi_ext (w := 1 / 20) t ⟨by norm_num, by linarith [pi_gt_three]⟩ l, cos_step, σ.mass_nonneg (σ.hi b Y)]

theorem lo_ext (t : IsExt X Y Z) (a b : ℝ) (l : b + 1 / 20 ≤ a := by angles) : σ.mass (σ.lo b Y) ≤ 4000 * (σ.mass (σ.lo a X) + σ.mass (σ.lo a Z)) := by
  nlinarith only [σ.mass_lo_ext (w := 1 / 20) t ⟨by norm_num, by linarith [pi_gt_three]⟩ l, cos_step, σ.mass_nonneg (σ.lo b Y)]

theorem mass_le_mid (θ X) : letI m := σ.mass (σ.lo (θ - 7 / 5) X) + σ.mass (σ.hi (θ + 7 / 5) X)
    σ.mass X ≤ 50 * σ.rk θ X + m ∧ σ.mass X ≤ 50 * σ.proj θ X + 51 * m := by
  have := pi_gt_three
  have c := σ.cuts (θ + 7 / 5) X
  have d := σ.cuts_lo (a := θ - 7 / 5) (b := θ + 7 / 5) (by linarith) X
  have b := σ.between_slice (θ - 7 / 5) (θ + 7 / 5) X
  have k := σ.mass_mul_cos_le' b (by norm_num) (by linarith)
  grw [← one_sub_sq_div_two_le_cos] at k
  · have p Y := (abs_le.1 ((σ.abs_proj_le θ Y).trans (σ.norm_Z_le Y))).1
    constructor <;> linarith [σ.mass_cuts c, σ.mass_cuts d, σ.rk_eq_proj (θ := θ) b.mono, (σ.rk_hi_le θ (θ - 7 / 5) _).trans (σ.rk_lo_le θ (θ + 7 / 5) X),
      σ.proj_additive θ c.1, σ.proj_additive θ d.1, p (σ.lo (θ - 7 / 5) X), p (σ.hi (θ + 7 / 5) X)]
  · exact σ.mass_nonneg _

theorem mass_cones_le (narrow : σ.Between (-(1 / 5)) (1 / 5) Q₀) (band : Band σ Q) (t : IsExt A (Q₀ ⊞ Q) W) (w : σ.above (-(7 / 4)) W) (j : O ⟶ A) (p : A ⟶ Q₀) (q : A ⟶ Q)
    (first : σ.below (-(7 / 4)) (cone j)) (second : σ.below (-(7 / 4)) (cone (j ≫ q))) :
    σ.mass (cone p) + σ.mass (cone q) ≤ 5050 * (σ.proj 0 Q₀ - σ.proj 0 Q) + 10 ^ 12 * σ.mass (cone (j ≫ p)) := by
  have := pi_gt_three; have := pi_lt_d2
  have a := t.above₁ (narrow.1.mono.biprod band.1) w
  have k : σ.above (-(7 / 4)) ((cone p)⟦(-1 : ℤ)⟧) := (ext_cone p).inv.above₁ a narrow.1
  have x := ext_comp (rfl : j ≫ p = _); have y := ext_cone (j ≫ p); have z := ext_cone (j ≫ q)
  have e := σ.mass_nonneg (cone (j ≫ p))
  have h₁ : σ.mass (cone j) ≤ 50 * σ.mass (cone (j ≫ q)) + 4100 * σ.mass (cone (j ≫ p)) := by
    linarith [(mass_le_mid σ (-2) (cone j)).1, σ.mass_hi_eq_zero.2 (first.mono (θ := -2 + 7 / 5)), lo_ext σ x.inv (-(7 / 4)) (-2 - 7 / 5), σ.mass_lo_eq_zero.2 k,
      σ.mass_lo_le (-(7 / 4)) (cone (j ≫ p)), σ.rk_le₂ x.inv (-2), σ.rk_le₁ (ext_cone p).inv (-2), σ.rk_le₁ t (-2), σ.rk_biprod (-2) Q₀ Q, σ.rk_le₂ z (-2), σ.rk_le₁ y (-2),
      σ.rk_of_above (θ := -2) narrow.1, σ.rk_of_above (θ := -2 - π) narrow.1, σ.rk_of_above (θ := -2 - π) w, σ.rk_le_mass (-2) (cone (j ≫ p)),
      σ.rk_le_mass (-2 - π) (cone (j ≫ p)), σ.rk_le_mass (-2) (cone (j ≫ q))]
  have h₂ : σ.mass (σ.lo (0 - π - 7 / 5) (cone (j ≫ q))) ≤ 4000 ^ 2 * σ.mass (cone (j ≫ p)) := by
    linarith [lo_ext σ z.rot (-π - 1) (0 - π - 7 / 5), lo_ext σ y.rot.rot (-π - 1 / 2) (-π - 1), σ.mass_lo_eq_zero.2 (band.1.mono (θ := -π - 1)),
      σ.mass_lo_eq_zero.2 (narrow.1.shift 1 (θ := -π - 1 / 2)), σ.mass_lo_le (-π - 1 / 2) (cone (j ≫ p))]
  linarith [(mass_le_mid σ (0 - π) (cone (j ≫ q))).2, σ.mass_hi_eq_zero.2 (second.mono (θ := 0 - π + 7 / 5)), σ.proj_sub_pi (θ := 0) (E := cone (j ≫ q)),
    σ.proj_additive 0 y, σ.proj_additive 0 z, (abs_le.1 ((σ.abs_proj_le 0 _).trans (σ.norm_Z_le (cone (j ≫ p))))).1, σ.isNorm.le₃ x, σ.isNorm.le₃ (ext_comp (rfl : j ≫ q = _))]

end FormsAsCovers.Summit.Robustness.Ranks
