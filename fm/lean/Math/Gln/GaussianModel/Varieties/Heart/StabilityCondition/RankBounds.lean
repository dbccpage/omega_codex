import Gln.GaussianModel.Cohomology.GenericBundles.ThreeHearts
import Gln.GaussianModel.Cohomology.GenericBundles.Ranks
import Mathlib.Analysis.Real.Pi.Bounds

namespace GaussianVarieties.Heart
open CategoryTheory Limits Real RamanujanBound RamanujanBound.Slicing RamanujanBound.Stability FormsAsCovers.Hall.Angles GaussianCohomology.Angles MeasureTheory
variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [IsTriangulated D] {σ : Stability D} {A B E : D} {a b c θ φ : ℝ}

theorem arch_bounds (t : ℝ) : (0 ≤ arch t ∧ 0.63 * (π / 2 - |t|) ≤ arch t) ∧ (arch t = 0 ∨ arch t ≤ π / 2 - |t|) := by
  rcases le_total |t| (π / 2) with l | l
  · refine and_assoc.2 ⟨arch_nonneg t, ?_⟩
    rw [arch_of_le l, ← cos_abs, ← sin_pi_div_two_sub]
    refine ⟨le_trans ?_ (mul_le_sin (by linarith) (by simp)), .inr (sin_le (by linarith))⟩
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀ pi_pos).2 (by linarith [pi_lt_d2])) (by linarith)
  · rw [arch_of_ge l]; exact ⟨⟨le_rfl, by linarith⟩, .inl rfl⟩

macro "arches" s:term:max t:term:max : tactic => `(tactic| (
  obtain ⟨⟨_, _⟩, _ | _⟩ := arch_bounds $s <;> obtain ⟨⟨_, _⟩, _ | _⟩ := arch_bounds $t <;>
    obtain ⟨_, _⟩ | ⟨_, _⟩ := abs_cases ($s : ℝ) <;> obtain ⟨_, _⟩ | ⟨_, _⟩ := abs_cases ($t : ℝ) <;> linarith [pi_gt_d2, pi_lt_d2]))

theorem rk_le_rk {P : ℝ → Prop} (h : ∀ᵐ t ∂σ.meas E, P t) (φ c θ) (l : ∀ t, P t → arch (t - φ) ≤ c * arch (t - θ)) : σ.rk φ E ≤ c * σ.rk θ E := by
  rw [rk, rk, ← integral_const_mul]
  exact integral_mono_ae (σ.integrable (by fun_prop) E) (σ.integrable (by fun_prop) E) (h.mono l)

theorem le_rk (h : σ.Between a b E) (c θ) (l : ∀ t, a ≤ t → t ≤ b → c ≤ arch (t - θ)) : σ.mass E * c ≤ σ.rk θ E :=
  σ.mass_mul_le_integral (σ.integrable (by fun_prop) E) ((σ.ae_of_between h).mono fun t m => l t m.1 m.2)

theorem slope_of_below (h : σ.below b A) (f : A ⟶ B) (φ c θ) (k : ∀ t ≤ b, arch (t - φ) ≤ c * arch (t - θ))
    (l : 0 ≤ c ∧ θ ≤ φ ∧ φ - π / 2 ≤ b ∧ b ≤ θ + π / 2 := by and_intros <;> linarith [pi_gt_d2]) : (σ.rankFn φ).r f ≤ c * (σ.rankFn θ).r f := by
  obtain ⟨_, _, _, _⟩ := l
  obtain ⟨I, p, i, e, m, w, -⟩ := exists_middle θ (f ≫ σ.hiπ (φ - π / 2) B) h (σ.above_hi ..)
  grw [← rank_hiπ (a := φ - π / 2) f, ← e, (σ.rankFn _).left, (σ.rankFn _).le_tgt p, dim_rankFn, rk_le_rk (σ.ae_of_below m.below) φ c θ k, w, (σ.rankFn _).left]

theorem slope_of_above (h : σ.above a B) (f : A ⟶ B) (φ c θ) (k : ∀ t, a ≤ t → arch (t - φ) ≤ c * arch (t - θ))
    (l : 0 ≤ c ∧ φ ≤ θ ∧ a ≤ φ + π / 2 ∧ θ - π / 2 ≤ a := by and_intros <;> linarith [pi_gt_d2]) : (σ.rankFn φ).r f ≤ c * (σ.rankFn θ).r f := by
  obtain ⟨_, _, _, _⟩ := l
  obtain ⟨I, p, i, e, m, w, -⟩ := exists_middle θ (σ.loι (φ + π / 2) A ≫ f) (σ.below_lo ..) h
  grw [← rank_loι (a := φ + π / 2) f, ← e, (σ.rankFn _).left, (σ.rankFn _).le_tgt p, dim_rankFn, rk_le_rk (σ.ae_of_above m.above) φ c θ k, w, (σ.rankFn _).right]

theorem narrow_quotient (h : σ.below 0.001 A) (f : A ⟶ B) : (σ.rankFn (π / 3)).r f + (σ.rankFn 0).r f / 20 ≤ 2 * (σ.rankFn (-(π / 3))).r f := by
  linarith [slope_of_below h f (π / 3) 1.7 (-(π / 3)) fun t _ => by arches (t - π / 3) (t - -(π / 3)),
    slope_of_below h f 0 6 (-(π / 3)) fun t _ => by arches (t - 0) (t - -(π / 3))]

theorem narrow_sub (h : σ.above (-0.001) B) (f : A ⟶ B) : (σ.rankFn (-(π / 3))).r f ≤ 2 * (σ.rankFn (π / 3)).r f :=
  slope_of_above h f _ 2 _ fun t _ => by arches (t - π / 3) (t - -(π / 3))

end GaussianVarieties.Heart

namespace FormsAsCovers.Hall.Angles.RankFn
open CategoryTheory Limits RamanujanBound
variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  (F : RankFn D) {A B C X : D} {f : A ⟶ B} {g : B ⟶ C}

theorem le_comp_add (t : IsTri f g) (u : B ⟶ X) : F.r u ≤ F.r (f ≫ u) + F.dim C := by
  have := (F.isExact t).ghost (𝟙 B) u
  simp only [Category.id_comp] at this
  linarith [F.le_tgt g]

theorem le_comp_add' (t : IsTri f g) (u : X ⟶ B) : F.r u ≤ F.r (u ≫ g) + F.dim A := by
  have := (F.isExact t).ghost u (𝟙 B)
  simp only [Category.comp_id] at this
  linarith [F.le_src f]

end FormsAsCovers.Hall.Angles.RankFn
