import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.StabilityConditions.MassBounds

namespace SteinbergRankThree.Picard.Slices.Angles
open Filter Real Set Triangles MeasureTheory

variable {C : Type*} [Triangles C] {A E Q : C} (σ : Angles C) (θ : ℝ)

theorem χ_add_le_left (T : Tri A E Q) (t : ℝ) : σ.χ t A + σ.χ t Q ≤ σ.χ t E + σ.h t A := by
  rw [h]; linarith [σ.χ_le T.next t, σ.χ_shift t A]

theorem χ_add_le_right (T : Tri A E Q) (t : ℝ) : σ.χ t A + σ.χ t Q ≤ σ.χ t E + σ.h (t - π) Q := by
  rw [h, sub_add_cancel]; linarith [σ.χ_le T.prev t, σ.χ_unshift t Q]

theorem integral_add_le (T : Tri A E Q) (θ : ℝ) (s : Set ℝ) :
    (∫ t in s, σ.h t A) + ∫ t in s, σ.h t Q ≤ (∫ t in s, σ.h t E) + 2 * (σ.above θ A + σ.below θ Q) := by
  let d t := σ.χ t A + σ.χ t Q - σ.χ t E
  have n t : 0 ≤ d t := sub_nonneg.2 (σ.χ_le T t)
  have l t : d t ≤ σ.h t A := sub_le_iff_le_add'.2 (σ.χ_add_le_left T t)
  have r t : d t ≤ σ.h t (shift.symm Q) := σ.h_unshift t Q ▸ sub_le_iff_le_add'.2 (σ.χ_add_le_right T t)
  have i : Integrable d := (σ.integrable_h A).mono' (((σ.continuous_χ A).add (σ.continuous_χ Q)).sub (σ.continuous_χ E)).aestronglyMeasurable
    (.of_forall fun t => (abs_of_nonneg (n t)).trans_le (l t))
  have j (X) (s : Set ℝ) : IntegrableOn (σ.h · X) s := (σ.integrable_h X).integrableOn
  have a : ∫ t in Ioi θ, d t ≤ σ.above θ A := integral_mono i.integrableOn (j _ _) l
  have b : ∫ t in Iio (θ + π - π), d t ≤ σ.below (θ + π) (shift.symm Q) := integral_mono i.integrableOn (j _ _) r
  rw [below_unshift, add_sub_cancel_right, ← integral_Iic_eq_integral_Iio, ← compl_Ioi] at b
  have : ∫ t in s, σ.h t A + σ.h t Q - σ.h t E ≤ ∫ t, d t + d (t + π) :=
    (setIntegral_le_integral (s := s) (i.add (i.comp_add_right π)) (.of_forall fun t => add_nonneg (n _) (n _))).trans_eq' <| by
      congr 1; ext t; simp only [Pi.add_apply, d, h]; ring
  rw [integral_sub (f := fun t => σ.h t A + σ.h t Q) ((j A s).add (j Q s)) (j E s), integral_add (j A s) (j Q s),
    integral_add i (i.comp_add_right π), integral_add_right_eq_self d] at this
  linarith [integral_add_compl (measurableSet_Ioi (a := θ)) i]

theorem mass_add_le (T : Tri A E Q) (θ : ℝ) : σ.mass A + σ.mass Q ≤ σ.mass E + (σ.above θ A + σ.below θ Q) := by
  have := σ.integral_add_le T θ univ
  rw [Measure.restrict_univ] at this
  unfold mass; linarith

structure IsCut (ε : ℝ) (A E Q : C) : Prop where
  tri : Tri A E Q
  above_le : σ.above θ A ≤ ε
  below_le : σ.below θ Q ≤ ε
  left {t} : θ ≤ t → |σ.χ t A - σ.lin t A| ≤ ε
  right {t} : t ≤ θ → |σ.χ t Q| ≤ ε
  χ_add (t) : σ.χ t A + σ.χ t Q ≤ σ.χ t E + ε
  above_add (t) : σ.above t A + σ.above t Q ≤ σ.above t E + ε
  below_add (t) : σ.below t A + σ.below t Q ≤ σ.below t E + ε
  mass_add : σ.mass A + σ.mass Q ≤ σ.mass E + ε

theorem HasCuts.exists_isCut {σ : Angles C} (H : σ.HasCuts) (E : C) (θ : ℝ) {ε : ℝ} (p : 0 < ε) : ∃ A Q, σ.IsCut θ ε A E Q := by
  obtain ⟨M, _, b⟩ := exists_mass_add_le (w := 1 / 2) (by linarith [one_le_pi_div_two])
  have := σ.mass_nonneg E
  obtain ⟨η, n, s⟩ := exists_between (lt_min one_half_pos (show 0 < ε / (32 * (M * (σ.mass E + 1 + 1)) + 4) by positivity))
  obtain ⟨o, s⟩ := lt_min_iff.1 s
  rw [lt_div_iff₀ (by positivity)] at s
  have q : η * η ≤ η := by nlinarith
  obtain ⟨A, Q, T, u, v⟩ := H E θ _ (mul_pos n n)
  have m : σ.mass A + σ.mass Q ≤ M * (σ.mass E + 1 + 1) := (b σ θ T).trans <| by
    gcongr
    exacts [le_trans (σ.above_anti A (by linarith)) (u.trans (by linarith)), le_trans (σ.below_mono Q (by linarith)) (v.trans (by linarith))]
  grw [← m] at s
  have x := mul_nonneg n.le (σ.mass_nonneg A)
  have y := mul_nonneg n.le (σ.mass_nonneg Q)
  have a : σ.above θ A ≤ ε / 4 := by
    linarith [σ.above_le_add A (le_add_of_nonneg_right (a := θ) (mul_self_nonneg η)), mul_le_mul_of_nonneg_right q (σ.mass_nonneg A)]
  have b : σ.below θ Q ≤ ε / 4 := by
    linarith [σ.below_le_add Q (sub_le_self θ (mul_self_nonneg η)), mul_le_mul_of_nonneg_right q (σ.mass_nonneg Q)]
  have l {t} (_ : θ ≤ t) : |σ.χ t A - σ.lin t A| ≤ ε / 4 := by
    linarith [σ.abs_χ_sub_le_add A (θ := θ + η * η) (t := t) ⟨n, by linarith⟩ (by linarith), (div_le_iff₀ n).2 u]
  have r {t} (_ : t ≤ θ) : |σ.χ t Q| ≤ ε / 4 := by
    linarith [σ.abs_χ_le_add Q (θ := θ - η * η) (t := t) ⟨n, by linarith⟩ (by linarith), (div_le_iff₀ n).2 v]
  refine ⟨A, Q, T, by linarith, by linarith, fun i => by linarith [l i], fun i => by linarith [r i], fun t => ?_,
    fun t => (σ.integral_add_le T θ _).trans (add_le_add le_rfl (by linarith)),
    fun t => (σ.integral_add_le T θ _).trans (add_le_add le_rfl (by linarith)), by linarith [σ.mass_add_le T θ]⟩
  obtain i | i := le_total θ t
  · grw [σ.χ_add_le_left T, h]
    linarith [le_of_abs_le (l i), le_of_abs_le (l (t := t + π) (by linarith [pi_pos])), σ.lin_add_pi t A]
  · grw [σ.χ_add_le_right T, h, sub_add_cancel]
    linarith [le_of_abs_le (r i), le_of_abs_le (r (t := t - π) (by linarith [pi_pos]))]

end SteinbergRankThree.Picard.Slices.Angles
