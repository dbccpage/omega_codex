import Gln.Reciprocity.FontaineMazur.Automorphy.Twists.Spectral.Main
import Gln.Reciprocity.FontaineMazur.Automorphy.Twists.CutoffFunction

open NumberField Filter

namespace FontaineMazurTheory.Automorphy

variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n M p ν : ℕ} {a : Place E → Fin n → ℂ}

theorem Twists.smallSeries (bad : AreBadPrimes E M p) (ha : IsUnitary a) (h : ∀ r > n, TwistBound a M p r ν) :
    ∃ θ > (0 : ℝ), n * θ < 1 ∧ ∀ j > n, SmallSeries a j θ := by
  obtain ⟨ν, small⟩ := smallPoincare bad ha ν
  obtain ⟨θ, pos, le⟩ := exists_pos_mul_lt one_pos (16 + 12 * ν + n : ℝ)
  have hν : 0 ≤ ν * θ := by positivity
  have hn : 0 ≤ n * θ := by positivity
  refine ⟨θ, pos, by linarith, fun j lt => ?_⟩
  obtain ⟨W₀, w, unit, cells, rough⟩ := (small j lt (h j lt)).roughSeries bad.unramified bad.prime bad.not_dvd ha (θ := 2 * θ)
    (by positivity) (by linarith) (by linarith)
  exact rough.smallSeries cells unit bad.unramified (bad.prime.two_le.trans (Nat.le_mul_of_pos_left _ bad.pos))
    (dvd_mul_right ..) (bad.discr_dvd.mul_right p) pos

theorem Twists.smallSeries_of_small_rank (bad : AreBadPrimes E M p) {j : ℕ} {θ : ℝ} (hj : 0 < j) (h : j * θ < 1) :
    SmallSeries a j θ := by
  have one (s : ℂ) : 1 ≤ Real.exp (s.im ^ 2 / 2) := Real.one_le_exp (by positivity)
  obtain ⟨_, -, -, empty⟩ := smallSeries (a := fun _ => Fin.elim0) (ν := 0) bad (fun _ i => i.elim0) fun r _ _ _ _ _ =>
    ⟨1, differentiableOn_const 1, one_ne_zero, fun A _ => ⟨1, fun s _ _ => by simpa using one s, fun _ _ _ _ =>
      ⟨1, differentiable_const 1, by simp, fun s _ => by simpa using one s⟩⟩⟩
  intro B m c
  obtain ⟨N, hN, d, seeds⟩ := empty j hj B m c
  have pos := sub_pos.2 h
  refine ⟨N, hN, d, ?_⟩
  filter_upwards [seeds, ((tendsto_natCast_atTop_atTop.atTop_mul_const
    (Real.log_pos (mod_cast hN : (1 : ℝ) < N))).const_mul_atTop pos).eventually_gt_atTop (j * slack E j)] with e ⟨w, hw, _⟩ far
  exact ⟨w, hw, fun u y low _ stable => False.elim (by linarith [stable.degree_le, mul_le_mul_of_nonneg_left low pos.le])⟩

theorem smallSeries_of_twistBound (bad : AreBadPrimes E M p) (ha : IsUnitary a) (h : ∀ r > n, TwistBound a M p r ν) :
    ∃ θ > 0, ∀ j > 0, SmallSeries a j θ := by
  obtain ⟨θ, pos, lt, small⟩ := Twists.smallSeries bad ha h
  exact ⟨θ, pos, fun j hj => (le_or_gt j n).elim (fun le => Twists.smallSeries_of_small_rank bad hj (by grw [le, lt])) (small j)⟩

end FontaineMazurTheory.Automorphy
