import Gln.GaussianModel.RationalPoints.Duality.CompactOperators
import Gln.GaussianModel.RationalPoints.TestFunctions.Main

noncomputable section
namespace GaussianFoundations.Points.UnitaryFlowRepresentation
open Zeros MeasureTheory Filter Topology
variable {Z : Flow} {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {R : UnitaryFlowRepresentation Z H} {S : Spectrum Z} {ι : Type} [Fintype ι]

theorem integrable_test {f} (t : Test f) (v) : Integrable fun z => (√(Z.exp z) * f z) • R.U z v := by
  have := R.continuous v
  have := t.continuous
  refine ((t.integrable_mul (g := fun z => √(Z.exp z)) (by fun_prop) (C := 1) fun z => ?_).norm.mul_const ‖v‖).mono' (by fun_prop)
    (.of_forall fun z => by simp [norm_smul, mul_comm])
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  nlinarith [Real.sq_sqrt (Z.exp_pos z).le, sq_nonneg (√(Z.exp z) - 1)]

theorem bessel_test [S.Growth] {u : ι → H} (le : ∀ ψ, Smooth ψ → HasCompactSupport ψ → ∑ j, ‖R.op ψ (u j)‖ ^ 2 ≤ 2 * S.energy ψ) {f} (t : Test f) :
    ∑ j, ‖R.op f (u j)‖ ^ 2 ≤ 2 * S.energy f := by
  have all {ψ} (s : Smooth ψ) : ∑ j, ‖R.op ψ (u j)‖ ^ 2 ≤ 2 * S.energy ψ := by
    obtain ⟨F, -, c, h⟩ := s.exists_cutoffs
    refine le_of_tendsto_of_tendsto' (tendsto_finsetSum _ fun j _ => .pow (.norm ?_) 2) ((S.tendsto_energy c).const_mul 2) fun n => le _ (h n).1 (h n).2.1
    refine tendsto_integral_of_dominated_convergence _ (fun n => (integrable_test (c.test n) _).1) (R.integrable_test s.test (u j)).norm
      (fun n => .of_forall fun z => ?_) (.of_forall fun z => ((c.tendsto z).const_mul _).smul_const _)
    simp only [norm_smul, norm_mul, Real.norm_of_nonneg ((h n).1.nonneg z), Real.norm_of_nonneg (s.nonneg z)]
    gcongr
    exact (h n).2.2.1 z
  obtain ⟨p, s, zero, ge⟩ := S.exists_principal_ge t
  have null (j) : R.op p (u j) = 0 := by
    simpa [zero.energy] using (Finset.single_le_sum (f := fun j => ‖R.op p (u j)‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans (all s)
  have add (v) : R.op (f + p) v = R.op f v + R.op p v := by
    simp only [op, Pi.add_apply, mul_add, add_smul, integral_add (integrable_test t v) (integrable_test s.test v)]
  simpa only [add, null, add_zero, Spectrum.energy, Spectrum.pair, S.cls_add t s.test, zero.cls] using
    all ⟨t.add s.test, fun z => by dsimp; linarith [abs_le.1 (ge z)]⟩

theorem linear_eq_zero {cls : X → H} (onto : cls.Surjective) {q : X → ℂ} {C : ℝ}
    (le : ∀ (a b : GaussianInt) Q Q', |(a * q Q + b * q Q').re| ≤ C * ‖(a : ℂ) • cls Q + (b : ℂ) • cls Q'‖ ^ 2) (Q) : q Q = 0 := by
  have key (a : GaussianInt) : (a * q Q).re = 0 := by
    refine abs_nonpos_iff.1 (ge_of_tendsto (tendsto_const_div_atTop_nhds_zero_nat (C * ‖(a : ℂ) • cls Q‖ ^ 2)) ?_)
    filter_upwards [eventually_ne_atTop 0] with m ne
    obtain ⟨Q', e⟩ := onto ((m : ℂ)⁻¹ • cls Q)
    have x : (a * q Q).re = m * (a * q Q').re := by
      have := le a (-(m * a)) Q Q'
      rw [show (a : ℂ) • cls Q + ((-(m * a) : GaussianInt) : ℂ) • cls Q' = 0 by simp only [e, map_neg, map_mul, map_natCast]; match_scalars; field] at this
      simp at this ⊢; linarith
    have y : |(a * q Q').re| ≤ C * ((m : ℝ)⁻¹ * ‖(a : ℂ) • cls Q‖) ^ 2 := by
      simpa [e, norm_smul, mul_left_comm] using le a 0 Q' Q'
    grw [x, abs_mul, y, Nat.abs_cast]
    exact le_of_eq (by field)
  exact Complex.ext (by simpa using key 1) (by simpa using key ⟨0, 1⟩)

end GaussianFoundations.Points.UnitaryFlowRepresentation
