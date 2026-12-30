import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.ShearAverage.Support

noncomputable section
namespace AutomorphicGLn.Family.Orthogonal
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic MeasureTheory Finset

variable {k : Type} [Field k] [NumberField k] {n : ℕ} {y : ℝ}

theorem continuous_realUnit_left (d) : Continuous (realUnit k · d) :=
  Units.continuous_iff.2 ⟨(by fun_prop : Continuous fun x : ℝ => (Real.exp x : ℂ)).prodMk continuous_const,
    ((by fun_prop : Continuous fun x : ℝ => (Real.exp x : ℂ)).inv₀ (by simp)).prodMk continuous_const⟩

theorem flickerIntegral₂_finsetSum [IsImaginaryQuadratic k] {ι : Type} {s : Finset ι} {W : ι → G k n → ℂ}
    (cont : ∀ a ∈ s, Continuous (W a)) (sub : ∀ a ∈ s, Function.support (W a) ⊆ quotSupp k n y) :
    flickerIntegral₂ (∑ a ∈ s, W a) = ∑ a ∈ s, flickerIntegral₂ (W a) := by
  obtain ⟨X, hX⟩ : ∃ X, 4 * 4 ^ n * Real.exp y = X := ⟨_, rfl⟩
  have pos : 0 < X := hX ▸ by positivity
  simp only [flickerIntegral₂, Finset.sum_apply, sum_mul]
  rw [← Summable.tsum_finsetSum]
  · refine tsum_congr fun d => integral_finsetSum _ fun a ha => Continuous.integrable_of_hasCompactSupport ?_ ?_
    · refine ((cont a ha).comp (continuous_torus.comp (continuous_pi fun i =>
        (continuous_realUnit_left _).comp (continuous_apply i)))).mul (Complex.continuous_ofReal.comp
        (continuous_finsetProd _ fun i _ => Continuous.zpow₀ (by fun_prop) _ fun x => .inl ?_))
      simpa using (d i).2.ne'
    refine .intro (isCompact_closedBall 0 (X + 2)) fun x hx => mul_eq_zero_of_left (not_not.1 fun ne => hx ?_) _
    refine mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (by linarith)).2 fun i => ?_)
    obtain ⟨two, l, -, one, le⟩ := Sharp.torus_mem_quotSupp hX (sub a ha ne) i
    replace one : (1 : ℝ) ≤ l := by exact_mod_cast one
    have : Real.exp (-x i) ≤ X := by rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]; linarith
    exact abs_le.2 ⟨by linarith [Real.add_one_le_exp (-x i)], by linarith [Real.add_one_le_exp (x i)]⟩
  · refine fun a ha => summable_of_ne_finset_zero
      (s := Fintype.piFinset fun _ => ((Iic ⌊X⌋₊).image Nat.cast).subtype _) fun d hd => ?_
    refine integral_eq_zero_of_ae (.of_forall fun x => mul_eq_zero_of_left (not_not.1 fun ne => hd ?_) _)
    refine Fintype.mem_piFinset.2 fun i => ?_
    obtain ⟨two, l, hl, -, le⟩ := Sharp.torus_mem_quotSupp hX (sub a ha ne) i
    exact mem_subtype.2 (mem_image.2 ⟨l, mem_Iic.2 (Nat.le_floor (by nlinarith)), hl.symm⟩)

end AutomorphicGLn.Family.Orthogonal
