import Gln.GaussianModel.RankTwo.Lattices.SpectralGap
import Gln.GaussianModel.RankTwo.Lattices.LatticeVectorCount

noncomputable section
namespace RankTwoForms.Lattices
open Function Filter Topology MeasureTheory Set
open scoped Pointwise
variable {φ ψ : Lat → ℝ} {U : Set Lat} {θ : ℝ}

section
variable {H : Subgroup G} [IsLattice H] {φ ψ : G ⧸ H → ℝ}
theorem centre (a : MemLp φ 2) : MemLp (φ · - ∫ y, φ y) 2 ∧ ∫ x, φ x - ∫ y, φ y = 0 ∧ ∫ x, (φ x - ∫ y, φ y) ^ 2 ≤ ∫ x, φ x ^ 2 :=
  ⟨a.sub (memLp_const _), by simp [integral_sub (a.integrable one_le_two)],
    (ProbabilityTheory.variance_eq_integral a.aemeasurable).ge.trans (ProbabilityTheory.variance_le_expectation_sq a.aestronglyMeasurable)⟩
theorem integral_sub_mul (a : MemLp φ 2) (b : MemLp ψ 2) (c : ℝ) : ∫ x, (φ x - c) * ψ x = (∫ x, φ x * ψ x) - c * ∫ x, ψ x := by
  simp only [sub_mul, ← integral_const_mul]; exact integral_sub (a.integrable_mul b) ((b.integrable one_le_two).const_mul c)
end

theorem hecke_mixing (p : RayPrime) (a : MemLp φ 2) (b : MemLp ψ 2) :
    |∫ x, (hecke p φ x / (p + 1) - ∫ y, φ y) * ψ x| ≤ 2 * p.1 ^ (-1 / 40 : ℝ) * √(∫ x, φ x ^ 2) * √(∫ x, ψ x ^ 2) := by
  obtain ⟨m, z, l⟩ := centre a
  have e x c : hecke p φ x / (p + 1) - c = hecke p (φ · - c) x / (p + 1) := by simp only [hecke, Finset.sum_sub_distrib]; simp; field_simp
  simp only [e, div_mul_eq_mul_div, integral_div, abs_div]
  grw [hecke_gap p m b z, l, abs_of_pos (by positivity), div_le_iff₀ (by positivity), ← le_add_of_nonneg_right zero_le_one]
  linarith

theorem hecke_sq (p : RayPrime) (a : MemLp φ 2) : ∫ x, (hecke p φ x / (p + 1) - ∫ y, φ y) ^ 2 ≤ 4 * p.1 ^ (-1 / 20 : ℝ) * ∫ x, φ x ^ 2 := by
  have := (le_abs_self _).trans (hecke_mixing (ψ := fun x => hecke p φ x / (p + 1) - ∫ y, φ y) p a (((memLp_hecke p a).mul_const _).sub (memLp_const _)))
  simp only [← sq] at this
  have k {X c : ℝ} (z : 0 ≤ X) (h : X ≤ c * √X) : X ≤ c ^ 2 := by nlinarith [Real.sq_sqrt z, sq_nonneg (c - √X)]
  refine (k (by positivity) this).trans_eq ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_mul_natCast p.1.cast_nonneg]; norm_num

theorem memLp_indicator (h : MeasurableSet U) : MemLp (U.indicator (1 : Lat → ℝ)) 2 := (memLp_const 1).indicator h

theorem exists_pos_mul_le_ncard_neighbour_mem (o : IsOpen U) (n : U.Nonempty) (Λ : Lat) : ∃ c > (0 : ℝ), ∀ᶠ p : RayPrime in cofinite, c * p.1 ≤ {i | neighbourLattice₂ p Λ i ∈ U}.ncard := by
  classical
  obtain ⟨u, m⟩ := n
  obtain ⟨B, V, b, v, i, j, s⟩ := isOpen_prod_iff.1 (o.preimage (f := fun z : G × Lat => z.1⁻¹ • z.2) (by fun_prop)) 1 u (by simpa)
  have w := isOpenMap_smul_of_sigmaCompact Λ B b
  have x : 0 < volume.real V := ENNReal.toReal_pos (v.measure_ne_zero _ ⟨u, j⟩) (by simp)
  have y : 0 < volume.real ((· • Λ) '' B) := ENNReal.toReal_pos (w.measure_ne_zero _ ⟨_, 1, i, rfl⟩) (by simp)
  have f := memLp_indicator v.measurableSet
  have g := memLp_indicator w.measurableSet
  have t C D : Tendsto (fun p : ℕ => 2 * (p : ℝ) ^ (-1 / 40 : ℝ) * C * D) atTop (𝓝 0) := by
    simpa [neg_div] using ((((tendsto_rpow_neg_atTop (y := 1 / 40) (by simp)).comp tendsto_natCast_atTop_atTop).const_mul 2).mul_const C).mul_const D
  refine ⟨_, half_pos x, (RayPrime.tendsto_val.eventually <| (t √(∫ x, V.indicator 1 x ^ 2) √(∫ x, ((· • Λ) '' B).indicator 1 x ^ 2)).eventually_le_const (mul_pos (half_pos x) y)).mono fun p l => ?_⟩
  have h : MemLp (fun x => hecke p (V.indicator (1 : Lat → ℝ)) x / (p + 1)) 2 := (memLp_hecke p f).mul_const _
  have a := (abs_le.1 ((hecke_mixing p f g).trans l)).1
  rw [integral_sub_mul h g] at a
  have k := integral_mono (h.integrable_mul g) ((g.integrable one_le_two).const_mul ({i | neighbourLattice₂ p Λ i ∈ U}.ncard / (p + 1))) fun z => by
    by_cases m : z ∈ (· • Λ) '' B; swap
    · simp only [Pi.mul_apply, indicator_of_notMem m, mul_zero, le_rfl]
    simp only [Pi.mul_apply, indicator_of_mem m, Pi.one_apply, mul_one]
    obtain ⟨g, m, rfl⟩ := m
    rw [hecke_smul p, ncard_eq_toFinset_card', toFinset_ofPred, ← Finset.sum_boole, hecke]
    gcongr with i
    by_cases k : g • neighbourLattice₂ p Λ i ∈ V
    · simp [k, show neighbourLattice₂ p Λ i ∈ U by simpa using s (mk_mem_prod m k)]
    · rw [indicator_of_notMem k]; positivity
  simp only [Pi.mul_apply, integral_const_mul, integral_indicator_one v.measurableSet, integral_indicator_one w.measurableSet] at a k
  have : volume.real V / 2 ≤ {i | neighbourLattice₂ p Λ i ∈ U}.ncard / (p + 1) := le_of_mul_le_mul_right (by linarith) y
  linarith [(le_div_iff₀ (by positivity)).1 this]

end RankTwoForms.Lattices
