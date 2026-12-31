import Mathlib

noncomputable section
namespace GaussianFoundations.Points.Height
open ComplexConjugate Filter Topology
open scoped InnerProductSpace
variable {X : Type*} {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H']

theorem denseRange_combination {u : X → H} (h : Dense (Submodule.span ℂ (Set.range u) : Set H)) : DenseRange (Finsupp.linearCombination ℂ u) := by
  rwa [← Finsupp.range_linearCombination] at h

theorem exists_isometry [CompleteSpace H'] {u : X → H} {v : X → H'} (h : Dense (Submodule.span ℂ (Set.range u) : Set H))
    (e : ∀ x y, ⟪v x, v y⟫_ℂ = ⟪u x, u y⟫_ℂ) : ∃ f : H →ₗᵢ[ℂ] H', ∀ x, f (u x) = v x := by
  have n c : ‖Finsupp.linearCombination ℂ v c‖ = ‖Finsupp.linearCombination ℂ u c‖ := by
    simp only [norm_eq_sqrt_re_inner (𝕜 := ℂ), Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum, inner_smul_left,
      inner_smul_right, e]
  exact ⟨_, fun x => by
    simpa only [Finsupp.linearCombination_single, one_smul] using LinearMap.extendOfIsometry_eq _ (denseRange_combination h) n (.single x 1)⟩

theorem nonneg_of_gaussian {α : Type*} [Fintype α] {K : α → α → ℂ}
    (h : ∀ a : α → GaussianInt, 0 ≤ (∑ j, ∑ l, conj (a j : ℂ) * a l * K j l).re) (a : α → ℂ) : 0 ≤ (∑ j, ∑ l, conj (a j) * a l * K j l).re := by
  let b (t : ℝ) (j) : GaussianInt := ⟨⌊(a j).re * t⌋, ⌊(a j).im * t⌋⟩
  have fl (x : ℝ) : Tendsto (fun t : ℝ => ⌊x * t⌋ / t) atTop (𝓝 x) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun t => x - t⁻¹) (by simpa using tendsto_inv_atTop_zero.const_sub x) tendsto_const_nhds ?_ ?_ <;>
      filter_upwards [eventually_gt_atTop 0] with t ht
    · rw [le_div_iff₀ ht, sub_mul, inv_mul_cancel₀ ht.ne']; exact (Int.sub_one_lt_floor _).le
    · rw [div_le_iff₀ ht]; exact Int.floor_le _
  have lim : Tendsto (fun (t : ℝ) j => (b t j : ℂ) / t) atTop (𝓝 a) := tendsto_pi_nhds.2 fun j => by
    convert (fl (a j).re).ofReal.add ((fl (a j).im).ofReal.mul_const Complex.I) using 2
    · simp only [b, GaussianInt.toComplex_def']; push_cast; ring
    · simp
  have c : Continuous fun a : α → ℂ => (∑ j, ∑ l, conj (a j) * a l * K j l).re := by fun_prop
  refine ge_of_tendsto' ((c.tendsto _).comp lim) fun t => ?_
  convert mul_nonneg (sq_nonneg t⁻¹) (h (b t)) using 1
  rw [← Complex.re_ofReal_mul]
  simp only [Function.comp, Finset.mul_sum, map_div₀, Complex.conj_ofReal]
  congr 1; refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_; push_cast; ring

theorem exists_gram {X : Type} (K : X → X → ℂ) (symm : ∀ x y, conj (K y x) = K x y)
    (pos : ∀ (s : Finset X) (a : s → GaussianInt), 0 ≤ (∑ j, ∑ l, conj (a j : ℂ) * a l * K j l).re) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H) (v : X → H),
      (∀ x y, ⟪v x, v y⟫_ℂ = K x y) ∧ Dense (Submodule.span ℂ (Set.range v) : Set H) := by
  let c : PreInnerProductSpace.Core ℂ (X →₀ ℂ) :=
    { inner f g := f.sum fun x a => g.sum fun y b => conj a * b * K x y
      conj_inner_symm f g := by
        rw [Finsupp.sum_comm]; simp only [map_finsuppSum, map_mul, symm, Complex.conj_conj]; congr! 4; ext; ring
      add_left _ _ _ := by rw [Finsupp.sum_add_index'] <;> simp [← Finsupp.sum_add, add_mul]
      smul_left _ _ _ := by rw [Finsupp.sum_smul_index] <;> simp [Finsupp.mul_sum, ← mul_assoc]
      re_inner_nonneg f := by
        simp only [Finsupp.sum, ← Finset.sum_coe_sort f.support]; exact nonneg_of_gaussian (pos f.support) (f ·) }
  let _ : SeminormedAddCommGroup (X →₀ ℂ) := InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ)
  let _ : InnerProductSpace ℂ (X →₀ ℂ) := .ofCore c
  refine ⟨UniformSpace.Completion (X →₀ ℂ), inferInstance, inferInstance, inferInstance, fun x => (Finsupp.single x 1 : X →₀ ℂ), fun x y => ?_, ?_⟩
  · rw [UniformSpace.Completion.inner_coe]
    change ((Finsupp.single x 1).sum fun x a => (Finsupp.single y 1).sum fun y b => conj a * b * K x y) = _; simp
  · refine Dense.mono ?_ UniformSpace.Completion.denseRange_coe
    rintro _ ⟨f, rfl⟩
    induction f using Finsupp.induction_linear with
    | zero => exact Submodule.zero_mem _
    | add f g hf hg => rw [UniformSpace.Completion.coe_add]; exact Submodule.add_mem _ hf hg
    | single x a => rw [← Finsupp.smul_single_one, UniformSpace.Completion.coe_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)

end GaussianFoundations.Points.Height
