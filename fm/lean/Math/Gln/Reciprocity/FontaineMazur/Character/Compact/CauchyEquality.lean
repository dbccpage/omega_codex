import Gln.Reciprocity.FontaineMazur.Character.Trace.Defs

noncomputable section

open MeasureTheory Module
open scoped ComplexConjugate

namespace FontaineMazurTheory.Character.Compact

variable {K : Type} {f g h : K → ℂ}

theorem translate_mem_of_mem [Group K] (mem : h ∈ translates f) (y : K) : (fun x => h (y * x)) ∈ translates f := by
  refine (Submodule.span_le (p := (translates f).comap (LinearMap.funLeft ℂ ℂ (y * ·)))).2 ?_ mem
  rintro _ ⟨z, rfl⟩
  change (fun x => f (z * (y * x))) ∈ translates f
  simpa only [mul_assoc] using translate_mem f (z * y)

theorem continuous_of_mem [Group K] [TopologicalSpace K] [IsTopologicalGroup K] (hf : Continuous f)
    (mem : h ∈ translates f) : Continuous h := by
  refine (Submodule.span_le (p := continuousSubmodule K ℂ ℂ)).2 ?_ mem
  rintro _ ⟨z, rfl⟩
  exact hf.comp (continuous_const.mul continuous_id)

variable [MeasurableSpace K] {μ : Measure K}

variable (μ) in
def dot (f g : K → ℂ) : ℂ := ∫ k, f k * conj (g k) ∂μ

theorem conj_dot : conj (dot μ f g) = dot μ g f := by simp [dot, ← integral_conj, mul_comm]

theorem dot_self : dot μ f f = (∫ k, ‖f k‖ ^ 2 ∂μ : ℝ) := by
  simp [dot, Complex.mul_conj', ← integral_complex_ofReal]

theorem dot_smul_left (c : ℂ) : dot μ (c • f) g = c * dot μ f g := by simp [dot, mul_assoc, integral_const_mul]

theorem dot_smul_right (c : ℂ) : dot μ f (c • g) = conj c * dot μ f g := by
  rw [← conj_dot, dot_smul_left, map_mul, conj_dot]

theorem dot_translate [Group K] [MeasurableMul K] [μ.IsMulLeftInvariant] (y : K) :
    dot μ (fun x => f (y⁻¹ * x)) g = dot μ f fun x => g (y * x) := by
  rw [dot, ← integral_mul_left_eq_self _ y]; simp [dot]

variable [TopologicalSpace K] [CompactSpace K] [BorelSpace K] [IsProbabilityMeasure μ]

theorem integrable {E : Type} [NormedAddCommGroup E] {f : K → E} (h : Continuous f) : Integrable f μ :=
  h.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem dot_sum_left {ι : Type} [Fintype ι] {e : ι → K → ℂ} (he : ∀ j, Continuous (e j)) (hg : Continuous g) :
    dot μ (∑ j, e j) g = ∑ j, dot μ (e j) g := by
  simp only [dot, Finset.sum_apply, Finset.sum_mul]
  exact integral_finset_sum _ fun j _ => integrable (by fun_prop)

theorem dot_sum_right {ι : Type} [Fintype ι] {e : ι → K → ℂ} (he : ∀ j, Continuous (e j)) (hg : Continuous g) :
    dot μ g (∑ j, e j) = ∑ j, dot μ g (e j) := by
  rw [← conj_dot, dot_sum_left he hg]; simp [conj_dot]

theorem eq_of_dot_le [μ.IsOpenPosMeasure] (hf : Continuous f) (hg : Continuous g)
    (le : (dot μ f f).re + (dot μ g g).re ≤ 2 * (dot μ f g).re) : f = g := by
  let T := ContinuousMap.toLp (E := ℂ) 2 μ ℂ
  have key (a b : C(K, ℂ)) : inner ℂ (T a) (T b) = dot μ b a := ContinuousMap.inner_toLp μ a b
  have h := norm_sub_sq (𝕜 := ℂ) (T ⟨g, hg⟩) (T ⟨f, hf⟩)
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (T _), ← inner_self_eq_norm_sq (𝕜 := ℂ) (T _), key, key, key] at h
  have zero : ‖T ⟨g, hg⟩ - T ⟨f, hf⟩‖ ^ 2 ≤ 0 := by rw [h]; simp; linarith
  rw [sq_nonpos_iff, norm_eq_zero, sub_eq_zero] at zero
  exact congrArg DFunLike.coe (ContinuousMap.toLp_injective μ zero.symm)

variable (μ) in
theorem exists_orthonormal [μ.IsOpenPosMeasure] (V : Submodule ℂ (K → ℂ)) [FiniteDimensional ℂ V]
    (hV : ∀ f ∈ V, Continuous f) : ∃ (n : ℕ) (e : Fin n → K → ℂ), finrank ℂ V = n ∧ (∀ j, e j ∈ V) ∧
      (∀ j l, dot μ (e j) (e l) = if j = l then 1 else 0) ∧ ∀ h ∈ V, ∀ x, h x = ∑ j, dot μ h (e j) * e j x := by
  let i : V →ₗ[ℂ] C(K, ℂ) := ⟨⟨fun f => ⟨f, hV f f.2⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let T := (ContinuousMap.toLp (E := ℂ) 2 μ ℂ).toLinearMap ∘ₗ i
  let E := LinearEquiv.ofInjective T fun a b h =>
    Subtype.ext (congrArg DFunLike.coe (ContinuousMap.toLp_injective (𝕜 := ℂ) μ h))
  have key (a b : V) : dot μ b a = inner ℂ (E a) (E b) := (ContinuousMap.inner_toLp μ (i a) (i b)).symm
  let b := stdOrthonormalBasis ℂ (LinearMap.range T)
  refine ⟨_, fun j => E.symm (b j), E.finrank_eq, fun j => Subtype.prop _, fun j l => ?_, fun h mem x => ?_⟩
  · simp only [key, E.apply_symm_apply, b.inner_eq_ite, eq_comm]
  · have := congrArg (fun v => (E.symm v).1 x) (b.sum_repr' (E ⟨h, mem⟩))
    simp only [key _ ⟨h, mem⟩, E.apply_symm_apply]
    simpa only [map_sum, map_smul, E.symm_apply_apply, Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul,
      Pi.smul_apply, smul_eq_mul] using this.symm

variable [Group K] [IsTopologicalGroup K] [μ.IsHaarMeasure]

variable (μ) in
theorem exists_kernel (hf : Continuous f) [FiniteDimensional ℂ (translates f)] :
    ∃ κ ∈ translates f, κ 1 = finrank ℂ (translates f) ∧ ∀ h ∈ translates f, dot μ h κ = h 1 := by
  obtain ⟨n, e, hn, mem, normal, expand⟩ := exists_orthonormal μ (translates f) fun _ => continuous_of_mem hf
  have he j := continuous_of_mem hf (mem j)
  let κ (y : K) : K → ℂ := ∑ j, conj (e j y) • e j
  have κmem y : κ y ∈ translates f := sum_mem fun j _ => Submodule.smul_mem _ _ (mem j)
  have rep {h} (hh : h ∈ translates f) y : dot μ h (κ y) = h y := by
    rw [dot_sum_right (fun j => by fun_prop) (continuous_of_mem hf hh), expand h hh]
    simp [dot_smul_right, mul_comm]
  have const y : κ 1 1 = ∑ j, e j y * conj (e j y) := by
    have := rep (translate_mem_of_mem (κmem 1) y⁻¹) y
    rw [dot_translate, ← conj_dot, rep (translate_mem_of_mem (κmem y) y), inv_mul_cancel] at this
    rw [← this]; simp [κ]
  refine ⟨κ 1, κmem 1, ?_, fun h hh => rep hh 1⟩
  calc κ 1 1 = ∫ y, ∑ j, e j y * conj (e j y) ∂μ := by simp [← const]
    _ = ∑ j, dot μ (e j) (e j) := integral_finset_sum _ fun j _ => integrable (by fun_prop)
    _ = _ := by simp [normal, hn]

variable [FiniteDimensional ℂ (translates f)] {s : ℝ} (hf : Continuous f) (rank : finrank ℂ (translates f) ≤ s)
  (norm : s * ∫ k, ‖f k‖ ^ 2 ∂μ ≤ ‖f 1‖ ^ 2)
include hf rank norm

theorem reproducing (mem : h ∈ translates f) : s * dot μ h f = conj (f 1) * h 1 := by
  obtain ⟨κ, κmem, one, rep⟩ := exists_kernel μ hf
  have hκ := continuous_of_mem hf κmem
  have eq : (s : ℂ) • f = f 1 • κ := by
    refine eq_of_dot_le (μ := μ) (by fun_prop) (by fun_prop) ?_
    simp only [dot_smul_left, dot_smul_right, rep _ κmem, rep _ (self_mem_translates f), one, dot_self (f := f)]
    have := mul_le_mul_of_nonneg_left norm ((Nat.cast_nonneg _).trans rank)
    have := mul_le_mul_of_nonneg_left rank (sq_nonneg ‖f 1‖)
    simp only [Complex.sq_norm (f 1), Complex.normSq_apply] at *
    simp
    linarith
  simpa only [dot_smul_right, rep h mem, Complex.conj_ofReal] using congrArg (dot μ h) eq

theorem dot_translates (a b : K) :
    s * dot μ (fun x => f (a * x)) (fun x => f (b * x)) = conj (f 1) * f (a * b⁻¹) := by
  rw [← dot_translate]
  simpa [mul_assoc] using reproducing hf rank norm (translate_mem f (a * b⁻¹))

theorem apply_mul_eq (pos : 0 < s) {a : K} (ha : f a = f 1) (x : K) : f (a * x) = f x := by
  have key b c : dot μ (fun x => f (b * x)) (fun x => f (c * x)) = conj (f 1) * f (b * c⁻¹) / s := by
    rw [← dot_translates hf rank norm, mul_div_cancel_left₀ _ (by simpa using pos.ne')]
  have : (fun x => f (a * x)) = fun x => f (1 * x) :=
    eq_of_dot_le (μ := μ) (by fun_prop) (by fun_prop) (by rw [key, key, key]; simp [ha, two_mul])
  simpa using congrFun this x

end FontaineMazurTheory.Character.Compact
