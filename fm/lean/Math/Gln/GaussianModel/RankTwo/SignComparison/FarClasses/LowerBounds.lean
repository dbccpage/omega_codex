import Gln.GaussianModel.RankTwo.Descent.Main

noncomputable section
namespace RankTwoForms.Same.Side
open GaussianFoundations GaussianFoundations.Galois Maass Descent Filter Topology MeasureTheory Surf Points
open scoped RealInnerProductSpace
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {F : Coeff S}

theorem exists_weak_ge {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {v : ℕ → H} {ν : H} {m : ℝ}
    (h : ∀ r > 1, ∀ᶠ n in atTop, ‖v n‖ ≤ r) (low : ∀ x < m, ∀ᶠ n in atTop, x ≤ ⟪ν, v n⟫) :
    ∃ D : H, ‖D‖ ≤ 1 ∧ m ≤ ⟪ν, D⟫ ∧ ∀ (l : H →L[ℝ] ℝ) (t : ℝ), Tendsto (fun n => l (v n)) atTop (𝓝 t) → l D = t := by
  obtain ⟨t, -, u, mono, lim⟩ := (isCompact_Icc (a := -(‖ν‖ * 2)) (b := ‖ν‖ * 2)).tendsto_subseq' (x := fun n => ⟪ν, v n⟫)
    ((h 2 one_lt_two).mono fun n l => abs_le.1 (by grw [abs_real_inner_le_norm, l])).frequently
  have top := mono.tendsto_atTop
  obtain ⟨D, l, w⟩ := exists_weak (v := v ∘ u) fun r p => top.eventually (h r p)
  exact ⟨D, l, (le_of_forall_lt_imp_le_of_dense fun x p => ge_of_tendsto lim (top.eventually (low x p))).trans (w (innerSL ℝ ν) t lim).ge,
    fun l t h => w l t (h.comp top)⟩

theorem exists_far (diagonals : HasDiagonals S) (W : FarData F) {ν : F.surf.Prim} {m : ℝ}
    (low : ∀ x < m, ∀ᶠ j in atTop, ∀ β, (W.W j).Bounds β → W.c j * x ≤ ⟪ν, β.2⟫) : ∃ D : F.surf.Prim, ‖D‖ ≤ 1 ∧ m ≤ ⟪ν, D⟫ ∧
    ∀ (R : Coeff S) (far : F.Hom R) (B : Shallow S) (x : R.Spec B.coeff) ψ φ η,
      IsType ψ → W.FarCongruenceAt far x ψ → Descent.IsNear x φ η → ⟪far.prim D, η⟫ = Real.cosh (B.ξ / 2) * ∫ Λ, ψ Λ * φ Λ := by
  choose X α model n d le using fun j => (W.W j).exists_model diagonals
  have b (j) : (W.W j).Bounds (α j) := ⟨d j, n j, _, model j, le j⟩
  have ⟨t, c0⟩ := tendsto_nhdsWithin_iff.1 W.tendsto
  simp only [Set.mem_Ioi] at c0
  obtain ⟨D, l, sign, w⟩ := exists_weak_ge (v := fun j => (W.c j)⁻¹ • (α j).2) (ν := ν) (m := m) (fun r p => by
    filter_upwards [c0, W.volume (r ^ 2 - 1) (by nlinarith)] with j c e
    rw [norm_smul, norm_inv, Real.norm_of_nonneg c.le, inv_mul_le_iff₀ c]
    refine le_of_sq_le_sq ?_ (by positivity)
    nlinarith [dot_self (α j), (b j).le_dot, d j, (n j).fst_nonneg 0, (n j).fst_nonneg 1, sq_nonneg ((α j).1 0 - (α j).1 1)]) fun x p => by
    filter_upwards [c0, low x p] with j c h
    rw [inner_smul_right, le_inv_mul_iff₀ c]; exact h _ (b j)
  refine ⟨D, l, sign, fun R far B x ψ φ η y a near => ?_⟩
  obtain ⟨η₀, ν₀, h₀⟩ := near.exists_empty
  obtain ⟨z, C, p⟩ := exists_pairs (S := S) B.sides_pos
  have set {U η ν} (h : IsNearSet x U η ν) : ⟪far.prim D, η.2⟫ = (B.sides.1 + B.sides.2) / 2 * ∫ Λ in U, ψ Λ := by
    rw [real_inner_comm]
    refine w ((innerSL ℝ η.2).comp far.prim.toContinuousLinearMap) _ (Metric.tendsto_nhds.2 fun ε e => ?_)
    obtain ⟨δ, d, m⟩ := exists_pos_mul_lt e (2 * |C|)
    filter_upwards [c0, a δ d, (t.mul_const (∫ Λ, ψ Λ ^ 2)).eventually_le_const (by rwa [zero_mul] : _ < δ)] with j c ⟨θ, θ0, s, ⟨A⟩⟩ i
    have k := A.abs_inner_sub_le (b j) p ⟨y.measurable.const_mul _, (Bdd.const _).mul y.bdd, by simp [integral_const_mul, y.mean]⟩ θ0 h h₀
    simp only [mul_pow, integral_const_mul] at k
    refine lt_of_le_of_lt (le_of_mul_le_mul_left (le_trans (le_of_eq ?_) (k.trans ?_)) c) m
    · rw [Real.dist_eq, ← abs_of_pos c, ← abs_mul, abs_of_pos c]
      congr 1; simp; field_simp
    · calc _ ≤ |C| * (δ * W.c j + δ * W.c j) := mul_le_mul (le_abs_self C) (by nlinarith) (by positivity) (abs_nonneg C)
        _ = _ := by ring
  refine inner_eq_of_sums (U := fun q => {Λ | q < φ Λ}) y near.isType (fun q => measurableSet_lt measurable_const near.isType.measurable) fun ε e => ?_
  obtain ⟨t, c, θ, s, k⟩ := near.exists_sum e
  refine ⟨t, c, _, fun q => ?_, k⟩
  obtain ⟨ν, s⟩ := s q
  rw [inner_smul_right, set s, Real.cosh_eq, show -(B.ξ / 2) = B.ξ / 2 + -B.ξ by ring, Real.exp_add]
  ring

end RankTwoForms.Same.Side
