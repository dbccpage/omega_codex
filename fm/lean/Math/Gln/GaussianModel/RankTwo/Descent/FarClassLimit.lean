import Gln.GaussianModel.RankTwo.Descent.FarModuleProducts

noncomputable section
namespace RankTwoForms.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology MeasureTheory Surf Points
open scoped RealInnerProductSpace
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {F : Coeff S}

theorem FarData.exists_class (W : FarData F) (P : ∀ B : Shallow S, ∃ z C, Pairs S B.sides z C)
    (h : ∀ j, ∃ α, (W.W j).Bounds α ∧ 2 * W.v j ≤ dot α α) : ∃ D : F.surf.Prim, ‖D‖ ≤ 1 ∧
    ∀ (R : Coeff S) (far : F.Hom R) (B : Shallow S) (x : R.Spec B.coeff) ψ U η ν η₀ ν₀, IsType ψ → W.FarCongruenceAt far x ψ → IsNearSet x U η ν →
      IsNearSet x ∅ η₀ ν₀ → ⟪far.prim D, η.2⟫ = (B.sides.1 + B.sides.2) / 2 * ∫ Λ in U, ψ Λ := by
  choose α b v using h
  have n j := (b j).2.1
  have ⟨t, c0⟩ := tendsto_nhdsWithin_iff.1 W.tendsto
  simp only [Set.mem_Ioi] at c0
  obtain ⟨D, l, w⟩ := exists_weak (v := fun j => (W.c j)⁻¹ • (α j).2) fun r p => by
    filter_upwards [c0, W.volume (r ^ 2 - 1) (by nlinarith)] with j c e
    rw [norm_smul, norm_inv, Real.norm_of_nonneg c.le, inv_mul_le_iff₀ c]
    refine le_of_sq_le_sq ?_ (by positivity)
    nlinarith [dot_self (α j), v j, (b j).1, (n j).fst_nonneg 0, (n j).fst_nonneg 1, sq_nonneg ((α j).1 0 - (α j).1 1)]
  refine ⟨D, l, fun R far B x ψ U η ν η₀ ν₀ y a h h₀ => ?_⟩
  obtain ⟨z, C, p⟩ := P B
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

theorem inner_eq_of_sums {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {D η : H} {ψ φ} {a : ℝ} (y : IsType ψ) (y' : IsType φ)
    {U : ℚ → Set Lattices.Lat} (u : ∀ q, MeasurableSet (U q))
    (h : ∀ ε > 0, ∃ (t : Finset ℚ) (c : ℚ → ℝ) (θ : ℚ → H), (∀ q, ⟪D, θ q⟫ = a * ∫ Λ in U q, ψ Λ) ∧ ‖η - ∑ q ∈ t, c q • θ q‖ ≤ ε ∧
      ∀ Λ, |φ Λ - ∑ q ∈ t, c q * centred (U q) Λ| ≤ ε) : ⟪D, η⟫ = a * ∫ Λ, ψ Λ * φ Λ := by
  have i {g : Lattices.Lat → ℝ} (m : Measurable g) : Bdd g → Integrable g := fun ⟨r, l⟩ => .of_bound m.aestronglyMeasurable r (.of_forall l)
  have p := i y.measurable y.bdd
  have e (q Λ) : ψ Λ * centred (U q) Λ = (U q).indicator ψ Λ - ψ Λ * volume.real (U q) := by by_cases m : Λ ∈ U q <;> simp [centred, m, mul_sub]
  have j (q) : Integrable fun Λ => ψ Λ * centred (U q) Λ := by simp only [e]; exact (p.indicator (u q)).sub (p.mul_const _)
  have k (q) : ∫ Λ, ψ Λ * centred (U q) Λ = ∫ Λ in U q, ψ Λ := by
    simp [e, integral_sub (p.indicator (u q)) (p.mul_const _), integral_mul_const, y.mean, integral_indicator (u q)]
  obtain ⟨r, l⟩ := y.bdd
  refine eq_of_forall_dist_le fun ε ε0 => ?_
  obtain ⟨δ, d, m⟩ := exists_pos_mul_lt ε0 (‖D‖ + |a| * |r|)
  obtain ⟨t, c, θ, s, n, f⟩ := h δ d
  have w : ⟪D, η⟫ - a * ∫ Λ, ψ Λ * φ Λ = ⟪D, η - ∑ q ∈ t, c q • θ q⟫ - a * ∫ Λ, ψ Λ * (φ Λ - ∑ q ∈ t, c q * centred (U q) Λ) := by
    simp only [mul_sub, Finset.mul_sum, mul_left_comm (ψ _)]
    rw [integral_sub (i (y.measurable.fun_mul y'.measurable) (y.bdd.mul y'.bdd)) (integrable_finsetSum _ fun q _ => (j q).const_mul _),
      integral_finsetSum _ fun q _ => (j q).const_mul _]
    simp [integral_const_mul, k, inner_sub_right, inner_sum, inner_smul_right, s, mul_sub, Finset.mul_sum, mul_left_comm a]
  have b := norm_integral_le_of_norm_le_const (μ := volume) (f := fun Λ => ψ Λ * (φ Λ - ∑ q ∈ t, c q * centred (U q) Λ)) (C := |r| * δ)
    (.of_forall fun Λ => norm_mul_le_of_le ((l Λ).trans (le_abs_self r)) (f Λ))
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at b
  grw [Real.dist_eq, w, abs_sub, abs_real_inner_le_norm, n, abs_mul, b]
  linarith

theorem nef_of_near {a : ℝ} {D : F.surf.Prim}
    (h : ∀ ε > 0, ∃ (R : Coeff S) (σ : F.Hom R) (η : _), Nef ((fun _ => a, η) : R.surf.SystemClass₂) ∧ ‖σ.prim D - η‖ ≤ ε) : Nef ((fun _ => a, D) : F.surf.SystemClass₂) := by
  refine (isClosed_nef.preimage (f := fun D => ((fun _ => a, D) : F.surf.SystemClass₂)) (by fun_prop)).closure_subset (Metric.mem_closure_iff.2 fun ε e => ?_)
  obtain ⟨R, σ, η, n, l⟩ := h _ (half_pos e)
  obtain ⟨η', n', l'⟩ := σ.ground.change.exists_nef n
  exact ⟨η', n', by rw [dist_eq_norm]; linarith [l' D]⟩

end RankTwoForms.Descent
