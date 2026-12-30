import Gln.GaussianModel.Foundations.CompactLieGroups.Defs

noncomputable section
namespace GaussianFoundations.Lie
open NormedSpace Filter Topology Set Function
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] {X Y : A}

abbrev ratAlgebra : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
attribute [local instance] ratAlgebra

theorem strict_exp : HasStrictFDerivAt exp (ContinuousLinearEquiv.refl ℝ A : A →L[ℝ] A) 0 := hasStrictFDerivAt_exp_zero

def matrixLog : A → A := strict_exp.localInverse

theorem eventually_matrixLog_exp : ∀ᶠ X : A in 𝓝 0, matrixLog (exp X) = X := strict_exp.eventually_left_inverse
theorem eventually_exp_matrixLog₂ : ∀ᶠ u : A in 𝓝 1, exp (matrixLog u) = u := exp_zero (𝔸 := A) ▸ strict_exp.eventually_right_inverse
@[simp] theorem matrixLog_one : matrixLog (1 : A) = 0 := by simpa using eventually_matrixLog_exp (A := A).self_of_nhds
theorem hasStrictFDerivAt_matrixLog : HasStrictFDerivAt matrixLog (.id ℝ A) 1 := exp_zero (𝔸 := A) ▸ strict_exp.to_localInverse
theorem tendsto_matrixLog : Tendsto matrixLog (𝓝 (1 : A)) (𝓝 0) := matrixLog_one (A := A) ▸ hasStrictFDerivAt_matrixLog.continuousAt

theorem hasDerivAt_line (X : A) : HasDerivAt (fun t : ℝ => exp (t • X)) X 0 := by simpa using hasDerivAt_exp_smul_const X (0 : ℝ)

theorem eq_of_exp_eq (h : ∀ t : ℝ, exp (t • X) = exp (t • Y)) : X = Y :=
  (hasDerivAt_line X).unique (funext h ▸ hasDerivAt_line Y)

theorem hasDerivAt_conj (X Y : A) : HasDerivAt (fun t : ℝ => exp (t • X) * Y * exp (t • -X)) (X * Y - Y * X) 0 := by
  simpa [sub_eq_add_neg] using ((hasDerivAt_line X).mul_const Y).fun_mul (hasDerivAt_line (-X))

theorem strict_exp_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : E →L[ℝ] A) : HasStrictFDerivAt (fun Z => exp (p Z)) p 0 :=
  (p.map_zero ▸ strict_exp (A := A)).comp 0 p.hasStrictFDerivAt

theorem strict_exp_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (p q : E →L[ℝ] A) :
    HasStrictFDerivAt (fun Z => exp (p Z) * exp (q Z)) (p + q) 0 := by
  simpa [add_comm] using (strict_exp_comp p).fun_mul' (strict_exp_comp q)

variable {G : Type*} [Group G] {π : G →* A} {g : G}

theorem exp_neg_eq (h : π g = exp X) : π g⁻¹ = exp (-X) :=
  left_inv_eq_right_inv (a := π g) (by simp [← map_mul]) (by simp [h, ← exp_add_of_commute (Commute.refl X).neg_right])

theorem exp_zsmul_eq (h : π g = exp X) (k : ℤ) : π (g ^ k) = exp (k • X) := by
  have (n : ℕ) : π (g ^ n) = exp (n • X) := by rw [exp_nsmul, map_pow, h]
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · rw [zpow_natCast, natCast_zsmul, this]
  · rw [zpow_neg, zpow_natCast, neg_smul, natCast_zsmul, exp_neg_eq (this n)]

theorem exp_conj_eq (π : G →* A) (g : G) (X : A) : exp (π g * X * π g⁻¹) = π g * exp X * π g⁻¹ := exp_units_conj (π.toHomUnits g) X

theorem exp_mem_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {Z : ι → A} {c : ι → ℝ} (z : Tendsto Z l (𝓝 0))
    (m : ∀ᶠ i in l, exp (Z i) ∈ range π) (h : Tendsto (fun i => c i • Z i) l (𝓝 X)) (t : ℝ) : exp (t • X) ∈ closure (range π) := by
  have : Tendsto (fun i => Int.fract (t * c i) • Z i) l (𝓝 0) := squeeze_zero_norm
    (fun i => by grw [norm_smul, Real.norm_of_nonneg (Int.fract_nonneg _), Int.fract_lt_one, one_mul]) (tendsto_zero_iff_norm_tendsto_zero.1 z)
  refine mem_closure_of_tendsto (sub_zero (t • X) ▸ (h.const_smul t).sub this).exp (m.mono fun i ⟨g, e⟩ => ⟨g ^ ⌊t * c i⌋, ?_⟩)
  rw [exp_zsmul_eq e, smul_smul, ← sub_smul, Int.self_sub_fract, Int.cast_smul_eq_zsmul]

theorem exp_mem_of_hasDerivAt {γ : ℝ → A} (m : ∀ t, γ t ∈ range π) (z : γ 0 = 1) (d : HasDerivAt γ X 0) (t : ℝ) :
    exp (t • X) ∈ closure (range π) := by
  have o : Tendsto γ (𝓝[≠] 0) (𝓝 1) := z ▸ d.continuousAt.continuousWithinAt
  refine exp_mem_of_tendsto (c := Inv.inv) (tendsto_matrixLog.comp o) ((o.eventually eventually_exp_matrixLog₂).mono fun t e => by rw [comp, e]; exact m t) ?_ t
  simpa [z] using (hasStrictFDerivAt_matrixLog.hasFDerivAt.comp_hasDerivAt_of_eq 0 d z.symm).tendsto_slope_zero

variable [TopologicalSpace G] [CompactSpace G] (c : Continuous π)

def tangent : Submodule ℝ A where
  carrier := {X | ∀ t : ℝ, exp (t • X) ∈ range π}
  zero_mem' _ := ⟨1, by simp⟩
  smul_mem' s X h t := smul_smul t s X ▸ h _
  add_mem' {X Y} x y t := (isCompact_range c).isClosed.closure_subset <| exp_mem_of_hasDerivAt (γ := fun t => exp (t • X) * exp (t • Y))
    (fun t => (MonoidHom.mrange π).mul_mem (x t) (y t)) (by simp) (by simpa using (hasDerivAt_line X).fun_mul (hasDerivAt_line Y)) t

theorem mem_tangent : X ∈ tangent c ↔ ∀ t : ℝ, ∃ g, π g = exp (t • X) := .rfl

theorem conj_mem_tangent (g : G) (x : X ∈ tangent c) : π g * X * π g⁻¹ ∈ tangent c := fun t =>
  have ⟨a, e⟩ := x t
  ⟨g * a * g⁻¹, by rw [← smul_mul_assoc, ← mul_smul_comm, exp_conj_eq, ← e, map_mul, map_mul]⟩

theorem lie_mem_tangent (x : X ∈ tangent c) (y : Y ∈ tangent c) : X * Y - Y * X ∈ tangent c := by
  have (t : ℝ) : exp (t • X) * Y * exp (t • -X) ∈ tangent c := by
    obtain ⟨g, e⟩ := x t
    rw [smul_neg, ← exp_neg_eq e, ← e]; exact conj_mem_tangent c g y
  exact (tangent c).closed_of_finiteDimensional.mem_of_tendsto (hasDerivAt_conj X Y).tendsto_slope_zero
    (.of_forall fun t => Submodule.smul_mem _ _ (sub_mem (this _) (this _)))

theorem star_of_mem_tangent [StarRing A] [StarModule ℝ A] [ContinuousStar A] (u : ∀ g, star (π g) = π g⁻¹) (x : X ∈ tangent c) :
    star X = -X := eq_of_exp_eq fun t => by
  obtain ⟨g, e⟩ := x t
  rw [smul_neg, ← exp_neg_eq e, ← u, e, star_exp, star_smul, star_trivial t]

theorem eventually_matrixLog_mem_tangent : ∀ᶠ u in 𝓝 1, u ∈ range π → matrixLog u ∈ tangent c := by
  obtain ⟨Q, k⟩ := (tangent c).exists_isCompl
  have iso : ¬AccPt 0 (𝓟 {Z | Z ∈ Q ∧ exp Z ∈ range π}) := fun a => by
    obtain ⟨X, x, n⟩ := tangentConeAt_nonempty_of_properSpace (𝕜 := ℝ) a
    obtain ⟨ι, l, _, s, Z, z, m, h⟩ := exists_fun_of_mem_tangentConeAt x
    simp only [zero_add] at m
    exact n (Submodule.disjoint_def.1 k.disjoint X
      (fun t => (isCompact_range c).isClosed.closure_subset (exp_mem_of_tendsto z (m.mono fun _ h => h.2) h t))
      (Q.closed_of_finiteDimensional.mem_of_tendsto h (m.mono fun _ h => Q.smul_mem _ h.1)))
  obtain ⟨p, q, e, hp, hq⟩ : ∃ p q : A →L[ℝ] A, p + q = ContinuousLinearEquiv.refl ℝ A ∧ (∀ Z, p Z ∈ tangent c) ∧ ∀ Z, q Z ∈ Q :=
    ⟨(Submodule.projection _ _ k).toContinuousLinearMap, (Submodule.projection _ _ k.symm).toContinuousLinearMap,
      ContinuousLinearMap.ext (Submodule.projection_add_projection_eq_self k), Submodule.projection_apply_mem k, Submodule.projection_apply_mem k.symm⟩
  have := (e ▸ strict_exp_mul p q).map_nhds_eq_of_equiv
  simp only [map_zero, exp_zero, mul_one] at this
  rw [← this, eventually_map]
  rw [accPt_iff_frequently, not_frequently] at iso
  filter_upwards [(q.continuous.tendsto' 0 0 q.map_zero).eventually iso, (p.continuous.tendsto' 0 0 p.map_zero).eventually eventually_matrixLog_exp] with Z z l ⟨g, e⟩
  obtain ⟨a, h⟩ := hp Z 1
  rw [one_smul] at h
  have : q Z = 0 := by_contra fun n => z ⟨n, hq Z, a⁻¹ * g, by rw [map_mul, e, ← h, ← mul_assoc, ← map_mul]; simp⟩
  simpa [this, l] using hp Z

end GaussianFoundations.Lie
