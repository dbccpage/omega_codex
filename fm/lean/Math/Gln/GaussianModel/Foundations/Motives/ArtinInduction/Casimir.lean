import Gln.GaussianModel.Foundations.Motives.ArtinInduction.WeylDensity

noncomputable section
namespace GaussianFoundations.Motives.Induction
open GaussianFoundations.Lie Set Filter MeasureTheory InnerProductSpace
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [IsLie G] {g x : G}

local notation "𝐞" => stdOrthonormalBasis ℝ (Alg G)

section
variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] {π : G →* A} (c : Continuous π) (τ : A →L[ℝ] ℝ)

variable (π) in
def casimir : A := ∑ i, diff π (𝐞 i) * diff π (𝐞 i)

include c

theorem commute_casimir (g : G) : Commute (casimir π) (π g) := by
  have := congrArg (TensorProduct.lift ((LinearMap.mul ℝ A).compl₁₂ (diff π).toLinearMap (diff π).toLinearMap))
    (canonicalCovariantTensor_eq_sum (Alg G) ((𝐞).map (LinearIsometry.toLinearIsometryEquiv ⟨(Ad g).toLinearMap, norm_Ad g⟩ rfl)))
  have : casimir π = ∑ i, diff π (Ad g (𝐞 i)) * diff π (Ad g (𝐞 i)) := by simpa [canonicalCovariantTensor, casimir] using this
  have inv : π g⁻¹ * π g = 1 := by simp [← map_mul]
  refine (congrArg (· * π g) this).trans ?_
  simp only [diff_Ad c, casimir, Finset.sum_mul, Finset.mul_sum, mul_assoc, ← mul_assoc (π g⁻¹) (π g), inv, mul_one, one_mul]

theorem hasDerivAt_coeff (a : A) (H : Alg G) (x : G) : HasDerivAt (fun t : ℝ => τ (a * π (Exp (t • H) * x))) (τ (a * diff π H * π x)) 0 := by
  simp only [map_mul, ← mul_assoc]
  exact τ.hasFDerivAt.comp_hasDerivAt _ (((hasDerivAt_diff c H).const_mul a).mul_const (π x))

theorem radial (comm : ∀ a b, τ (a * b) = τ (b * a)) {ι : Type} [Fintype ι] (f : OrthonormalBasis ι ℝ (fixed g)) (m : x ∈ cartan g) :
    density g x * τ (casimir π * π x) =
      ∑ j, (-detFDeriv (1 - across g x) (diff Ad (f j).1) * τ (diff π (f j) * π x) + density g x * τ (diff π (f j) * diff π (f j) * π x)) := by
  have inv (g : G) (a : A) : a * π g⁻¹ * π g = a := by simp [mul_assoc, ← map_mul]
  let β := τ ∘L (ContinuousLinearMap.mul ℝ A).flip (π x)
  obtain ⟨h, grad⟩ : ∃ h : Alg G, ∀ X, ⟪h, X⟫_ℝ = τ (diff π X * π x) := ⟨(toDual ℝ _).symm (β ∘L diff π), fun _ => toDual_symm_apply⟩
  have fix : Ad g h = h := ext_inner_right ℝ fun X => by
    rw [← Ad_Ad_inv g X, inner_Ad, grad, grad, diff_Ad c g, mul_assoc _ _ (π x), mul_assoc (π g), comm (π g), mul_assoc, mul_assoc]
    simp [← map_mul, (commute_of_mem m (.refl g)).eq]
  let B := (ContinuousLinearMap.compL ℝ A A ℝ β ∘L .mul ℝ A).bilinearComp (diff π) (diff π)
  have b (X Y) : B X Y = τ (diff π X * diff π Y * π x) := rfl
  have := freudenthal_identity (1 - across g x) (diff Ad h) f (Ad x) B (Ad_fixed m) (inner_Ad x) (fun X Y => by
    rw [← neg_neg ⟪X, _⟫_ℝ, ← inner_ad, diff_Ad_apply, inner_lie, grad, diff_lie c, b, b, diff_Ad c, ← mul_assoc, inv, ← mul_assoc, comm _ (diff π Y)]
    simp [sub_mul, mul_assoc]) rfl
  have sum : ∑ j, τ (diff π (f j) * π x) • (f j).1 = h := by simpa [← grad, real_inner_comm h] using congrArg Subtype.val (f.sum_repr' ⟨h, fix⟩)
  simp only [b] at this
  rw [density, casimir, Finset.sum_mul, map_sum, this, ← sum]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring
end

variable [MeasurableSpace G] [BorelSpace G] {ν : Measure G} [IsFiniteMeasure ν]

omit [Group G] [IsTopologicalGroup G] [T2Space G] [IsLie G] in
theorem integrable {E : Type*} [NormedAddCommGroup E] {F : G → E} (c : Continuous F := by fun_prop) : Integrable F ν :=
  c.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem integral_deriv {H : Alg G} {F F' : G → ℝ} (inv : ∀ t : ℝ, MeasurePreserving (Exp (t • H) * ·) ν ν)
    (d : ∀ x, HasDerivAt (fun t : ℝ => F (Exp (t • H) * x)) (F' x) 0) (c : Continuous F) (c' : Continuous F') : ∫ x, F' x ∂ν = 0 := by
  obtain ⟨C, le⟩ := c'.bounded_above_of_compact_support (.of_compactSpace _)
  have := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν) (F := fun (t : ℝ) x => F (Exp (t • H) * x))
    (F' := fun t x => F' (Exp (t • H) * x)) (x₀ := 0) univ_mem (.of_forall fun t => (integrable (by fun_prop)).1) integrable (integrable (by fun_prop)).1
    (.of_forall fun _ _ _ => le _) (integrable_const C) (.of_forall fun x t _ => by
      have := d (Exp (t • H) * x)
      rw [← sub_self t] at this
      convert this.comp_sub_const t t using 3
      rw [← mul_assoc, ← Exp_add_smul, sub_add_cancel])).2
  simp only [(inv _).integral_comp (Homeomorph.mulLeft _).measurableEmbedding] at this
  exact this.unique (hasDerivAt_const ..)

variable (ν) in
def Kills : Prop := ∀ ⦃ι : Type⦄ [Fintype ι] [DecidableEq ι] (π : G →* Matrix ι ι ℂ), Continuous π → (∀ g, star (π g) = π g⁻¹) →
  (∀ M, (∀ g, Commute M (π g)) → ∃ c : ℂ, M = c • 1) → (∀ X, π (Exp X) = 1) ∨ ∫ x, (π x).trace ∂ν = 0

open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder in
theorem kills_of_casimir (h : ∀ ⦃A : Type⦄ [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] (π : G →* A) (τ : A →L[ℝ] ℝ), Continuous π →
    (∀ a b, τ (a * b) = τ (b * a)) → ∫ x, τ (casimir π * π x) ∂ν = 0) : Kills ν := by
  intro ι _ _ π c u irr
  obtain ⟨a, e⟩ := irr _ (commute_casimir c)
  obtain rfl | n := eq_or_ne a 0
  · have : ∑ i, star (diff π (𝐞 i)) * diff π (𝐞 i) = 0 := by simpa [star_diff c u, casimir] using e
    have z (i) : diff π (𝐞 i) = 0 := Matrix.conjTranspose_mul_self_eq_zero.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => star_mul_self_nonneg _).1 this i (Finset.mem_univ i))
    exact .inl fun X => by rw [map_Exp c, ← (𝐞).sum_repr X]; simp [z]
  refine .inr (SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun l => ?_)
  rw [← l.integral_comp_comm (integrable c.matrix_trace)]
  convert h π (l ∘L (a⁻¹ • Matrix.traceLinearMap ι ℝ ℂ).toContinuousLinearMap) c (fun x y => congrArg (l <| a⁻¹ • ·) (Matrix.trace_mul_comm x y)) using 3 with x
  refine congrArg l (?_ : _ = a⁻¹ • (casimir π * π x).trace)
  simp [e, n]

theorem kills_of_invariant (inv : ∀ X : Alg G, MeasurePreserving (Exp X * ·) ν ν) : Kills ν := kills_of_casimir fun A _ _ _ π τ c _ => by
  simp only [casimir, Finset.sum_mul, map_sum]
  rw [integral_finsetSum _ fun _ _ => by exact integrable]
  exact Finset.sum_eq_zero fun i _ => integral_deriv (F := fun x => τ (diff π (𝐞 i) * π x)) (fun _ => inv _) (hasDerivAt_coeff c τ _ _) (by fun_prop) (by fun_prop)

variable (g ν) in
def weigh : Measure G := ν.withDensity fun x => .ofReal (density g x)

instance : IsFiniteMeasure (weigh g ν) := isFiniteMeasure_withDensity_ofReal (integrable (continuous_density g)).2

omit [IsFiniteMeasure ν] in
theorem integral_weigh {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : G → E) : ∫ x, F x ∂weigh g ν = ∫ x, density g x • F x ∂ν := by
  rw [weigh, integral_withDensity_eq_integral_toReal_smul (continuous_density g).measurable.ennreal_ofReal (by simp)]
  simp [density_nonneg]

theorem kills_weigh (m : ∀ᵐ x ∂ν, x ∈ cartan g) (inv : ∀ X ∈ fixed g, MeasurePreserving (Exp X * ·) ν ν) : Kills (weigh g ν) :=
    kills_of_casimir fun A _ _ _ π τ c comm => by
  obtain ⟨n, ⟨f⟩⟩ : ∃ n, Nonempty (OrthonormalBasis (Fin n) ℝ (fixed g)) := ⟨_, ⟨stdOrthonormalBasis ..⟩⟩
  refine (integral_weigh _).trans ((integral_congr_ae (m.mono fun x => radial c τ comm f)).trans ?_)
  rw [integral_finsetSum _ fun _ _ => by exact integrable]
  refine Finset.sum_eq_zero fun j _ => integral_deriv (F := fun x => density g x * τ (diff π (f j) * π x))
    (fun t => inv _ (t • f j).2) (fun x => ?_) (by fun_prop) (by fun_prop)
  simpa using (hasDerivAt_density g (f j) x).fun_mul (hasDerivAt_coeff c τ (diff π (f j)) (f j) x)

end GaussianFoundations.Motives.Induction
