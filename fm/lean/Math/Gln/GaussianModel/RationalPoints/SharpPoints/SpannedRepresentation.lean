import Gln.GaussianModel.RationalPoints.Duality.Defs
import Gln.GaussianModel.RationalPoints.Height.GramMatrix

noncomputable section
namespace GaussianFoundations.Points
open Filter Topology
open scoped InnerProductSpace
variable {Z : Flow} {X H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] {u : X → H}

def spanned (u : X → H) : Submodule ℂ H := (Submodule.span ℂ (Set.range u)).topologicalClosure

instance [CompleteSpace H] : CompleteSpace (spanned u) := Submodule.topologicalClosure.completeSpace _

def toSpanned (u : X → H) (x : X) : spanned u := ⟨u x, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨x, rfl⟩)⟩

theorem dense_toSpanned (u : X → H) : Dense (Submodule.span ℂ (Set.range (toSpanned u)) : Set (spanned u)) := fun v => by
  rw [closure_subtype]
  change v.1 ∈ closure ((Submodule.map (spanned u).subtype _ : Submodule ℂ H) : Set H)
  rw [Submodule.map_span, ← Set.range_comp]; exact v.2

theorem starProjection_spanned [CompleteSpace H] (u : X → H) (x) : (spanned u).orthogonalProjectionOnto (u x) = toSpanned u x :=
  Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (toSpanned u x)

theorem isometry_ext (d : Dense (Submodule.span ℂ (Set.range u) : Set H)) (f g : H →ₗᵢ[ℂ] H') (h : ∀ x, f (u x) = g (u x)) (v) : f v = g v :=
  congr($(ContinuousLinearMap.ext_on (f := f.toContinuousLinearMap) (g := g.toContinuousLinearMap) d (Set.forall_mem_range.2 h)) v)

theorem inner_ext (d : Dense (Submodule.span ℂ (Set.range u) : Set H)) {v w : H} (h : ∀ x, ⟪v, u x⟫_ℂ = ⟪w, u x⟫_ℂ) : v = w :=
  ext_inner_right ℂ fun y => congr($(ContinuousLinearMap.ext_on (f := innerSL ℂ v) (g := innerSL ℂ w) d (Set.forall_mem_range.2 h)) y)

theorem isometry_real (f : H →ₗᵢ[ℂ] H') (r : ℝ) (v) : f (r • v) = r • f v := f.toLinearMap.map_smul_of_tower r v
theorem equiv_real (f : H ≃ₗᵢ[ℂ] H') (r : ℝ) (v) : f (r • v) = r • f v := isometry_real f.toLinearIsometry r v
theorem sqrt_exp_pos (z : Z) : 0 < √(Z.exp z) := Real.sqrt_pos.2 (Z.exp_pos z)

theorem inner_real_real (r s : ℝ) (v w : H) : ⟪r • v, s • w⟫_ℂ = (r * s : ℝ) * ⟪v, w⟫_ℂ := by
  simp only [← Complex.coe_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]; push_cast; ring

theorem exists_rep_of_spanning_family [CompleteSpace H] (d : Dense (Submodule.span ℂ (Set.range u) : Set H)) (T : Z → X → X)
    (inner : ∀ z x y, ⟪u (T z x), u (T z y)⟫_ℂ = Z.exp z * ⟪u x, u y⟫_ℂ) (one : ∀ x, T 1 x = x) (mul : ∀ z z' x, T z' (T z x) = T (z * z') x)
    (cont : ∀ x, Tendsto (fun z => u (T z x)) (𝓝 1) (𝓝 (u x))) : ∃ R : UnitaryFlowRepresentation Z H, ∀ z x, u (T z x) = √(Z.exp z) • R.U z (u x) := by
  choose f e using fun z => Height.exists_isometry (v := fun x => (√(Z.exp z))⁻¹ • u (T z x)) d fun x y => by
    rw [inner_real_real, inner, ← mul_inv, Real.mul_self_sqrt (Z.exp_pos z).le]; simp [(Z.exp_pos z).ne']
  have o : ∀ v, f 1 v = v := isometry_ext d _ .id (by simp [e, one])
  have m z z' : ∀ v, f (z * z') v = f z' (f z v) := isometry_ext d _ ((f z').comp (f z)) fun x => by
    simp [e, isometry_real, mul, Real.sqrt_mul (Z.exp_pos z).le, smul_smul, mul_comm]
  have c v : Tendsto (f · v) (𝓝 1) (𝓝 v) := by
    refine d.induction (P := fun v => Tendsto (f · v) (𝓝 1) (𝓝 v)) (fun v h => ?_)
      ((LipschitzWith.uniformEquicontinuous (fun z v => f z v) 1 fun z => (f z).lipschitz).equicontinuous.isClosed_setOfPred_tendsto continuous_id) v
    induction h using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨x, rfl⟩ := h
      simpa [e] using ((Z.continuous_exp.tendsto 1).sqrt.inv₀ (by simp)).smul (cont x)
    | zero => simp
    | add _ _ _ _ a b => simpa using a.add b
    | smul c _ _ a => simpa using a.const_smul c
  have s z : Function.Surjective (f z) := fun v => ⟨f z⁻¹ v, by simp [← m, o]⟩
  refine ⟨⟨fun z => .ofSurjective (f z) (s z), m, fun v => continuous_iff_continuousAt.2 fun z => ?_⟩,
    fun z x => by simp [e, (sqrt_exp_pos z).ne']⟩
  simpa [ContinuousAt, Function.comp_def, ← m] using (c (f z v)).comp ((continuous_const_mul z⁻¹).tendsto' z 1 (by simp))

end GaussianFoundations.Points
