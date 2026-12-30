import Gln.GaussianModel.MaassForms.Adelic.HilbertSchmidt
import Gln.GaussianModel.MaassForms.Automorphic.NewformExistence.Main

noncomputable section
namespace Automorphic.Plain.Eigen
open MeasureTheory Module.End
open scoped RealInnerProductSpace BoundedContinuousFunction
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

theorem isHilbertSchmidt_of_bounded (B : W →L[ℝ] X →ᵇ ℝ) {T : W →L[ℝ] W} (e : ∀ w, ⟪T w, T w⟫ = ∫ x, B w x * B w x ∂μ) : Maass.Adelic.IsHilbertSchmidt₃ T := by
  refine summable_of_sum_le (c := ∫ _, ‖B‖ ^ 2 ∂μ) (fun _ => sq_nonneg _) fun s => ?_
  have i (w) : Integrable (fun x => B w x * B w x) μ := (B w * B w).integrable μ
  simp only [← real_inner_self_eq_norm_sq, e]
  rw [← integral_finsetSum _ fun _ _ => i _]
  refine integral_mono (integrable_finsetSum _ fun _ _ => i _) (integrable_const _) fun x => ?_
  let l := BoundedContinuousFunction.evalCLM ℝ x ∘L B
  have n : ‖l‖ ≤ ‖B‖ := l.opNorm_le_bound B.opNorm_nonneg fun w => ((B w).norm_coe_le_norm x).trans (B.le_opNorm w)
  have b := (Maass.Adelic.someBasis W).orthonormal.sum_inner_products_le (s := s) ((InnerProductSpace.toDual ℝ W).symm l)
  simp only [real_inner_comm ((InnerProductSpace.toDual ℝ W).symm l), InnerProductSpace.toDual_symm_apply, LinearIsometryEquiv.norm_map] at b
  grw [n] at b
  simpa [l, sq] using b

theorem exists_common {V ι : Type} [AddCommGroup V] [Module ℝ V] {j : V →ₗ[ℝ] W} (inj : Function.Injective j) (d : DenseRange j) (A : ι → V →ₗ[ℝ] V)
    (s : ∀ i v w, ⟪j (A i v), j w⟫ = ⟪j v, j (A i w)⟫) (c : ∀ i j v, A i (A j v) = A j (A i v)) {o} (n : A o ≠ 0) {T : W →L[ℝ] W} (k : IsCompactOperator T)
    (e : ∀ v, T (j v) = j (A o v)) (r : ∀ w, ∃ v, j v = T w) : ∃ v, A o v ≠ 0 ∧ ∀ i, ∃ c : ℝ, A i v = c • v := by
  have y : T.toLinearMap.IsSymmetric := d.induction_on₂ (isClosed_eq (by simp only [T.coe_coe]; fun_prop) (by simp only [T.coe_coe]; fun_prop)) (by simp [e, s])
  obtain ⟨t, h, z⟩ := not_forall₂.1 ((ContinuousLinearMap.eq_zero_of_forall_hasEigenvalue_eq_zero k y).not.2 fun z => n (LinearMap.ext fun v => inj (by simp [← e, z])))
  have := ContinuousLinearMap.finite_dimensional_eigenspace k t z
  set U := eigenspace T.toLinearMap t
  have m {w} (h : w ∈ U) : ∃ v, j v = w ∧ A o v = t • v := by
    have h : T w = t • w := mem_eigenspace_iff.1 h
    obtain ⟨v, a⟩ := r (t⁻¹ • w)
    obtain rfl : j v = w := by simpa [h, z] using a
    exact ⟨v, rfl, inj (by simpa [e] using h)⟩
  obtain ⟨g, l⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 inj)
  have x (i) : ∃ S : W →L[ℝ] W, ∀ v, A o v = t • v → S (j v) = j (A i v) :=
    ⟨(j ∘ₗ A i ∘ₗ g ∘ₗ U.subtype).toContinuousLinearMap ∘L U.orthogonalProjectionOnto, fun v a => by
      have : U.starProjection (j v) = j v := U.starProjection_eq_self_iff.2 (by simp [U, e, a])
      simp [this, show g (j v) = v from congr($l v)]⟩
  choose S x using x
  have q {v} (a : A o v = t • v) (i) : A o (A i v) = t • A i v := by rw [c, a, map_smul]
  obtain ⟨w, u, n, b⟩ := Maass.Automorphic.Exists.exists_joint S (V := U) h
    (fun i _ u => by obtain ⟨v, rfl, a⟩ := m u; simp [U, x i v a, e, q a])
    (fun i _ u _ u' => by obtain ⟨v, rfl, a⟩ := m u; obtain ⟨w, rfl, b⟩ := m u'; rw [x i v a, x i w b, s])
    (fun i k _ u => by obtain ⟨v, rfl, a⟩ := m u; rw [x _ v a, x _ v a, x _ _ (q a _), x _ _ (q a _), c])
  obtain ⟨v, rfl, a⟩ := m u
  exact ⟨v, a ▸ smul_ne_zero z (by rintro rfl; simp at n), fun i => (b i).imp fun c b => inj (by rw [← x i v a, b, map_smul])⟩

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (u : V →L[ℝ] X →ᵇ ℝ)

theorem exists_completion : ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℝ W) (_ : CompleteSpace W) (j : V →L[ℝ] W) (C : ℝ),
    DenseRange j ∧ (∀ v w, ⟪j v, j w⟫ = ∫ x, u v x * u w x ∂μ) ∧ ∀ v, ∫ x, ‖u v x‖ ∂μ ≤ C * ‖j v‖ := by
  obtain ⟨W, _, _, _, L, i⟩ : ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℝ W) (_ : CompleteSpace W) (L : (X →ᵇ ℝ) →L[ℝ] W),
      ∀ v w, ⟪L v, L w⟫ = ∫ x, v x * w x ∂μ :=
    ⟨Lp ℝ 2 μ, inferInstance, inferInstance, inferInstance, BoundedContinuousFunction.toLp 2 μ ℝ, fun v w => (v.inner_toLp μ w).trans (by simp [mul_comm])⟩
  refine ⟨(L ∘L u).range.topologicalClosure, inferInstance, inferInstance, inferInstance, (L ∘L u).codRestrict _ fun v => subset_closure ⟨v, rfl⟩, ‖L 1‖,
    Subtype.dense_iff.2 (closure_mono (Set.range_subset_iff.2 fun v => ⟨_, ⟨v, rfl⟩, rfl⟩)), fun v w => i .., fun v => ?_⟩
  have k := real_inner_le_norm (L 1) (L (u v).normComp)
  rw [show ‖L (u v).normComp‖ = ‖L (u v)‖ by rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, i, i]; simp, i] at k
  exact le_trans (by simp) k

theorem exists_eigen [CompleteSpace V] {ι : Type} (inj : ∀ v, ∫ x, u v x * u v x ∂μ = 0 → v = 0) (A : ι → V →ₗ[ℝ] V)
    (s : ∀ i v w, ∫ x, u (A i v) x * u w x ∂μ = ∫ x, u v x * u (A i w) x ∂μ) (c : ∀ i j v, A i (A j v) = A j (A i v)) {o} (n : A o ≠ 0)
    {C} (p : 0 ≤ C) (b : ∀ v, ‖A o v‖ ≤ C * ∫ x, ‖u v x‖ ∂μ) : ∃ v, A o v ≠ 0 ∧ ∀ i, ∃ c : ℝ, A i v = c • v := by
  obtain ⟨W, _, _, _, j, D, d, e, l⟩ := exists_completion μ u
  have a := LinearMap.extendOfNorm_eq (f := A o) (e := j.toLinearMap) d ⟨C * D, fun v => by grw [b, l, mul_assoc]; rfl⟩
  generalize (A o).extendOfNorm j.toLinearMap = B at a
  exact exists_common (j := j.toLinearMap) ((injective_iff_map_eq_zero j).2 fun v z => inj v (by simp [← e, z])) d A (by simpa only [j.coe_coe, e]) c n (T := j ∘L B)
    (isHilbertSchmidt_of_bounded μ (T := j ∘L B) (u ∘L B) fun _ => e ..).isCompactOperator (fun v => congrArg j (a v)) fun _ => ⟨_, rfl⟩

end Automorphic.Plain.Eigen
