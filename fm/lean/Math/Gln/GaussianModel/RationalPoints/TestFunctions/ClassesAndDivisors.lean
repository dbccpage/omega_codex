import Gln.GaussianModel.RationalPoints.TestFunctions.Basic
import Gln.GaussianModel.RationalPoints.TestFunctions.FiniteClassAlgebra

noncomputable section
namespace GaussianFoundations.Points.Tests
open scoped Matrix.Norms.Frobenius
variable {ι : Type} [Fintype ι]

scoped instance instContinuousENormMatrixComplex : ContinuousENorm (Matrix ι ι ℂ) := SeminormedAddGroup.toContinuousENorm
scoped instance instPseudoMetrizableSpaceMatrixComplex : TopologicalSpace.PseudoMetrizableSpace (Matrix ι ι ℂ) := inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (ι → ι → ℂ))

end GaussianFoundations.Points.Tests

namespace GaussianFoundations.Zeros
open Filter Topology MeasureTheory Set Points Tests
open Complex (I)
open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace
variable {Z : Flow} {S : Spectrum Z} {α : Type*} {l : Filter α} {f g ψ φ : Z → ℝ} {F : α → Z → ℝ} {a a' b b' : ℝ}

namespace URep
variable (σ : URep Z) (t : ℝ)

def root : ℝ := ‖(1 : Matrix σ.ι σ.ι ℂ)‖

theorem root_nonneg : 0 ≤ σ.root := norm_nonneg _
theorem root_sq : σ.root ^ 2 = σ.dim := Complex.ofReal_injective ((trace_star_mul _).symm.trans (by simp))

@[fun_prop] theorem continuous_twist : Continuous (σ.twist t) := Continuous.smul (f := fun z => Complex.exp (t * Z.pos z * I)) (by fun_prop) σ.continuous

theorem norm_twist (z) : ‖σ.twist t z‖ = σ.root := by simpa [twist_apply, norm_smul, Complex.norm_exp, root] using σ.norm_hom_mul z 1

theorem norm_sqrt_twist (z) : ‖√(Z.exp z) • σ.twist t z‖ = σ.root * √(Z.exp z) := by
  rw [norm_smul_of_nonneg (Real.sqrt_nonneg _), norm_twist, mul_comm]

theorem integrable_twist (h : Rough f) : Integrable fun z => f z • √(Z.exp z) • σ.twist t z :=
  h.integrable_sqrt (Z.continuous_exp.sqrt.smul (σ.continuous_twist t)).aestronglyMeasurable fun z => (σ.norm_sqrt_twist t z).le

theorem hat_rough (h : Rough f) : σ.hat (1 / 2 + t * I) f = ∫ z, f z • √(Z.exp z) • σ.twist t z := by
  ext i j
  refine .trans ?_ ((Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.integral_comp_comm (σ.integrable_twist t h))
  refine integral_congr_ae (.of_forall fun z => ?_)
  change _ * _ * _ = f z • √(Z.exp z) • (Complex.exp (t * Z.pos z * I) * σ.hom z i j)
  simp only [sqrt_exp, Complex.real_smul, add_mul, Complex.exp_add]; push_cast; ring_nf

theorem map_hat (h : Rough f) (ℓ : Matrix σ.ι σ.ι ℂ →ₗ[ℝ] ℝ) : (Integrable fun z => f z * (√(Z.exp z) * ℓ (σ.twist t z))) ∧
    ∫ z, f z * (√(Z.exp z) * ℓ (σ.twist t z)) = ℓ (σ.hat (1 / 2 + t * I) f) := by
  simp only [← smul_eq_mul (α := ℝ), ← map_smul, σ.hat_rough t h]
  exact ⟨ℓ.toContinuousLinearMap.integrable_comp (σ.integrable_twist t h), ℓ.toContinuousLinearMap.integral_comp_comm (σ.integrable_twist t h)⟩

theorem hat_add_rough (h : Rough f) (k : Rough g) : σ.hat (1 / 2 + t * I) (f + g) = σ.hat (1 / 2 + t * I) f + σ.hat (1 / 2 + t * I) g := by
  simp only [σ.hat_rough t h, σ.hat_rough t k, σ.hat_rough t (h.add k), Pi.add_apply, add_smul]
  exact integral_add (σ.integrable_twist t h) (σ.integrable_twist t k)

theorem hat_sum_rough {s : Finset α} (h : ∀ i, Rough (F i)) : σ.hat (1 / 2 + t * I) (∑ i ∈ s, F i) = ∑ i ∈ s, σ.hat (1 / 2 + t * I) (F i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s _ ih => rw [Finset.sum_cons, Finset.sum_cons, σ.hat_add_rough t (h i) (.sum fun i _ => h i), ih]

theorem hat_shift_rough (h : Test f) (u) : σ.hat (1 / 2 + t * I) (Z.shift u f) = √(Z.exp u) • (σ.hat (1 / 2 + t * I) f * σ.twist t u) := by
  rw [σ.hat_rough t h.rough, σ.hat_rough t (h.shift u).rough, ← integral_mul_right_eq_self _ u,
    ← integral_mul_const_of_integrable (σ.integrable_twist t h.rough), ← integral_smul]
  congr 1; ext1 z
  simp only [Flow.shift, mul_inv_cancel_right, Z.exp_mul, Real.sqrt_mul (Z.exp_pos z).le, map_mul, smul_mul_assoc]; module

theorem hat_conv_rough (h : Rough f) (k : Rough g) (c : Rough (conv f g)) :
    σ.hat (1 / 2 + t * I) (conv f g) = σ.hat (1 / 2 + t * I) f * σ.hat (1 / 2 + t * I) g := by
  let T (f : Z → ℝ) (z) := f z • √(Z.exp z) • σ.twist t z
  have i := (measurePreserving_div_prod volume volume).integrable_comp_of_integrable ((σ.integrable_twist t h).mul_prod (σ.integrable_twist t k))
  rw [σ.hat_rough t h, σ.hat_rough t k, σ.hat_rough t c, ← integral_const_mul_of_integrable (σ.integrable_twist t k)]
  refine .trans ?_ ((integral_integral_swap (f := fun x y => T f (x / y) * T g y) i).trans ?_) <;> congr 1 <;> ext1 x
  · rw [conv, ← integral_smul_const]
    congr 1; ext1 y
    simp only [T, smul_mul_smul_comm, ← map_mul, ← Real.sqrt_mul (Z.exp_pos _).le, ← Z.exp_mul, div_eq_mul_inv, inv_mul_cancel_right]
  · rw [integral_div_right_eq_self (fun z => T f z * T g x)]; exact integral_mul_const_of_integrable (σ.integrable_twist t h)

end URep

namespace Spectrum

@[simp] theorem cls_zero : S.cls 0 = 0 := funext fun _ => URep.hat_zero ..
@[simp] theorem cls_smul (c : ℝ) (f) : S.cls (c • f) = c • S.cls f := funext fun _ => URep.hat_smul ..
@[simp] theorem cls_neg (f) : S.cls (-f) = -S.cls f := funext fun _ => URep.hat_neg ..
@[simp] theorem cls_adj (f) : S.cls (Z.adj f) = star (S.cls f) := funext fun _ => URep.hat_transpose' ..
theorem cls_add_rough (h : Rough f) (k : Rough g) : S.cls (f + g) = S.cls f + S.cls g := funext fun _ => URep.hat_add_rough _ _ h k
theorem cls_add (h : Test f) (k : Test g) : S.cls (f + g) = S.cls f + S.cls g := cls_add_rough h.rough k.rough
theorem cls_sub (h : Test f) (k : Test g) : S.cls (f - g) = S.cls f - S.cls g := by simp [sub_eq_add_neg, cls_add h k.neg]
theorem cls_shift (h : Test f) (z) : S.cls (Z.shift z f) = √(Z.exp z) • (S.cls f * S.unit z) := funext fun _ => URep.hat_shift_rough _ _ h z

theorem cls_conv (h : Rough f) (k : Rough g) (c : Rough (conv f g)) : S.cls (conv f g) = S.cls f * S.cls g :=
  funext fun _ => URep.hat_conv_rough _ _ h k c

theorem tendsto_cls (h : Converges l F f) (π) : Tendsto (fun i => S.cls (F i) π) l (𝓝 (S.cls f π)) := by
  simp only [cls, URep.hat_rough _ _ (h.test _).rough, URep.hat_rough _ _ h.lim.rough]
  exact h.tendsto_integral (Z.continuous_exp.sqrt.smul (π.rep.continuous_twist _)).aestronglyMeasurable fun z =>
    (π.rep.norm_sqrt_twist _ z).trans_le (mul_le_mul_of_nonneg_left (by nlinarith [Real.sq_sqrt (Z.exp_pos z).le]) π.rep.root_nonneg)

open Classical in
def trunc (s : Finset S.Zero) : S.Mat →ₗ[ℝ] S.Mat := ∑ π ∈ s, .single ℝ _ π ∘ₗ .proj π

open Classical in
theorem trunc_apply (s) (x : S.Mat) (π) : trunc s x π = if π ∈ s then x π else 0 := by simp [trunc, Finset.sum_pi_single]

theorem map_cls (h : Rough f) (ℓ : S.Mat →ₗ[ℝ] ℝ) (s) : (Integrable fun z => f z * (√(Z.exp z) * ℓ (trunc s (S.unit z)))) ∧
    ∫ z, f z * (√(Z.exp z) * ℓ (trunc s (S.unit z))) = ℓ (trunc s (S.cls f)) := by
  classical
  have := fun π : S.Zero => π.rep.map_hat π.t h (ℓ ∘ₗ .single ℝ (fun π : S.Zero => Matrix π.rep.ι π.rep.ι ℂ) π)
  simp only [trunc, LinearMap.sum_apply, map_sum, Finset.mul_sum]
  exact ⟨integrable_finsetSum _ fun π _ => (this π).1, (integral_finsetSum _ fun π _ => (this π).1).trans (Finset.sum_congr rfl fun π _ => (this π).2)⟩

theorem cls_mem_reals (h : Rough f) : S.cls f ∈ S.reals := fun s => by
  obtain ⟨y, m, e⟩ : trunc s (S.cls f) ∈ S.combinations.map (trunc s) := (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun ℓ m => by
    simp [← (map_cls h ℓ s).2, fun z => (Submodule.mem_dualAnnihilator ℓ).1 m _ (Submodule.mem_map_of_mem (unit_mem z))]
  exact ⟨y, m, fun π m => by simpa [trunc_apply, m] using congrFun e π⟩

namespace FinTest
@[simp] protected theorem zero : S.FinTest 0 := ⟨.zero, by simp⟩
theorem mem (h : S.FinTest f) : S.cls f ∈ S.finiteClasses := ⟨h.finite, cls_mem_reals h.test.rough⟩
theorem val_classOf (h : S.FinTest f) : (S.classOf f).val = S.cls f := congrArg N.val (dite_eq_left h.mem)
theorem of_eq (h : Test f) {x : S.N} (e : S.cls f = x.val) : S.FinTest f := ⟨h, e ▸ x.finite⟩
protected theorem add (h : S.FinTest f) (k : S.FinTest g) : S.FinTest (f + g) := ⟨h.1.add k.1, cls_add h.1 k.1 ▸ (add_mem h.mem k.mem).1⟩
protected theorem neg (h : S.FinTest f) : S.FinTest (-f) := ⟨h.1.neg, by simpa using h.2⟩
protected theorem sub (h : S.FinTest f) (k : S.FinTest g) : S.FinTest (f - g) := h.add k.neg
protected theorem smul (h : S.FinTest f) (c : ℝ) : S.FinTest (c • f) := ⟨h.1.smul c, h.2.subset (by simp +contextual)⟩
protected theorem sum {s : Finset α} (h : ∀ i ∈ s, S.FinTest (F i)) : S.FinTest (∑ i ∈ s, F i) := Finset.sum_induction F S.FinTest (fun _ _ => .add) .zero h
protected theorem shift (h : S.FinTest f) (z) : S.FinTest (Z.shift z f) := ⟨h.1.shift z, h.2.subset fun π n e => n (by simp [cls_shift h.1, e])⟩
protected theorem adj (h : S.FinTest f) : S.FinTest (Z.adj f) := ⟨h.1.adj, by simpa using h.2⟩
theorem principal (h : S.FinTest f) (e : S.classOf f = 0) : S.Principal f := ⟨h.1, by rw [← h.val_classOf, e, N.val_zero]⟩

theorem pair_eq (h : S.FinTest f) (k : S.FinTest g) : S.pair f g = ⟪S.classOf f, S.classOf g⟫ := by
  simp [pair, N.inner_eq, N.τ_apply, h.val_classOf, k.val_classOf]

theorem energy_eq (h : S.FinTest f) : S.energy f = ‖S.classOf f‖ ^ 2 := (h.pair_eq h).trans (real_inner_self_eq_norm_sq _)
theorem eval_eq (h : S.FinTest f) (z) : S.eval f z = (S.classOf f).eval z := by simp [eval, N.eval, N.τ_apply, N.shift_apply, h.val_classOf]
end FinTest

namespace Principal
@[simp] protected theorem zero : S.Principal 0 := ⟨.zero, cls_zero⟩
protected theorem add (h : S.Principal f) (k : S.Principal g) : S.Principal (f + g) := ⟨h.1.add k.1, by simp [cls_add h.1 k.1, h.2, k.2]⟩
protected theorem neg (h : S.Principal f) : S.Principal (-f) := ⟨h.1.neg, by simp [h.2]⟩
protected theorem sub (h : S.Principal f) (k : S.Principal g) : S.Principal (f - g) := h.add k.neg
protected theorem smul (h : S.Principal f) (c : ℝ) : S.Principal (c • f) := ⟨h.1.smul c, by simp [h.2]⟩

protected theorem sum {s : Finset α} (h : ∀ i ∈ s, S.Principal (F i)) : S.Principal (∑ i ∈ s, F i) :=
  Finset.sum_induction F S.Principal (fun _ _ => .add) .zero h

protected theorem shift (h : S.Principal f) (z) : S.Principal (Z.shift z f) := ⟨h.1.shift z, by simp [cls_shift h.1, h.2]⟩
protected theorem adj (h : S.Principal f) : S.Principal (Z.adj f) := ⟨h.1.adj, by simp [h.2]⟩
protected theorem energy (h : S.Principal f) : S.energy f = 0 := by simp [energy, pair, h.2]
protected theorem eval (h : S.Principal f) (z) : S.eval f z = 0 := by simp [eval, h.2]
theorem fin (h : S.Principal f) : S.FinTest f := ⟨h.1, by simp [h.2]⟩
protected theorem classOf (h : S.Principal f) : S.classOf f = 0 := N.ext (h.fin.val_classOf.trans h.2)
end Principal

@[simp] theorem classOf_zero : S.classOf 0 = 0 := Principal.zero.classOf

theorem classOf_add (h : S.FinTest f) (k : S.FinTest g) : S.classOf (f + g) = S.classOf f + S.classOf g :=
  N.ext (by simp [h.val_classOf, k.val_classOf, (h.add k).val_classOf, cls_add h.1 k.1])

theorem classOf_sub (h : S.FinTest f) (k : S.FinTest g) : S.classOf (f - g) = S.classOf f - S.classOf g :=
  N.ext (by simp [h.val_classOf, k.val_classOf, (h.sub k).val_classOf, cls_sub h.1 k.1])

theorem classOf_smul (h : S.FinTest f) (c : ℝ) : S.classOf (c • f) = c • S.classOf f := N.ext (by simp [h.val_classOf, (h.smul c).val_classOf])

theorem classOf_sum {s : Finset α} (h : ∀ i ∈ s, S.FinTest (F i)) : S.classOf (∑ i ∈ s, F i) = ∑ i ∈ s, S.classOf (F i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s n ih => rw [Finset.forall_mem_cons] at h; rw [Finset.sum_cons, Finset.sum_cons, classOf_add h.1 (.sum h.2), ih h.2]

theorem classOf_shift (h : S.FinTest f) (z) : S.classOf (Z.shift z f) = N.shift z (S.classOf f) :=
  N.ext (by simp [h.val_classOf, (h.shift z).val_classOf, cls_shift h.1, N.shift_apply])

theorem classOf_adj (h : S.FinTest f) : S.classOf (Z.adj f) = star (S.classOf f) := N.ext (by simp [h.val_classOf, h.adj.val_classOf])

namespace Divisor
theorem smooth (h : S.Divisor ψ) : Smooth ψ := ⟨h.1.1, h.2⟩
theorem test (h : S.Divisor ψ) : Test ψ := h.1.1
theorem profile (h : S.Divisor ψ) : Profile ψ := h.smooth.profile
@[simp] protected theorem zero : S.Divisor 0 := ⟨.zero, le_rfl⟩
protected theorem add (h : S.Divisor φ) (k : S.Divisor ψ) : S.Divisor (φ + ψ) := ⟨h.1.add k.1, add_nonneg h.2 k.2⟩
protected theorem smul (h : S.Divisor ψ) {c : ℝ} (p : 0 ≤ c) : S.Divisor (c • ψ) := ⟨h.1.smul c, smul_nonneg p h.2⟩
protected theorem sum {s : Finset α} (h : ∀ i ∈ s, S.Divisor (F i)) : S.Divisor (∑ i ∈ s, F i) := Finset.sum_induction F S.Divisor (fun _ _ => .add) .zero h
protected theorem shift (h : S.Divisor ψ) (z) : S.Divisor (Z.shift z ψ) := ⟨h.1.shift z, fun x => h.2 (x * z⁻¹)⟩
protected theorem adj (h : S.Divisor ψ) : S.Divisor (Z.adj ψ) := ⟨h.1.adj, h.smooth.adj.2⟩
end Divisor

theorem Principal.margin (h : S.Principal f) : S.Margin f 0 0 := ⟨0, .zero, by simp, by simp, fun _ => ⟨0, .zero, le_rfl, rfl, by simpa⟩⟩

namespace Margin
theorem mono (h : S.Margin f a a') (le : a ≤ b) (le' : a' ≤ b') : S.Margin f b b' := let ⟨m, p, x, y, h⟩ := h; ⟨m, p, x.trans le, y.trans le', h⟩
theorem nonneg (h : S.Margin f a a') : 0 ≤ a ∧ 0 ≤ a' := let ⟨_, p, x, y, _⟩ := h; ⟨p.mass_nonneg.trans x, p.comass_nonneg.trans y⟩
theorem test (h : S.Margin f a a') : Test f := let ⟨_, _, _, _, h⟩ := h; let ⟨_, s, _, _, p⟩ := h 1; by simpa using p.1.sub s.1

protected theorem add (h : S.Margin f a a') (k : S.Margin g b b') : S.Margin (f + g) (a + b) (a' + b') := by
  obtain ⟨m, p, x, y, h⟩ := h; obtain ⟨m', p', x', y', k⟩ := k
  refine ⟨_, p.add p', by linarith [p.mass_add p'], by linarith [p.comass_add p'], fun z => ?_⟩
  obtain ⟨u, s, l, e, h⟩ := h z; obtain ⟨u', s', l', e', k⟩ := k z
  exact ⟨_, s.add s', add_le_add l l', by simp [e, e'], add_add_add_comm f u g u' ▸ h.add k⟩

protected theorem smul (h : S.Margin f a a') {c : ℝ} (p : 0 ≤ c) : S.Margin (c • f) (c * a) (c * a') :=
  let ⟨m, q, x, y, h⟩ := h
  ⟨_, q.smul p, by grw [Rules.mass_smul, x], by grw [Rules.comass_smul, y], fun z =>
    let ⟨u, s, l, e, h⟩ := h z; ⟨_, s.smul p, smul_le_smul_of_nonneg_left l p, by simp [e], smul_add c f u ▸ h.smul c⟩⟩

protected theorem sum {s : Finset α} {a a' : α → ℝ} (h : ∀ i ∈ s, S.Margin (F i) (a i) (a' i)) :
    S.Margin (∑ i ∈ s, F i) (∑ i ∈ s, a i) (∑ i ∈ s, a' i) := by
  induction s using Finset.cons_induction with
  | empty => exact Principal.zero.margin
  | cons i s n ih => rw [Finset.forall_mem_cons] at h; simpa only [Finset.sum_cons] using h.1.add (ih h.2)

protected theorem adj (h : S.Margin f a a') : S.Margin (Z.adj f) a' a :=
  let ⟨m, q, x, y, h⟩ := h
  ⟨_, q.adj, by simpa, by simpa, fun z => let ⟨u, s, l, e, h⟩ := h z⁻¹
    ⟨_, s.adj, fun x => mul_le_mul_of_nonneg_left (l _) (inv_pos.2 (Z.exp_pos x)).le, mul_eq_zero_of_right _ e,
      (congrArg S.Principal (transpose_add f u)).mp h.adj⟩⟩

protected theorem shift (h : S.Margin f a a') (z) : S.Margin (Z.shift z f) a (Z.exp z * a') :=
  let ⟨m, q, x, y, h⟩ := h
  ⟨_, q.shift z, by simpa, by simpa [Z.exp_pos], fun x => let ⟨u, s, l, e, h⟩ := h (x * z⁻¹); ⟨_, s.shift z, fun _ => l _, e, h.shift z⟩⟩

protected theorem congr (h : S.Margin f a a') (k : Test g) (e : S.cls f = S.cls g) : S.Margin g a a' := by
  simpa using h.add (Principal.margin ⟨k.sub h.test, by simp [cls_sub k h.test, e]⟩)

end Margin
end Spectrum
end GaussianFoundations.Zeros
