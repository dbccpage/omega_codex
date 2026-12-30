import Gln.GaussianModel.Foundations.Laurent.Clifford.ConjugateFunctions
import Gln.GaussianModel.Foundations.Laurent.Clifford.TensorSquareSymbol

namespace GaussianFoundations.Laurent.Clifford
open GaussianFoundations.Lie TensorProduct
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [IsLie G] {j : Irrep G → ℂ}
  {ι V : Type} [Fintype ι] [AddCommGroup V] [Module ℝ V] (e : OrthonormalBasis ι ℝ (Alg G)) (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (J : Alg G →ₗ[ℝ] V →ₗ[ℝ] V)

theorem sum_inner_smul {W : Type*} [AddCommGroup W] [Module ℝ W] (f : Alg G →ₗ[ℝ] W) (u) : ∑ p, ⟪u, e p⟫ • f (e p) = f u := by
  simpa [real_inner_comm] using congrArg f (e.sum_repr' u)

theorem double_bracket {A : Type*} [Ring A] [Algebra ℝ A] [Nontrivial A] (J : Alg G →ₗ[ℝ] A) {S : Alg G → Alg G} (s : S.Surjective)
    (c : ∀ u w, J u * J w + J w * J u = (-2 * ⟪u, S w⟫) • 1) (l : ∀ u, ∑ p, J (e p) * J ⁅u, e p⁆ = (-2 : ℝ) • J u) (X v w : Alg G) :
    ⁅X, ⁅v, S w⁆⁆ = ⟪w, X⟫ • v - ⟪v, X⟫ • w := by
  have t (u v w) : J u * J v * J w - J w * (J u * J v) = (2 : ℝ) • (⟪u, S w⟫ • J v - ⟪v, S w⟫ • J u) := calc
    _ = J u * (J v * J w + J w * J v) - (J u * J w + J w * J u) * J v := by noncomm_ring
    _ = _ := by rw [c, c, mul_smul_one, smul_one_mul]; module
  have m (u w : Alg G) : J ⁅u, S w⁆ = -(J u * J w) - ⟪u, S w⟫ • 1 := by
    have a : ∑ p, ⟪e p, S w⟫ • J ⁅u, e p⁆ = J ⁅u, S w⁆ := by simpa [real_inner_comm] using sum_inner_smul e (J ∘ₗ LieAlgebra.ad ℝ _ u) (S w)
    have b : ∑ p, ⟪⁅u, e p⁆, S w⟫ • J (e p) = -J ⁅u, S w⁆ := by
      simp only [real_inner_comm (S w), ← inner_lie, sum_inner_smul, ← map_neg, lie_skew]
    have := Finset.sum_congr (s₁ := .univ) rfl fun p _ => t (e p) ⁅u, e p⁆ w
    simp only [Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.sum_mul, ← Finset.mul_sum, l, a, b, smul_mul_assoc, mul_smul_comm] at this
    linear_combination (norm := module) (-4⁻¹ : ℝ) • this + (2⁻¹ : ℝ) • c u w
  refine (injective_iff_map_eq_zero J).2 (fun u z => ext_inner_right ℝ (s.forall.2 fun w => by simpa [z] using (c u w).symm)) ?_
  obtain ⟨u, rfl⟩ := s X
  have a := c ⁅v, S w⁆ u
  rw [← lie_skew, map_neg, m]
  simp only [m, mul_sub, sub_mul, mul_smul_one, smul_one_mul, neg_mul, mul_neg, map_sub, map_smul] at a ⊢
  linear_combination (norm := module) (2⁻¹ : ℝ) • a - (2⁻¹ : ℝ) • t v w u

noncomputable def first (v w : V) : Alg G := ∑ p, B (J (e p) v) w • e p

noncomputable def second (v w : V) : Alg G ⊗[ℝ] Alg G := ∑ p, ∑ q, B (J (e p) v) (J (e q) w) • e p ⊗ₜ e q

noncomputable def metric (v : V) : Alg G →ₗ[ℝ] Alg G := ∑ p, (B (J (e p) v) ∘ₗ J.flip v).smulRight (e p)

theorem inner_first (u v w) : ⟪u, first e B J v w⟫ = B (J u v) w := by
  simpa [first, inner_sum, inner_smul_right, mul_comm] using sum_inner_smul e (B.flip w ∘ₗ J.flip v) u

theorem inner_smul_tensor (S T : Alg G ⊗[ℝ] Alg G) (r : ℝ) : ⟪S, r • T⟫ = r * ⟪S, T⟫ := inner_smul_right S T r

theorem inner_second (u u' v w) : ⟪u ⊗ₜ[ℝ] u', second e B J v w⟫ = B (J u v) (J u' w) := by
  rw [← sum_inner_smul e J u, ← sum_inner_smul e J u', second, Finset.sum_comm]
  simp [inner_sum, inner_smul_tensor, Finset.mul_sum, mul_comm, mul_left_comm]
  simp only [mul_assoc]

theorem inner_metric (u u' v) : ⟪u, metric e B J v u'⟫ = B (J u v) (J u' v) := by simp [← inner_first e B J u, metric, first]

namespace Conjugates
variable {e B J} (c : Conjugates j e B J)
include c

theorem eq' (ρ : Irrep G) (v w) :
    act ρ.hom (second e B J v w) + (1 + j ρ) • diff ρ.hom (first e B J v w) + j ρ • diff ρ.hom (first e B J w v) + B v w • (j ρ * (1 + j ρ)) • 1 = 0 := by
  simpa [first, second, c.symm v] using c.eq ρ v w

theorem star_act (ρ : Irrep G) (v w) : star (act ρ.hom (second e B J v w)) = act ρ.hom (second e B J w v) := by
  rw [second, Finset.sum_comm]; simp [second, c.symm (J _ v)]

theorem second_self (v) : second e B J v v = ∑ p, e p ⊗ₜ metric e B J v (e p) :=
  Finset.sum_congr rfl fun p _ => by simp [metric, tmul_sum, c.symm (J (e p) v)]

variable (z : Subgroup.center G = ⊥) (t : Towers G j)
include z t

theorem real (ρ) : (j ρ).im = 0 := by
  obtain ⟨v, u⟩ := c.unit
  have a : ((trace ρ).map (act ρ.hom (second e B J v v))).im = 0 := Complex.conj_eq_iff_im.1 (((trace ρ).map_star _).symm.trans (by rw [c.star_act]))
  have := congr(((trace ρ).map $(c.eq' ρ v v)).im)
  simp [trace_diff z, a, u, Trace.one] at this
  nlinarith [t.re_nonneg ρ]

theorem first_swap (v w) : first e B J w v = -first e B J v w := eq_neg_of_add_eq_zero_left <| eq_zero_of_diff fun ρ => by
  have a := congrArg star (c.eq' ρ w v)
  simp only [star_add, star_mul', star_smul, c.star_act, star_diff_hom, star_one, star_zero, star_trivial (B w v),
    show star (j ρ) = j ρ from Complex.conj_eq_iff_im.2 (c.real z t ρ)] at a
  refine (smul_eq_zero_iff_right (Complex.ne_zero_of_re_pos (s := 1 + 2 * j ρ) (by simp; linarith [t.re_nonneg ρ]))).1 ?_
  rw [c.symm] at a
  rw [map_add]
  linear_combination (norm := module) c.eq' ρ v w - a

theorem skew (u v w) : B (J u v) w = -B v (J u w) := by
  rw [← inner_first e, c.first_swap z t, inner_neg_right, inner_first, c.symm]

theorem quadratic (ρ : Irrep G) (v w) : act ρ.hom (second e B J v w) = -diff ρ.hom (first e B J v w) - B v w • (j ρ * (1 + j ρ)) • 1 := by
  have := c.eq' ρ v w
  rw [c.first_swap z t v w, map_neg] at this
  linear_combination (norm := module) this

theorem bracket (u v w) : ∑ p, B (J (e p) v) (J ⁅u, e p⁆ w) + 2 * B (J u v) w = 0 := by
  have : ∑ p, ∑ q, B (J (e p) v) (J (e q) w) • ⁅e p, e q⁆ + (2 : ℝ) • first e B J v w = 0 := eq_zero_of_diff fun ρ => calc
    _ = act ρ.hom (second e B J v w) - star (act ρ.hom (second e B J v w)) + (2 : ℝ) • diff ρ.hom (first e B J v w) := by
      simp [second, diff_lie ρ.continuous, smul_sub]
    _ = 0 := by rw [c.star_act, c.quadratic z t, c.quadratic z t, c.first_swap z t v w, map_neg, c.symm]; module
  have a (X) := sum_inner_smul e J ⁅u, X⁆
  simpa [← a, inner_add_right, inner_sum, inner_smul_right, inner_first, inner_lie, mul_comm] using congr(⟪u, $this⟫)

variable {o : V} (unit : B o o = 1)
include unit

theorem scalar (ρ : Irrep G) : act ρ.hom (second e B J o o) = -((j ρ * (1 + j ρ)) • 1) := by
  have : first e B J o o = 0 := by linear_combination (norm := module) (2⁻¹ : ℝ) • c.first_swap z t o o
  simp [c.quadratic z t, this, unit]

theorem casimir (ρ : Irrep G) : ∑ p, diff ρ.hom (e p) * diff ρ.hom (metric e B J o (e p)) = -((j ρ * (1 + j ρ)) • 1) := by
  simp [← c.scalar z t unit, c.second_self]

theorem clifford (u u' v w) : B (J u v) (J u' w) + B (J u' v) (J u w) = 2 * ⟪u, metric e B J o u'⟫ * B v w := by
  have := symbol (T := second e B J v w + second e B J w v - (2 * B v w) • second e B J o o) (fun ρ => by
    rw [map_sub, map_add, map_smul, c.scalar z t unit, c.quadratic z t, c.quadratic z t, c.first_swap z t v w, map_neg, c.symm w]; module) u u'
  simp only [inner_sub_right, inner_add_right, inner_smul_tensor, inner_second] at this
  rw [c.symm (J u w), c.symm (J u' w), c.symm (J u' o)] at this
  rw [inner_metric]; linarith

theorem metric_Ad (g u) : metric e B J o (Ad g u) = Ad g (metric e B J o u) := ext_inner_left ℝ fun w => by
  obtain ⟨w, rfl⟩ : ∃ x, Ad g x = w := ⟨_, Ad_Ad_inv g w⟩
  let f := TensorProduct.map (Ad g).toLinearMap (Ad g).toLinearMap
  have a (ρ : Irrep G) (T) : act ρ.hom (f T) = ρ.hom g * act ρ.hom T * ρ.hom g⁻¹ := TensorProduct.inductionOn T
    (fun X Y => by simp [f, diff_Ad ρ.continuous, mul_assoc]; simp [← mul_assoc (ρ.hom g⁻¹), ← map_mul]) fun _ _ a b => by simp [a, b, mul_add, add_mul]
  have b (u w T) : ⟪Ad g u ⊗ₜ[ℝ] Ad g w, f T⟫ = ⟪u ⊗ₜ[ℝ] w, T⟫ := TensorProduct.inductionOn T (by simp [f]) fun _ _ a b => by simp [a, b, inner_add_right]
  have := symbol (T := f (second e B J o o) - second e B J o o) (fun ρ => by simp [a, c.scalar z t unit, ← map_mul]) (Ad g u) (Ad g w)
  simp only [inner_sub_right, b, inner_second, inner_Ad, inner_metric] at this ⊢
  linarith [c.symm (J u o) (J w o), c.symm (J (Ad g u) o) (J (Ad g w) o)]

theorem metric_lie (X u : Alg G) : metric e B J o ⁅X, u⁆ = ⁅X, metric e B J o u⁆ :=
  ((metric e B J o).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_Ad X u)).unique <| by
    simpa [Function.comp_def, c.metric_Ad z t unit] using hasDerivAt_Ad X (metric e B J o u)

theorem generates (N : Subgroup G) [N.Normal] (k : IsClosed (N : Set G)) (h : ∀ u, Exp (metric e B J o u) ∈ N) : ∀ g, g ∈ N :=
  Irrep.eq_top N k fun ρ n => t.trivial ρ <| by
    have (u : Alg G) : diff ρ.hom (metric e B J o u) = 0 := (diff_eq_zero ρ.continuous).2 fun s => n _ (by simpa using h (s • u))
    simpa [this, Complex.ne_zero_of_re_pos (s := 1 + j ρ) (by simp; linarith [t.re_nonneg ρ])] using c.casimir z t unit ρ

theorem metric_injective : Function.Injective (metric e B J o) := by
  let N : Subgroup G :=
    { carrier := {g | ∀ u, metric e B J o u = 0 → Ad g u = u}
      one_mem' := by simp
      mul_mem' := fun a b u h => by rw [Ad_mul, b u h, a u h]
      inv_mem' := fun a u h => (congrArg _ (a u h).symm).trans (Ad_inv_Ad ..) }
  have : N.Normal := ⟨fun n a g u h => by rw [Ad_mul, Ad_mul, a _ (by simp [c.metric_Ad z t unit, h]), Ad_Ad_inv]⟩
  have := c.generates z t unit N
    (show IsClosed {g | ∀ u, _} by simp only [Set.ofPred_forall]; exact isClosed_biInter fun u _ => isClosed_eq (by fun_prop) continuous_const)
    fun w u h => by
      have : ⁅metric e B J o w, u⁆ = 0 := by rw [← lie_skew, ← c.metric_lie z t unit, ← map_neg, lie_skew, c.metric_lie z t unit, h, lie_zero]
      simpa using lie_eq_zero_iff.1 this 1
  exact (injective_iff_map_eq_zero _).2 fun u h => eq_zero_of_fixed z fun g => this g u h

theorem connected : ConnectedSpace G := by
  have : (Subgroup.connectedComponentOfOne G).Normal := ⟨fun n m g => show _ ∈ connectedComponent _ by
    simpa using (IsTopologicalGroup.continuous_conj g).mapsTo_connectedComponent 1 m⟩
  exact connectedSpace_iff_connectedComponent.2 ⟨1, Set.eq_univ_of_forall <| c.generates z t unit (.connectedComponentOfOne G) isClosed_connectedComponent
    fun u => (isPreconnected_range continuous_Exp).subset_connectedComponent ⟨0, Exp_zero⟩ ⟨_, rfl⟩⟩

theorem lie_lie (X v w : Alg G) : ⁅X, ⁅v, metric e B J o w⁆⁆ = ⟪w, X⟫ • v - ⟪v, X⟫ • w := by
  have q (v w : V) (h : ∀ x, B v x = B w x) : B.ker.mkQ v = B.ker.mkQ w := (Submodule.Quotient.eq _).2 (LinearMap.sub_mem_ker_iff.2 (LinearMap.ext h))
  have : Nontrivial (V ⧸ B.ker) := Submodule.Quotient.nontrivial_iff.2 fun h => by simp [LinearMap.ker_eq_top.1 h] at unit
  obtain ⟨K, k⟩ : ∃ K : Alg G →ₗ[ℝ] Module.End ℝ (V ⧸ B.ker), ∀ u v, K u (B.ker.mkQ v) = B.ker.mkQ (J u v) :=
    ⟨B.ker.mapQLinear B.ker ∘ₗ J.codRestrict _ fun u v m => LinearMap.ext fun w => by simp [c.skew z t, LinearMap.mem_ker.1 m], fun _ _ => rfl⟩
  refine double_bracket e K (LinearMap.surjective_of_injective (c.metric_injective z t unit)) (fun u w => ?_) (fun u => ?_) X v w <;>
    refine LinearMap.ext (B.ker.mkQ_surjective.forall.2 fun v => ?_) <;>
    simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply, Module.End.one_apply, k] <;>
    simp only [← map_add, ← map_sum, ← B.ker.mkQ.map_smul] <;> refine q _ _ fun x => ?_
  · simp [c.skew z t _ (J _ v)]; linarith [c.clifford z t unit u w v x]
  · have := c.bracket z t u x v
    simp only [c.symm (J _ x)] at this
    simp [c.skew z t _ _ x]; linarith

end Conjugates
end GaussianFoundations.Laurent.Clifford
