import Gln.GaussianModel.RationalPoints.Construction.Plane.RandomWalk.WickFormula
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.MeanInequalitiesPow

noncomputable section
namespace GaussianFoundations.Points.Construction.Plane.Walk
open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped Matrix.Norms.Elementwise
variable {I J : Type*} [Fintype I] [Fintype J] {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {φ ψ φ' ψ' : (I → ℝ) → ℝ}

def normalMoment (k : ℕ) : ℝ := ∫ x, x ^ (4 * k) ∂gaussianReal 0 1

@[simp] theorem normalMoment_one : normalMoment 1 = 3 := by simp [normalMoment, normal_moments]
theorem normalMoment_nonneg (k) : 0 ≤ normalMoment k := integral_nonneg fun x => by simp only [pow_mul]; positivity

theorem integral_length (h : (A * Aᵀ).trace = 1) (k) : ∫ u, √((A *ᵥ u) ⬝ᵥ (A *ᵥ u)) ^ (4 * k) ∂std _ ∈ Set.Icc 1 (normalMoment k) := by
  have e u : √((A *ᵥ u) ⬝ᵥ (A *ᵥ u)) ^ (4 * k) = (∑ i, (A i ⬝ᵥ u) ^ 2) ^ (2 * k) := by
    rw [show 4 * k = 2 * (2 * k) by ring, pow_mul, Real.sq_sqrt (dot_self_nonneg _)]; simp only [sq]; rfl
  change ∑ i, A i ⬝ᵥ A i = 1 at h
  simp only [e]
  constructor
  · refine le_of_eq_of_le ?_ (mean_mono _ fun u => one_add_mul_sub_le_pow (neg_one_lt_zero.le.trans (by positivity)) _)
    rw [mean_add (.const _) (by fun_prop), integral_const_mul, mean_sub (by fun_prop) (.const _), integral_finsetSum _ fun _ _ => Tame.integrable (by fun_prop)]
    simp [integral_dot_sq, h]
  let v i := (√(A i ⬝ᵥ A i))⁻¹ • A i
  refine (mean_mono _ (g := fun u => ∑ i, (A i ⬝ᵥ A i) * ((v i ⬝ᵥ u) ^ 2) ^ (2 * k)) fun u => le_of_eq_of_le ?_
    (Real.pow_arith_mean_le_arith_mean_pow _ _ _ (fun _ _ => dot_self_nonneg _) h (fun _ _ => sq_nonneg _) _)).trans_eq ?_
  · congr! 2 with i
    by_cases z : A i = 0 <;> simp [v, z, mul_pow, dot_self_nonneg]
  rw [integral_finsetSum _ fun _ _ => Tame.integrable (by fun_prop), ← one_mul (normalMoment k), ← h, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases z : A i = 0
  · simp [z]
  have : v i ⬝ᵥ v i = 1 := by simp [v, ← mul_assoc, ← mul_inv, dot_self_nonneg, z]
  simp [integral_const_mul, ← pow_mul, integral_dot_pow, this, normalMoment, ← mul_assoc]

structure Spreads (φ ψ : (I → ℝ) → ℝ) : Prop where
  left : Tame φ
  right : Tame ψ
  le : ∀ n (A : Matrix (Fin n) (Fin n) ℝ), (A * Aᵀ).trace = 1 → ∀ s, ∫ u, φ (√((A *ᵥ u) ⬝ᵥ (A *ᵥ u)) • s) ∂std _ ≤ ψ s

namespace Spreads

theorem const (a : ℝ) : Spreads (fun _ : I → ℝ => a) fun _ => a := ⟨.const _, .const _, by simp⟩

theorem add (p : Spreads φ ψ) (q : Spreads φ' ψ') : Spreads (fun s => φ s + φ' s) fun s => ψ s + ψ' s :=
  ⟨p.1.add q.1, p.2.add q.2, fun n A h s => (mean_add (p.1.comp (by fun_prop)) (q.1.comp (by fun_prop))).trans_le (add_le_add (p.3 n A h s) (q.3 n A h s))⟩

theorem mul (p : Spreads φ ψ) {a : ℝ} (q : 0 ≤ a) : Spreads (a * φ ·) (a * ψ ·) :=
  ⟨.mul (.const _) p.1, .mul (.const _) p.2, fun n A h s => by grw [integral_const_mul, p.3 n A h s]⟩

theorem comp (p : Spreads φ ψ) (L : Matrix I J ℝ) : Spreads (fun s => φ (L *ᵥ s)) fun s => ψ (L *ᵥ s) :=
  ⟨p.1.comp (by fun_prop), p.2.comp (by fun_prop), fun n A h s => by simpa only [mulVec_smul] using p.3 n A h _⟩

theorem homogeneous (c : Continuous φ) (p : ∀ s, 0 ≤ φ s) (h : ∀ (t : ℝ) s, φ (t • s) = t ^ (4 * k) * φ s) :
    Spreads φ (normalMoment k * φ ·) ∧ Spreads (-φ ·) (-φ ·) := by
  have t : Tame φ := Tame.id.homogeneous isClosed_univ c.continuousOn (fun t _ s _ => ⟨trivial, h t s⟩) fun _ => trivial
  refine ⟨⟨t, .mul (.const _) t, fun n A e s => ?_⟩, t.neg, t.neg, fun n A e s => ?_⟩ <;> simp only [h, integral_neg, integral_mul_const]
  exacts [mul_le_mul_of_nonneg_right (integral_length e k).2 (p s), neg_le_neg (le_mul_of_one_le_left (p s) (integral_length e k).1)]

theorem integral (p : Spreads φ ψ) (h : (A * Aᵀ).trace = 1) : Integrable (fun x => ∫ u, φ ((frame x * A) *ᵥ u) ∂std _) (std (I × Fin n)) ∧
    ∫ x, ∫ u, φ ((frame x * A) *ᵥ u) ∂std _ ∂std (I × Fin n) ≤ ∫ s, ψ s ∂std I := by
  simp only [← mulVec_mulVec]
  have a : Tame fun y : (I × Fin n → ℝ) × (Fin n → ℝ) => φ (frame y.1 *ᵥ A *ᵥ y.2) := p.1.comp (by fun_prop)
  have b : Tame fun y : (Fin n → ℝ) × (I → ℝ) => φ (√((A *ᵥ y.1) ⬝ᵥ (A *ᵥ y.1)) • y.2) := p.1.comp (by fun_prop)
  refine ⟨a.integrable.integral_prod_left, ?_⟩
  rw [integral_integral_swap a.integrable]
  simp only [integral_frame _ p.1.1.measurable]
  rw [integral_integral_swap b.integrable]
  exact integral_mono b.integrable.integral_prod_right p.2.integrable (p.3 n A h)

end Spreads

theorem norm_sq_le_sum (A : Matrix I I ℝ) : ‖A‖ ^ 2 ≤ ∑ i : I × I, A i.1 i.2 ^ 2 := by
  rw [← Real.le_sqrt (norm_nonneg _) (by positivity), norm_le_iff (by positivity)]
  intro i j
  have := Finset.single_le_sum (fun (i : I × I) _ => sq_nonneg (A i.1 i.2)) (Finset.mem_univ (i, j))
  exact Real.abs_le_sqrt this

variable [DecidableEq I]

def gram (x : I × Fin n → ℝ) : Matrix I I ℝ := frame x * ((n : ℝ)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) * (frame x)ᵀ

theorem integral_gram (p : n ≠ 0) (i j : I) : ∫ x, (gram x - 1) i j ^ 2 ∂std (I × Fin n) ≤ 2 / n := by
  let f (a : Fin n) (x : I × Fin n → ℝ) := (frame x *ᵥ Pi.single a 1) ⬝ᵥ single i j 1 *ᵥ (frame x *ᵥ Pi.single a 1)
  have t : (single i j 1).trace = (1 : Matrix I I ℝ) i j := by obtain rfl | h := eq_or_ne i j <;> simp [*]
  have A : ∫ x, ∑ a, f a x ∂std _ = n * (1 : Matrix I I ℝ) i j := by
    rw [integral_finsetSum _ fun _ _ => Tame.integrable (by fun_prop)]; simp only [f, integral_frame_form, t]; simp
  have B : ∫ x, (∑ a, f a x) ^ 2 ∂std _ = n ^ 2 * (1 : Matrix I I ℝ) i j ^ 2 + n * (1 + (1 : Matrix I I ℝ) i j) := by
    simp only [sq, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    rw [integral_finsetSum _ fun _ _ => Tame.integrable (by fun_prop)]; simp only [f, wick, t]
    by_cases h : i = j <;> simp [Finset.sum_add_distrib, Fintype.sum_prod_type, Pi.single_apply, one_apply, h, Ne.symm]; ring
  have e (x : I × Fin n → ℝ) : (gram x - 1) i j ^ 2 = (∑ a, f a x) ^ 2 / n ^ 2 - 2 * (1 : Matrix I I ℝ) i j / n * ∑ a, f a x + (1 : Matrix I I ℝ) i j ^ 2 := by
    have this a : f a x = x (i, a) * x (j, a) := by simp [f, single_mulVec_eq, frame, mul_comm]
    simp only [this, gram, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]; simp [Matrix.mul_apply, frame]; ring
  simp (disch := fun_prop) only [e, mean_add, mean_sub, integral_div, integral_const_mul, A, B, integral_const, probReal_univ, one_smul]
  by_cases h : i = j <;> simp [one_apply, h] <;> field_simp <;> linarith

theorem exists_integral_gram {f : Matrix I I ℝ → ℝ} (c : ContinuousOn f {A | A.PosSemidef}) (h : ∀ t ≥ (0 : ℝ), ∀ A, f (t • A) = t ^ 2 * f A) {η : ℝ}
    (pos : 0 < η) : ∃ n ≠ 0, ∫ x, f (gram x) ∂std (I × Fin n) < f 1 + η := by
  have h' : ∀ t ≥ (0 : ℝ), ∀ A ∈ {A : Matrix I I ℝ | A.PosSemidef}, t • A ∈ {A : Matrix I I ℝ | A.PosSemidef} ∧ f (t • A) = t ^ 2 * f A :=
    fun t p A q => ⟨q.smul p, h t p A⟩
  obtain ⟨K, k, far⟩ := exists_le_pow posSemidef_is_closed c h'
  obtain ⟨r, p, near⟩ := Metric.continuousOn_iff.1 c 1 PosSemidef.one _ (half_pos pos)
  obtain ⟨M, q, H⟩ : ∃ M ≥ 0, ∀ A : Matrix I I ℝ, A.PosSemidef → f A ≤ f 1 + η / 2 + M * ‖A - 1‖ ^ 2 := by
    refine ⟨(K * (r + ‖(1 : Matrix I I ℝ)‖) ^ 2 + |f 1|) / r ^ 2, by positivity, fun A a => ?_⟩
    obtain l | l := lt_or_ge (dist A 1) r
    · exact le_add_of_le_of_nonneg (by linarith [lt_of_abs_lt (near A a l)]) (by positivity)
    obtain ⟨t, l, e⟩ : ∃ t ≥ 1, ‖A - 1‖ = t * r := ⟨_, (one_le_div p).2 l, by rw [dist_eq_norm]; field_simp⟩
    have : f A ≤ K * (t * (r + ‖(1 : Matrix I I ℝ)‖)) ^ 2 := (le_of_abs_le (far A a)).trans <| by
      gcongr; nlinarith [norm_sub_norm_le A 1, norm_nonneg (1 : Matrix I I ℝ)]
    rw [e, mul_pow, mul_comm (t ^ 2), ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
    linarith [neg_abs_le (f 1), le_mul_of_one_le_right (abs_nonneg (f 1)) (one_le_pow₀ (n := 2) l)]
  obtain ⟨n, z, l⟩ := ((eventually_ne_atTop 0).and (((tendsto_finsetSum .univ fun (_ : I × I) _ =>
    tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).const_mul M).eventually_lt_const (u := η / 2) (by simpa))).exists
  have t : Tame (gram (I := I) (n := n)) := (Tame.id.frame.matMul (.const _)).matMul Tame.id.frame.transpose
  have s (x : I × Fin n → ℝ) : (gram x).PosSemidef := (PosSemidef.one.smul (by positivity)).mul_mul_conjTranspose_same (frame x)
  have u (i : I × I) : Tame fun x : I × Fin n → ℝ => (gram x - 1) i.1 i.2 ^ 2 := ((Tame.apply _).comp ((Tame.apply _).comp (t.sub (.const 1)))).pow 2
  refine ⟨n, z, (mean_mono _ (g := fun x => f 1 + η / 2 + M * ∑ i : I × I, (gram x - 1) i.1 i.2 ^ 2) (fun x => (H _ (s x)).trans ?_)
    (t.homogeneous posSemidef_is_closed c h' s) (.add (.const _) (.mul (.const _) (.sum _ u)))).trans_lt ?_⟩
  · grw [norm_sq_le_sum]
  rw [mean_add (.const _) (.mul (.const _) (.sum _ u)), integral_const_mul, integral_finsetSum _ fun i _ => (u i).integrable, integral_const, probReal_univ, one_smul]
  grw [Finset.sum_le_sum fun (i : I × I) _ => integral_gram z i.1 i.2]; linarith

end GaussianFoundations.Points.Construction.Plane.Walk
