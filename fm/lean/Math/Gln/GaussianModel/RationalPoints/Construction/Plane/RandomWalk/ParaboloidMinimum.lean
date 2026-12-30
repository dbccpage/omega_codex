import Gln.GaussianModel.RationalPoints.Construction.Plane.RandomWalk.PenalisedMinimum
import Gln.GaussianModel.RationalPoints.Construction.Plane.RandomWalk.IndependentGaussians

noncomputable section
namespace GaussianFoundations.Points.Construction.Plane
open MeasureTheory Matrix Filter Topology
open scoped Matrix.Norms.Elementwise MatrixOrder
variable {I J K C : Type*} [Fintype I] [Fintype J] [Fintype K] [Preorder C] {m : Side → ℝ} {η : ℝ}

namespace Walk

omit [Fintype I] in
theorem push_push (L : Matrix I J ℝ) (L' : Matrix J K ℝ) (X) : push L (push L' X) = push (L * L') X := funext (by simp [push, Matrix.mul_assoc])

omit [Fintype I] in
theorem push_spread (L : Matrix I J ℝ) (θ A) : push L (spread θ A) = spread θ (L * A * Lᵀ) := funext (by simp [push, spread])

theorem sum_gram_sq_le {B : Matrix K K ℝ} (h : (B * Bᵀ).trace = 1) : ∑ i, ∑ j, (Bᵀ * B) i j ^ 2 ≤ 1 := by
  rw [trace_mul_comm] at h
  rw [← one_mul 1, ← h, trace, Finset.sum_mul_sum]
  gcongr with i _ j
  simpa [sq, Matrix.mul_apply] using Finset.sum_mul_sq_le_sq_mul_sq .univ (B · i) (B · j)

variable [DecidableEq K]

def traceOrthogonalSymmetric (M : Matrix K K ℝ) (i j : K) : Matrix K K ℝ := single i j 1 + single j i 1 - (2 * M i j) • 1

theorem posSemidef_one_add_smul_tracelessDirection {M : Matrix K K ℝ} {i j} {t : ℝ} (h : |M i j| ≤ 1) (l : |t| ≤ 1 / 4) : (1 + t • traceOrthogonalSymmetric M i j).PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg (by simp [IsHermitian, traceOrthogonalSymmetric, add_comm]) fun x => ?_
  have p i : x i * x i ≤ x ⬝ᵥ x := Finset.single_le_sum (fun i _ => mul_self_nonneg (x i)) (Finset.mem_univ i)
  have q : |x i * x j| ≤ x ⬝ᵥ x := abs_le.2 ⟨by linarith [p i, p j, sq_nonneg (x i + x j)], by linarith [p i, p j, sq_nonneg (x i - x j)]⟩
  have r := dot_self_nonneg x
  have : |t * (x i * x j - M i j * (x ⬝ᵥ x))| ≤ (x ⬝ᵥ x) / 2 := by grw [abs_mul, l, abs_sub, q, abs_mul, h, abs_of_nonneg r]; linarith
  simp [traceOrthogonalSymmetric, add_mulVec, sub_mulVec, smul_mulVec, single_mulVec_eq]; linarith [neg_le_of_abs_le this]

theorem exists_minimum {Φ : Matrix K K ℝ → ℝ} (nonneg : ∀ A, A.PosSemidef → 0 ≤ Φ A) {A : Matrix K K ℝ} (a : A.PosSemidef ∧ A.trace = 1)
    {U : Matrix K K ℝ → Prop} (u : ∀ᶠ Ξ in 𝓝 0, U Ξ) (pos : 0 < η) : ∃ ϑ ∈ Set.Ioc (0 : ℝ) 1, ∃ B : Matrix K K ℝ, (B * Bᵀ).trace = 1 ∧ Φ (B * Bᵀ) ≤ Φ A + η ∧
      ∀ t : ℝ, |t| = ϑ → ∀ i j, let Ξ := t • (B * traceOrthogonalSymmetric (Bᵀ * B) i j * Bᵀ); U Ξ ∧ (B * Bᵀ + Ξ).PosSemidef ∧ Φ (B * Bᵀ) ≤ Φ (B * Bᵀ + Ξ) + ϑ ^ 2 * η := by
  have H (i : K × K) : ∀ᶠ t : ℝ in 𝓝 0, ∀ B ∈ Metric.closedBall (0 : Matrix K K ℝ) 1, U (t • (B * traceOrthogonalSymmetric (Bᵀ * B) i.1 i.2 * Bᵀ)) :=
    (isCompact_closedBall ..).eventually_forall_of_forall_eventually fun B _ => (Continuous.tendsto' (f := fun z : ℝ × Matrix K K ℝ =>
      z.1 • (z.2 * traceOrthogonalSymmetric (z.2ᵀ * z.2) i.1 i.2 * z.2ᵀ)) (by unfold traceOrthogonalSymmetric; fun_prop) (0, B) 0 (zero_smul ..)).eventually u
  obtain ⟨r, p, H⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 H)
  obtain ⟨ϑ, q, l⟩ := exists_between (show 0 < min r (1 / 4) by positivity)
  obtain ⟨l, l'⟩ := lt_min_iff.1 l
  let D := {A : Matrix K K ℝ | A.PosSemidef ∧ A.trace = 1}
  obtain ⟨_, ⟨A', d, rfl⟩, lt⟩ := exists_lt_of_csInf_lt (s := Φ '' D) ⟨_, A, a, rfl⟩ (lt_add_of_pos_right _ (show 0 < ϑ ^ 2 * η by positivity))
  have min A (a : A ∈ D) : Φ A' ≤ Φ A + ϑ ^ 2 * η := by
    linarith [csInf_le (s := Φ '' D) ⟨0, Set.forall_mem_image.2 fun _ h => nonneg _ h.1⟩ ⟨A, a, rfl⟩]
  obtain ⟨B, rfl⟩ : ∃ B : Matrix K K ℝ, A' = B * Bᵀ := CStarAlgebra.nonneg_iff_eq_mul_star_self.1 d.1.nonneg
  have E {M : Matrix K K ℝ} (h : ∑ i, ∑ j, M i j ^ 2 ≤ 1) i j : |M i j| ≤ 1 := (sq_le_one_iff_abs_le_one _).1 <|
    (Finset.single_le_sum (fun (i : K × K) _ => sq_nonneg (M i.1 i.2)) (Finset.mem_univ (i, j))).trans (by rwa [Fintype.sum_prod_type])
  have one : ϑ ≤ 1 := by linarith
  refine ⟨ϑ, ⟨q, one⟩, B, d.2, by grw [min A a, one]; simp, fun t e i j => ?_⟩
  have P : (B * Bᵀ + t • (B * traceOrthogonalSymmetric (Bᵀ * B) i j * Bᵀ)).PosSemidef := by
    simpa [mul_add, add_mul] using (posSemidef_one_add_smul_tracelessDirection (E (sum_gram_sq_le d.2) i j) (e.trans_le l'.le)).mul_mul_conjTranspose_same B
  refine ⟨H (by simpa [e]) (i, j) B (mem_closedBall_zero_iff.2 ((norm_le_iff zero_le_one).2 (E (by simp only [sq]; exact d.2.le)))), P, min _ ⟨P, ?_⟩⟩
  rw [trace_add, trace_smul, d.2, trace_mul_cycle]
  simp [traceOrthogonalSymmetric, mul_add, mul_sub, trace_mul_single, trace_mul_comm Bᵀ B, d.2, (isSymm_transpose_mul_self B).apply i j, two_mul]

end Walk

open Walk in
theorem System.exists_variance [DecidableEq I] (Y : System I C m) (c : C) {θ : Side → ℝ} (hθ : 0 ≤ θ) {q : Mats I → Mats I → ℝ} (bil : Bilin q)
    (below : ∀ X : Mats I, X.Pos → q X X ≤ Y.heat c X) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {φ ψ : (I → ℝ) → ℝ} (sp : Spreads φ ψ) (pos : 0 < η) :
    ∃ (n : ℕ) (L : Matrix I (Fin n) ℝ) (M : Matrix (Fin n) (Fin n) ℝ), ∑ i, ∑ j, M i j ^ 2 ≤ 1 ∧ ∃ c' ≥ c,
      let P H := push L (spread θ H)
      a * ∑ i, ∑ j, (q (P (traceOrthogonalSymmetric M i j)) (P (traceOrthogonalSymmetric M i j)) - second (Y.law c') (P (traceOrthogonalSymmetric M i j)) (P (traceOrthogonalSymmetric M i j))) + b * (Y.heat c' (P 1) - q (P 1) (P 1)) +
        ∫ u, φ (L *ᵥ u) ∂std _ ≤ b * (Y.heat c (spread θ 1) - q (spread θ 1) (spread θ 1)) + ∫ s, ψ s ∂std I + η := by
  obtain ⟨ε, hε, small⟩ := exists_pos_mul_lt (half_pos pos) b
  have ts : Tame (spread (I := I) θ) := .linear (linear_spread θ) .id
  obtain ⟨n, n0, lln⟩ := exists_integral_gram (f := fun A => Y.heat c (spread θ A) - q (spread θ A) (spread θ A))
    (((Y.continuous c).comp ts.1.continuousOn fun _ p => pos_spread p hθ).sub (ts.bilin bil ts).1.continuousOn)
    (fun t p A => by simp only [(linear_spread θ).2, Y.instabilitySmul c _ p, bil.expand, smul_eq_mul]; ring) hε
  obtain ⟨κ, hκ, tiny⟩ := exists_pos_mul_lt (half_pos pos) (2 * (a * n ^ 2 + b))
  let X (A : Matrix (Fin n) (Fin n) ℝ) (x : I × Fin n → ℝ) := push (frame x) (spread θ A)
  have tX A : Tame (X A) := by fun_prop
  have tq A := (tX A).bilin bil (tX A)
  have pX {A} (p : A.PosSemidef) x : (X A x).Pos := pos_push _ (pos_spread p hθ)
  let A₀ : Matrix (Fin n) (Fin n) ℝ := (n : ℝ)⁻¹ • 1
  have p₀ : A₀.PosSemidef := PosSemidef.one.smul (by positivity)
  have tc : Tame fun y : ℝ × (I × Fin n → ℝ) => Y.cost c (push (frame y.2) (|y.1| • 1)) (X A₀ y.2) - q (X A₀ y.2) (X A₀ y.2) :=
    (Y.cost_tame_penalisedInstability c (by fun_prop) (by fun_prop) (by pos_mats) fun _ => pX p₀ _).sub ((tq _).comp Tame.id.snd)
  obtain ⟨δ, hδ, start⟩ := (((tc.continuous_integral (μ := std _)).tendsto 0).eventually_lt_const
    (lt_of_eq_of_lt (by simp only [abs_zero, zero_smul, (linear_push _).map_zero, System.cost_penalisedSecondMoment_zero, X, push_spread]; rfl) lln)).exists_gt
  have pΔ (x : I × Fin n → ℝ) : (push (frame x) (δ • 1)).Pos := by pos_mats
  let f A x := Y.best c (push (frame x) (δ • 1)) (X A x) - q (X A x) (X A x)
  have int {A} (p : A.PosSemidef) : Integrable (f A) (std _) := (Y.integrable_best c _ (by fun_prop) (tX A) pΔ (pX p)).sub (tq A).integrable
  replace start := (integral_mono (int p₀) (tc.comp ((Tame.const δ).prodMk .id)).integrable
    fun x => by simpa [f, abs_of_pos hδ] using Y.best_le c (pΔ x) (pX p₀ x) le_rfl).trans start.le
  obtain ⟨ϑ, ⟨hϑ, one⟩, B, tr, low, H⟩ := exists_minimum (Φ := fun A => ∫ x, f A x ∂std _)
    (fun A p => integral_nonneg fun x => sub_nonneg.2 ((below _ (pX p x)).trans (Y.le_best c (pΔ x) (pX p x)))) ⟨p₀, by simp [A₀, n0]⟩
    (((Tame.id.linear (linear_spread θ)).1.tendsto' 0 0 (linear_spread θ).map_zero).eventually (Y.eventually_short (Fin n) hδ)) hκ
  let Ξ (i : Fin n × Fin n) := B * traceOrthogonalSymmetric (Bᵀ * B) i.1 i.2 * Bᵀ
  let D (t : ℝ) x := ∑ i, (f (B * Bᵀ) x - f (B * Bᵀ + t • Ξ i) x)
  have pB : (B * Bᵀ).PosSemidef := posSemidef_self_mul_conjTranspose B
  have hD t (e : |t| = ϑ) : Integrable (D t) (std _) ∧ ∫ x, D t x ∂std _ ≤ n ^ 2 * (ϑ ^ 2 * κ) := by
    have p (i : Fin n × Fin n) := int (H t e i.1 i.2).2.1
    refine ⟨integrable_finsetSum _ fun i _ => (int pB).sub (p i), (integral_finsetSum _ fun i _ => (int pB).sub (p i)).trans_le ?_⟩
    refine (Finset.sum_le_card_nsmul _ _ (ϑ ^ 2 * κ) fun i _ => ?_).trans_eq (by simp [sq])
    exact (integral_sub (int pB) (p i)).trans_le (sub_le_iff_le_add'.2 (H t e i.1 i.2).2.2)
  have up := abs_of_pos hϑ
  have down := (abs_neg ϑ).trans up
  have i₁ := ((hD _ up).1.fun_add (hD _ down).1).const_mul (a / (2 * ϑ ^ 2))
  have i₂ := i₁.fun_add ((int pB).const_mul b)
  obtain ⟨x, mean⟩ := exists_le_integral (i₂.fun_add (sp.integral tr).1)
  rw [integral_add i₂ (sp.integral tr).1, integral_add i₁ ((int pB).const_mul b), integral_const_mul, integral_const_mul, integral_add (hD _ up).1 (hD _ down).1] at mean
  obtain ⟨c', le, near, ℓ, lin, T⟩ := Y.exists_touch c (pΔ x) (pX pB x) (show 0 < ϑ ^ 2 * κ by positivity)
  have V : 2 * ϑ ^ 2 * ∑ i, (q (X (Ξ i) x) (X (Ξ i) x) - second (Y.law c') (X (Ξ i) x) (X (Ξ i) x) - κ) ≤ D ϑ x + D (-ϑ) x := by
    simp only [D, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have e (t : ℝ) : X (t • Ξ i) x = t • X (Ξ i) x := by simp only [X, (linear_spread θ).2, (linear_push _).2]
    have e' A A' : X (A + A') x = X A x + X A' x := by simp only [X, (linear_spread θ).1, (linear_push _).1]
    have S t (h : |t| = ϑ) := (T (X (t • Ξ i) x)).2 (e' .. ▸ pX (H t h i.1 i.2).2.1 x) ((H t h i.1 i.2).1 _)
    simp only [f, e, e', bil.expand, (bilin_second _).expand, lin.2, smul_eq_mul] at S ⊢
    linarith [S _ up, S _ down]
  refine ⟨n, frame x * B, _, sum_gram_sq_le tr, c', le, ?_⟩
  have e A : push (frame x * B) (spread θ A) = X (B * A * Bᵀ) x := by rw [← push_push, push_spread B]
  simp only [e, mul_one, ← Fintype.sum_prod_type']
  rw [Finset.sum_sub_distrib, Finset.sum_const] at V
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul] at V
  obtain ⟨w, hw, rfl⟩ : ∃ w ≥ 0, a = w * (2 * ϑ ^ 2) := ⟨a / (2 * ϑ ^ 2), by positivity, by field_simp⟩
  rw [mul_div_cancel_right₀ _ (by positivity)] at mean
  have fx : Y.heat c' (X (B * Bᵀ) x) - q (X (B * Bᵀ) x) (X (B * Bᵀ) x) ≤ f (B * Bᵀ) x + κ := by grw [near, one]; simp only [f]; linarith
  linear_combination mean + w * (V + (hD _ up).2 + (hD _ down).2) + b * (fx + low + start) + (sp.integral tr).2 + small + tiny

end GaussianFoundations.Points.Construction.Plane
