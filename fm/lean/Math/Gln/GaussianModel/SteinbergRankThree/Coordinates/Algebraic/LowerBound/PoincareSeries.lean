import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.Theta.Weight
import Gln.GaussianModel.SteinbergRankThree.Lamination.PoincareSeries.Convergence

noncomputable section

namespace SteinbergRankThree.Coordinates.Lower
open Filter Topology GaussianFoundations Maass RankTwoForms Half Lam MeasureTheory Real Theta
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {s w C : ℝ} {Θ Θ' : AffineLeaf → ℝ}

def loweredWeight (s w : ℝ) (Θ : AffineLeaf → ℝ) (i : σ) (y : AffineLeaf) : ℝ≥0 := Lam.size (-Θ y / log ℓ) i * weight s w i (1, 0) y

theorem log_pos : 0 < log ℓ := Real.log_pos (mod_cast one_lt_ell)

theorem size_div_log (t : ℝ) (i : σ) : (Lam.size (t / log ℓ) i : ℝ) = exp (t * σ.N i) := by rw [size_eq_exp, mul_div_cancel₀ _ log_pos.ne']

theorem coe_reducedWeight (i : σ) (y) : (loweredWeight s w Θ i y : ℝ) = canon y.1 ^ expo s i * exp ((w * growth y - Θ y) * σ.N i) := by
  simp only [loweredWeight, weight, NNReal.coe_mul, size_div_log, NNReal.coe_pow, Real.coe_toNNReal _ (exp_nonneg _)]
  rw [mul_left_comm, ← exp_add]; ring_nf

theorem reducedWeight_le_size_mul_weight {y} (h : -C ≤ Θ y) (i : σ) (x) : loweredWeight s w Θ i y ≤ Lam.size (C / log ℓ) i * weight s w i x y :=
  mul_le_mul_left (Lam.size_mono (div_le_div_of_nonneg_right (neg_le.1 h) log_pos.le)) _

theorem isWeight_reducedWeight (h : ∀ y, -C ≤ Θ y) : IsWeight fun (i : σ) (_ : AffineTransversal) => loweredWeight s w Θ i :=
  ⟨fun _ _ _ => ⟨∅, by simp⟩, fun R x => (((IsMetric.size _).mul (isMetric_weight s w)).le R x).imp fun _ l =>
    l.mono fun i l y m => (reducedWeight_le_size_mul_weight (h y) i x).trans (l y m)⟩

theorem exists_theta {L : Lam.Label K AffineLeaf Aff AffineTransversal} {T : Set AffineTransversal} (m : MeasurableSet T) (low : ∀ y, -C ≤ Θ y)
    (proper : ∀ t, ∃ R, ∀ y ∉ region AffineLeaf R, t ≤ Θ y) (h : ∀ a ≠ (1 : Aff), ∀ x ∈ T, a • x ∈ T → ∀ y, Θ' y ≤ Θ (a • y)) (φ : L.Fun)
    (e : L.only T φ = φ) (l : L.Le φ fun i _ => loweredWeight s w Θ i) : ∃ f ∈ thetas L s w, L.Le (L.only T f - φ) fun i _ => loweredWeight s w Θ' i := by
  classical
  have k := keeps_weight (σ := σ) s w
  refine ⟨L.series (bundle s) φ, mem_thetas.2 ⟨Label.series_mem φ, _, Label.le_series (l.trans fun i x y => reducedWeight_le_size_mul_weight (low y) i x)
    ((IsMetric.size _).mul (isMetric_weight s w)).1 fun a => (k a).mono fun i k x y => by rw [mul_left_comm, k]⟩, ?_⟩
  have l' := l.only (τ := fun i x y => if x ∈ T then loweredWeight s w Θ i y else 0) m fun _ => .of_forall fun i x k y _ => by simp [k.1]
  rw [e] at l'
  have d := k.decays_of_ratio (isMetric_weight s w).1 (.ite m (isWeight_reducedWeight (s := s) (w := w) low) (.const 0)) fun t =>
    (proper (-(t * log ℓ))).imp fun R h _ => .of_forall fun i x y n => by
      split; exacts [by simpa [mul_div_cancel_right₀ _ log_pos.ne'] using reducedWeight_le_size_mul_weight (h y n.2) i x, zero_le]
  nth_rw 2 [← e]; rw [← map_sub]
  refine (Label.le_series_sub (ρ := fun i x => loweredWeight s w (if x ∈ T then Θ' else fun _ => -C) i) l' d fun a n _ => (k a).mono fun i k x _ _ y _ => ?_).only m
    fun _ => .of_forall fun i x k y _ => by simp [k.1]
  rw [Cocycle.translate]
  by_cases t : a⁻¹ • x ∈ T; swap; simp [t]
  rw [ite_eq_left t, loweredWeight, mul_left_comm]
  refine mul_le_mul' (Lam.size_mono (div_le_div_of_nonneg_right (neg_le_neg ?_) log_pos.le)) (k x y).le
  split; exacts [h _ (inv_ne_one.2 n) x ‹_› t y, low _]

end SteinbergRankThree.Coordinates.Lower
