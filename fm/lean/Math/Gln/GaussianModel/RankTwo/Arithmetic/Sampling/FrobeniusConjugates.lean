import Gln.GaussianModel.RankTwo.Arithmetic.Sampling.FrobeniusMeans

noncomputable section
namespace RankTwoForms.Arithmetic
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Zeros Filter Topology MeasureTheory Sampling
open scoped RealInnerProductSpace

def Sampling.gain (b : RayPrime → ℝ) (Λ : ℝ) (p : RayPrime) : ℝ := Real.log p / p * if |b p| ≤ Λ then b p ^ 2 / 4 else -(2 * |b p|)

variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} {b : RayPrime → ℝ} {Λ η γ : ℝ} {Fr : RayPrime → Z} {d K : ℕ}
  {f : Z → EuclideanSpace ℝ (Fin d)} (F : AreClasses N Fr) {θ : AddChar LogLeg Circle} (phase : Continuous θ) (sq : BoundedSquares b)
  (no : ¬CorrelatesWithTrace Θ fun p => b p * θ p.leg.log) (h : η ∈ Set.Ioc 0 1) (pos : 0 < γ) (c : Continuous f) (one : ∀ g, ‖f g‖ ≤ 1) (u : Fin datum.d → ℝ)

theorem Tight.exists_gain (h : Tight b) : ∃ Λ > 0, ∃ m > 1 / 9, ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ ∀ n, m ≤ ∑ p ∈ primesIn 1 (t n), gain b Λ p := by
  obtain ⟨⟨C, bdd⟩, Λ₀, m, lt, h⟩ := h
  obtain ⟨Λ, l, pos, le⟩ := (((tendsto_const_nhds (x := 2 * C)).div_atTop tendsto_id).eventually_lt_const (u := m / 4 - 1 / 9) (by linarith) |>.and
    ((eventually_gt_atTop 0).and (eventually_ge_atTop Λ₀))).exists
  refine ⟨Λ, pos, m / 4 - 2 * C / Λ, lt_sub_comm.1 l, exists_seq_forall_of_frequently (p := fun P => m / 4 - 2 * C / Λ ≤ ∑ p ∈ primesIn 1 P, gain b Λ p)
    ((h.and_eventually bdd).mono fun P h => ?_)⟩
  grw [h.1, ← h.2]
  simp only [Finset.mul_sum, mul_left_comm (2 : ℝ)]
  simp only [Finset.sum_filter, Finset.sum_div, ← Finset.sum_sub_distrib, ← mul_ite_zero, mul_div_assoc, ← mul_sub, gain]
  gcongr with p
  have : 0 ≤ b p ^ 2 / Λ := by positivity
  split_ifs with _ _ k <;> try nlinarith
  rw [zero_div, zero_sub, neg_le_neg_iff, mul_le_mul_iff_right₀ two_pos, le_div_iff₀ pos, ← sq_abs]; nlinarith

variable (N) in
def Sampling.IsFrob (x : PrimePlace L) (z : Z) : Prop := ∃ u ∈ N.act.periods x.2, N.posn u = x.1.frob ∧ ∃ k, N.posn k = 0 ∧ k * u * k⁻¹ = z

def Sampling.price (Λ : ℝ) : ℝ := 2 * Fintype.card RayClass * (Λ ^ 2 + Λ)

include F phase sq no h pos c one

theorem AreClasses.exists_place (big : 0 < Λ) : ∀ᶠ P in atTop, ∀ m : RayClass → ℝ,
    (1 / 9 + 3 * γ) * η ^ (datum.d + 1) + price Λ * ∑ c, m c ≤ ∑ c : RayClass, ∑ p ∈ primesAt η (P, u, c.lift), gain b Λ p →
    ∃ c y, N.posn y = (0, 0, -c) ∧ ∀ S, (windowOn Θ (primesAt η (P, u, c.lift))).real S ≤ m c → ∀ w, ‖w‖ ≤ 1 →
      ∃ x z, (x ∉ S ∧ x.1 ∈ primesAt η (P, u, c.lift) ∧ |b x.1| ≤ Λ ∧ IsFrob N x z) ∧ ⟪w, b x.1 • f (still N z * y)⟫ ≤ b x.1 ^ 2 / 2 - γ := by
  have vol := pow_pos h.1 (datum.d + 1)
  have R : 0 < price Λ := by unfold price; positivity
  filter_upwards [F.mean_lt (Λ := Λ) phase sq no h (mul_pos pos vol) u c one, F.sum_cube URep.one_irreducible h.1 vol u, eventually_primesIn F.spread η]
    with P lt total spread m few
  simp only [URep.one_char, Pi.one_apply, norm_one, one_pow, mul_one] at total
  obtain ⟨j, y, e, lt⟩ := lt (fun c => ∑ p ∈ primesAt η (P, u, c.lift), (gain b Λ p + (size b Λ p / 4 + tail b Λ p) - γ * (Real.log p / p)) - price Λ * m c) (by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]; linarith [mul_le_mul_of_nonneg_left total pos.le])
  replace spread p (m : p ∈ primesAt η (P, u, j.lift)) := spread p (primesAt_subset m)
  refine ⟨j, y, e, fun S few w n => ?_⟩
  by_contra! k
  refine lt.not_ge (le_trans ?_ ((real_inner_le_norm w _).trans (mul_le_of_le_one_left (norm_nonneg _) n)))
  grw [← few, inner_sum, Finset.sum_filter, measureReal_def, windowOn_apply, ENNReal.toReal_sum fun _ _ => by finiteness, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun p m => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (weight_pos p).le]
  have z : 0 ≤ price Λ * (placesOver Θ.primes p {v | (p, v) ∈ S}).toReal := by positivity
  unfold gain size tail
  split_ifs with l; swap
  · linarith [mul_nonneg (weight_pos p).le (by positivity : 0 ≤ 3 / 4 * |b p| + γ), mul_nonneg (weight_pos p).le z]
  have : Continuous fun k : Z.ker => b p • f (k * still N (Fr p) * k.1⁻¹ * y) := by fun_prop
  rw [mul_smul, real_inner_smul_right, ← integral_smul, ← integral_inner (integrable_haar this)]
  obtain ⟨a, min⟩ := exists_le_integral (integrable_haar ((continuous_const (y := w)).inner (𝕜 := ℝ) this))
  grw [← min, ← still_conj]
  suffices b p ^ 2 / 2 - ⟪w, b p • f (still N (a * Fr p * a.1⁻¹) * y)⟫ ≤ γ + price Λ * (placesOver Θ.primes p {v | (p, v) ∈ S}).toReal by
    linarith [mul_le_mul_of_nonneg_left this (weight_pos p).le]
  by_cases! all : ∀ v, IsFrob N (p, v) (a * Fr p * a.1⁻¹) → (p, v) ∈ S
  · have := (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ {v | (p, v) ∈ S})).1 <| (spread p m a).trans <| measure_mono fun v ⟨k, e, per⟩ =>
      all v ⟨_, per, by simp [F.posn], a * k⁻¹, by simp [e], by group⟩
    grw [← neg_le_of_abs_le (abs_real_inner_le_norm ..), norm_smul, n, one, ← sq_abs, Real.norm_eq_abs, l, ← this, price, mul_right_comm _ (_ + Λ),
      mul_inv_cancel₀ (by positivity)]
    nlinarith [abs_nonneg (b p)]
  · obtain ⟨v, frob, n⟩ := all
    linarith [k _ _ ⟨n, m, l, frob⟩]

theorem AreClasses.exists_places (big : 0 < Λ) (many : (Λ / γ) ^ 2 < K) : ∀ᶠ P in atTop, ∀ m : RayClass → ℝ,
    (1 / 9 + 9 * γ) * η ^ (datum.d + 1) + price Λ * ∑ c, m c ≤ ∑ c : RayClass, ∑ p ∈ primesAt η (P, u, c.lift), gain b Λ p →
    ∃ c y, N.posn y = (0, 0, -c) ∧ ∀ S, (windowOn Θ (primesAt η (P, u, c.lift))).real S ≤ m c → ∃ (x : Fin K → PrimePlace L) (z : Fin K → Z),
      ‖(K : ℝ)⁻¹ • ∑ j, b (x j).1 • f (still N (z j) * y)‖ + γ ≤ (∑ j, b (x j).1 ^ 2) / (2 * K) ∧
        ∀ j, x j ∉ S ∧ (x j).1 ∈ primesAt η (P, u, c.lift) ∧ |b (x j).1| ≤ Λ ∧ IsFrob N (x j) (z j) := by
  filter_upwards [F.exists_place phase sq no h (by positivity : 0 < 3 * γ) c one u big] with P e m le
  obtain ⟨j, y, eq, e⟩ := e m (by linarith)
  refine ⟨j, y, eq, fun S few => ?_⟩
  obtain ⟨a, le⟩ := exists_samples (α := {a : PrimePlace L × Z // a.1 ∉ S ∧ a.1.1 ∈ primesAt η (P, u, j.lift) ∧ |b a.1.1| ≤ Λ ∧ IsFrob N a.1 a.2}) (Λ := Λ)
    (M := γ * (Λ / γ) ^ 2) (V := fun a => b a.1.1.1 • f (still N a.1.2 * y)) (q := fun a => b a.1.1.1 ^ 2 / 2 - 3 * γ) (by positivity)
    (fun a => by grw [norm_smul, one, mul_one]; exact a.2.2.2.1) (fun w n => let ⟨x, z, s, h⟩ := e S few w n; ⟨⟨(x, z), s⟩, h⟩) K
  have p : (0 : ℝ) < K := (sq_nonneg _).trans_lt many
  refine ⟨fun j => (a j).1.1, fun j => (a j).1.2, ?_, fun j => (a j).2⟩
  rw [show Λ ^ 2 / (2 * (γ * (Λ / γ) ^ 2)) = γ / 2 by field_simp] at le
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Fin.sum_const, nsmul_eq_mul, ← Finset.sum_div] at le
  rw [norm_smul_of_nonneg (by positivity), ← div_div, le_div_iff₀' p, mul_add, mul_inv_cancel_left₀ p.ne']
  nlinarith

end RankTwoForms.Arithmetic
