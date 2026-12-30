import Gln.GaussianModel.Foundations.Motives.NumberFields.Faithful.CrossingRule
import Gln.GaussianModel.LanglandsGroup.Models.Scale.Theta.Separation

open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.Fields GaussianFoundations.Motives.Fields.Faithful
namespace LanglandsGroupTheory.AnyScale.Fields.Faithful
open Finset Filter Topology MeasureTheory GaussianFoundations.Theta
open Ideles hiding Class
variable {K : Type} [Field K] [NumberField K] {L : Lin} [World L] {𝓜 𝓜' : LargeMatrices K L} {C C' ε : ℝ} {𝒰 : Ultrafilter ℕ}

theorem count_le_one (X : Line 𝓜) {g k : ℕ} (p : 0 < g * k) : X.count g k ≤ 1 :=
  expect_le (nonempty_range_iff.2 p.ne') fun _ m => expect_le nonempty_range_add_one fun _ _ =>
    div_le_one_of_le₀ (by simpa using X.rk_sections_le m _) (by positivity)

variable [Reductions L] [AnyScale.Lines 𝓜] [AnyScale.Lines 𝓜'] [PrimeFacts K] (T : Test 𝓜) (B : Bubbles 𝓜 C) (H : ∀ k > 0, ∀ᶠ m in 𝒰, 0 < m ∧ k ∣ m)
include H

include B

theorem count_near {g : ℕ} (g0 : 0 < g) (e : 0 < ε) :
    ∀ᶠ x in fine K, ∀ x', inorm x' ≤ inorm x → ∀ᶠ m in 𝒰, T.count g (m / g) x ≤ T.count g (m / g) x' + ε := by
  have c := B.one_le
  have pos : ∀ᶠ m in 𝒰, 0 < g * (m / g) := (H g g0).mono fun m h => by rw [Nat.mul_div_cancel' h.2]; exact h.1
  obtain ⟨b₁, p1, F⟩ := Test.exists_fits 𝓜 (h := ε / 4 / C) (by positivity)
  obtain ⟨V, v, -, N⟩ := T.exists_near (ε := ε / 4) (by positivity)
  obtain ⟨b, b0, N⟩ := eventually_fine.1 (N.and (tendsto_inorm.eventually_le_const (div_pos p1 (Real.exp_pos 1))))
  let S := {r | ∃ x, inorm x ≤ b ∧ ∀ᶠ m in 𝒰, T.count g (m / g) x ≤ r}
  have ne : S.Nonempty := ⟨1, realIdele K (-Real.log b), by simp [Real.exp_log b0], pos.mono fun m p =>
    (mean_mono (T.integrable _ (·.count g (m / g))) (integrable_const 1) fun _ _ => count_le_one _ p).trans (by simp)⟩
  have bdd : BddBelow S := ⟨0, fun r ⟨x, _, h⟩ => (integral_nonneg fun z => Line.count_nonneg ..).trans h.exists.choose_spec⟩
  obtain ⟨r, ⟨x₀, l0, low⟩, lt⟩ := Real.lt_sInf_add_pos ne (ε := ε / 4) (by positivity)
  filter_upwards [Theta.exists_prime v (F T) x₀, tendsto_inorm.eventually_le_const b0] with x ⟨p, F, v, s⟩ l x' l'
  have high : ∀ᶠ m in 𝒰, ¬T.count g (m / g) x' ≤ r - ε / 4 :=
    Ultrafilter.eventually_not.2 fun h => by linarith [csInf_le bdd ⟨x', l'.trans l, h⟩]
  filter_upwards [pos, low, high] with m m0 low high
  have h1 := Test.count_prime B (F _ (s.trans ((le_div_iff₀' (Real.exp_pos 1)).1 (N x₀ l0).2))) m0 1
  rw [pow_one, div_mul_cancel, mul_div_cancel₀ _ (by positivity)] at h1
  have h2 : T.count g (m / g) (x / primeIdele p) ≤ 1 * T.count g (m / g) x₀ + ε / 4 :=
    mean_le_affine (T.integrable _ (·.count g _)) (T.integrable _ (·.count g _)) _ _ fun z k => by
      rw [one_mul]; exact ((N x₀ l0).1 _ v z k).2 g _
  linarith

theorem congruent (e : 0 < ε) : ∀ᶠ g : ℕ in atTop, ∀ᶠ p in cofinite, ∀ j : ℕ, ∀ᶠ x in fine K, ∀ᶠ m : ℕ in 𝒰,
    meanDist (((g : ℝ)⁻¹ * m / inorm x * Real.log (pnorm p)) • 𝓜.div (some p)) (T.val m (x * primeIdele p ^ j)) (T.val m x) ≤ ε := by
  obtain ⟨C', -, cong⟩ := Test.exists_congruent B
  filter_upwards [eventually_gt_atTop 0, (tendsto_const_div_atTop_nhds_zero_nat C').eventually_le_const e] with g g0 small
  obtain ⟨b, b0, cong⟩ := cong g g0
  filter_upwards [cong T] with p cong j
  filter_upwards [tendsto_inorm.eventually_le_const b0, count_near T B H g0 (ε := (g : ℝ)⁻¹ ^ 2) (by positivity)] with x l near
  filter_upwards [H g g0, near _ (inorm_mul_prime x p j)]
  rintro _ ⟨m0, k, rfl⟩ near
  rw [Nat.mul_div_cancel_left _ g0] at near
  exact (cong k (Nat.pos_of_mul_pos_left m0) x l j near _ le_rfl).trans small

theorem invariant (T' : Test 𝓜') (B' : Bubbles 𝓜' C') (τ : Place K ≃ Place K) (div : ∀ p, 𝓜'.div (some p) = 𝓜.div (some (τ p)))
    (norm : ∀ p, pnorm (τ p) = pnorm p) (same : ∀ x, ∀ ε > 0, ∀ᶠ m in 𝒰, ∀ z ∈ cube K 1, dist (T'.val m x z) (T.val m x z) ≤ ε) (e : 0 < ε) :
    ∀ᶠ p in cofinite, ∀ j : ℕ, ∀ᶠ x in fine K, ∀ᶠ m in 𝒰, meanDist 0 (T.val m ((primeIdele (τ p) / primeIdele p) ^ j * x)) (T.val m x) ≤ 6 * ε := by
  obtain ⟨g, g0, h, h'⟩ := ((eventually_gt_atTop 0).and ((congruent T B H e).and (congruent T' B' H e))).exists
  filter_upwards [τ.injective.tendsto_cofinite.eventually h, h',
    (tendsto_log_pnorm.const_div_atTop (4 * (C * radiusSize K + 1) * g)).eventually_le_const e] with p h h' big j
  have lp := log_pnorm_pos p
  have one : inorm ((primeIdele (τ p) / primeIdele p) ^ j) = 1 := by
    rw [map_pow, map_div, inorm_primeIdele, norm, ← inorm_primeIdele, div_self (inorm_pos _).ne', one_pow]
  have eq x : (primeIdele (τ p) / primeIdele p) ^ j * x * primeIdele p ^ j = x * primeIdele (τ p) ^ j := by
    rw [mul_right_comm, ← mul_pow, div_mul_cancel, mul_comm]
  generalize (primeIdele (τ p) / primeIdele p) ^ j = u at *
  have t : Tendsto (u * ·) (fine K) (fine K) := tendsto_comap_iff.2 (by simpa [Function.comp_def, one] using tendsto_inorm)
  filter_upwards [h j, t.eventually (h' j), tendsto_inorm.eventually_le_const one_pos] with x h h' x1
  filter_upwards [h, h', same (u * x) ε e, same (x * primeIdele (τ p) ^ j) ε e, H 1 one_pos,
    le_atTop H ((tendsto_const_div_atTop_nhds_zero_nat C).eventually_le_const (by positivity : 0 < ε / 4))] with m h h' s s' ⟨m0, _⟩ thick
  rw [norm] at h
  rw [eq, map_mul, one, one_mul, div] at h'
  have x0 := inorm_pos x
  set V := ((g : ℝ)⁻¹ * m / inorm x * Real.log (pnorm p)) • 𝓜.div (some (τ p))
  have h3 := T.meanDist_liouville B (x := x) (x' := u * x) (V := V) m0 x1 (by simp [one])
    (.smul ⟨𝓜.div_nonneg _, by simp [𝓜.divisorDegree_div]⟩ (by positivity))
  have h4 : 4 * ((C * radiusSize K + 1) * (m / inorm x)) / ddeg V ≤ ε := le_of_eq_of_le (by rw [map_smul, 𝓜.divisorDegree_div, smul_eq_mul]; field) big
  have st := T.isStep_val m
  have h5 := (abs_le.1 (abs_meanDist_sub (V := V) (T'.isStep_val m (x * primeIdele (τ p) ^ j)) (T'.isStep_val m (u * x))
    (st (x * primeIdele (τ p) ^ j)) (st (u * x)))).1
  have h6 := meanDist_triangle (V := V) (st (u * x)) (st (x * primeIdele (τ p) ^ j)) (st x)
  rw [meanDist_comm (g := T.val m (x * _))] at h6
  linarith [meanDist_le (V := V) s, meanDist_le (V := V) s']

end LanglandsGroupTheory.AnyScale.Fields.Faithful
