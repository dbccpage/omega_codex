import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.Theta.Defs
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.LowerBound.Cutoff.OneVariableFactor
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Interpolation.RationalMatrices
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Interpolation.PolynomialSequences

noncomputable section

namespace SteinbergRankThree.Coordinates.Theta
open Filter Topology Maass Half Real
open scoped NNReal

variable [Datum] {σ : Scale}

def binomFn (m : ℕ) (k : Fin 3 → ℕ) (y : AffineLeaf) : Cl := (binom₃ y.1.vec m k).eval y.2

theorem binomFn_eq (m k y) : binomFn m k y = ∏ j, (binom y.1.vec m (k j)).eval (y.2 j) := by rw [binomFn, binom₃_eq, eval_pure₃]

theorem Cutoff.isFn_ratio (𝕜 : Coef) (j x x') : IsFn 𝕜 fun y : AffineLeaf => (y.2 j - dot y.1.vec x) / dot y.1.vec x' :=
  (((isFn_apply j).comp isFn_snd).sub (Hs.isFn_form isFn_fst x)).div (Hs.isFn_form_inv isFn_fst x')

theorem isFn_binomFn (𝕜 : Coef) (m k) : IsFn 𝕜 (binomFn m k) := by
  simp only [funext (binomFn_eq m k), binom, Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
    inv_mul_eq_div]
  exact .prod fun j _ => .prod fun t _ => Cutoff.isFn_ratio _ j _ _

structure IsCutoff (v w M : ℝ) (ρ m : ℕ) (χ : σ → AffineLeaf → Cl) (Ψ : AffineLeaf → ℝ) : Prop where
  isFn (i) : IsFn ⊥ (χ i)
  near : ∀ᶠ i in σ.𝒰, ∀ z ∈ region Hs ρ, ∀ a ∈ matricesWithRowsInSubgroup m, exp (-σ.N i) ≤ ‖χ i (z, site z.vec a)‖ ∧
    ∀ y ∈ disc ((z, 0) : AffineLeaf) ((ℓ : ℝ≥0) ^ (ρ + 1))⁻¹, ‖χ i (y.1, site y.1.vec a + y.2)‖ = ‖χ i (z, site z.vec a)‖
  le (R) : ∀ᶠ i in σ.𝒰, ∀ y ∈ region AffineLeaf R, ∀ k : Idx (fun _ => m) v i,
    ‖χ i y * binomFn m (fun j => k j) y‖ ≤ exp ((1 + w * growth y - Ψ y) * σ.N i)
  nonneg (y) : 0 ≤ Ψ y
  decay (R : ℕ) (t : ℝ) : ∃ B, ∀ y : AffineLeaf, y.1 ∈ region Hs R → B ≤ ‖y.2‖ → t ≤ Ψ y
  far : ∀ y : AffineLeaf, y.1 ∈ region Hs ρ → ‖y.2‖ ≤ 1 → ∀ a ∉ matricesWithRowsInSubgroup m, M ≤ Ψ (y.1, site y.1.vec a + y.2)

namespace Cutoff
open Coordinates.Cutoff

theorem norm_dot_eq {z y : Hs} {r} (l : r * height z < 1) (d : y ∈ disc z r) (x) : ‖dot y.vec x‖ = ‖dot z.vec x‖ := by
  obtain rfl | n := eq_or_ne x 0
  · simp
  obtain ⟨c, n, e⟩ := exists_norm_smul n
  have e : ‖y.form (c • x)‖ = ‖z.form (c • x)‖ := by
    simp only [← Hs.wall_coord]; exact congrArg NNReal.toReal (nnnorm_wall_eq l d ⟨_, e, rfl⟩)
  simp only [map_smul, norm_smul] at e
  exact mul_left_cancel₀ (norm_ne_zero_iff.2 n) e

variable (σ) {v w : ℝ}

theorem eventually_error (p : 0 ≤ w) (m : ℕ) (B : ℝ) :
    ∀ᶠ i in σ.𝒰, slack B * log (↑(⌊w * σ.N i⌋₊ * ℓ ^ (3 * (m + stdLevel σ i))) + 2) ≤ 1 / 18 * σ.N i := by
  filter_upwards [eventually_slack_le (δ := 1 / 18) ((isLevel_stdLevel σ).add m).poly w (slack B) (by simp)] with i l
  grw [← log_pow, log_le_iff_le_exp (by positivity), ← l, unitDeg, add_comm m]
  push_cast; grw [Nat.floor_le (by positivity), mul_assoc]

theorem eventually_one_le (p : 0 < v) : ∀ᶠ i in σ.𝒰, 1 ≤ v * σ.N i :=
  ((tendsto_natCast_atTop_atTop.comp σ.tendsto_N).const_mul_atTop p).eventually_ge_atTop 1

theorem eventually_le_pow (B : ℝ) : ∀ᶠ m : ℕ in atTop, B ≤ ℓ ^ m := (tendsto_pow_atTop_atTop_of_one_lt RowVol.one_lt).eventually_ge_atTop B

theorem eventually_factor_le (p : 0 < v) (l : v < w) (m : ℕ) (B C : ℝ) :
    ∀ᶠ i in σ.𝒰, ∀ z : Fin 3 → Cl, HasBoundedDistortion z B → ∀ ζ, ‖ζ‖ ≤ C → ∀ k < ⌈v * unitDeg (fun _ => m) i⌉₊,
      ‖factor z m (stdLevel σ i) (⌊w * σ.N i⌋₊ * ℓ ^ (3 * m)) ζ * (binom z m k).eval ζ‖ ≤
        exp ((1 / 3 + w * potential z (Metric.infDist ζ (.range (dot z))) - (w - v) / 2 * depth z m (reach z m ζ)) * σ.N i) := by
  have q := p.trans l
  obtain ⟨η, ⟨o, s⟩, η0⟩ : ∃ η : ℝ, (η ≤ 1 ∧ w * (η * (B ^ 3 * (C + 1) ^ 2)) ≤ 1 / 6) ∧ 0 < η :=
    (((eventually_le_nhds one_pos).and (((Continuous.tendsto' (by fun_prop) 0 0 (by simp))).eventually_le_const (by simp))).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := .Ioi 0)) |>.exists
  filter_upwards [eventually_error σ q.le m B, eventually_one_le σ (half_pos (sub_pos.2 l)), eventually_one_le σ (mul_pos p η0),
    ((isLevel_stdLevel σ).add m).tendsto.eventually (eventually_le_pow (B * (C + (C + 1))))] with i E a b c z h ζ u k K
  have n := Nat.lt_floor_add_one (w * σ.N i)
  obtain ⟨_, ⟨x, rfl⟩, X⟩ := (Metric.infDist_lt_iff (x := ζ) (Set.range_nonempty (dot z))).1 (lt_add_of_pos_right _ η0)
  set δ := Metric.infDist ζ (.range (dot z))
  have δ0 : 0 ≤ δ := Metric.infDist_nonneg
  have d : δ + η ≤ C + 1 := add_le_add ((Metric.infDist_le_dist_of_mem (Set.mem_range_self 0)).trans (by simpa)) o
  rw [dist_eq_norm] at X
  refine (norm_factor_mul_le h E (x := x) ?_ X.le ?_ (zero_le_one.trans a) ?_).trans (exp_le_exp.2 ?_)
  · have := h.pos
    grw [mem_rowBall_iff_norm_le, (h x).2, norm_le_insert ζ (dot z x), X, u, d, c, add_comm]
  · grw [← δ0, zero_add]; nlinarith
  · grw [Nat.lt_ceil.1 K, unitDeg]; push_cast; rw [← mul_assoc]; gcongr ?_ * _; linarith
  · have := potential_nonneg z (δ + η)
    grw [Nat.floor_le (by positivity), potential_add_le h δ0 η0.le d]
    nlinarith [(σ.N i).cast_nonneg (α := ℝ)]

theorem eventually_far {B : ℝ} (M : ℝ) : ∀ᶠ m in atTop, ∀ z : Fin 3 → Cl, HasBoundedDistortion z B → ∀ x ∉ levelSubgroup₈ m, ∀ ζ, ‖ζ‖ ≤ 1 →
    M ≤ depth z m (reach z m (dot z x + ζ)) := by
  obtain ⟨r, l, p⟩ := (((tendsto_pow_atTop three_ne_zero).eventually_ge_atTop (3 * M)).and (eventually_ge_atTop 0)).exists
  filter_upwards [eventually_le_pow (B * (r * (ℓ * B) + 1))] with m u z h x o ζ b
  obtain ⟨y, c, e⟩ := exists_nearest z m (dot z x + ζ)
  have q := mul_pos RowVol.pos h.pos
  have a : r * (ℓ * B) ≤ reach z m (dot z x + ζ) := by
    have a := lt_norm_of_notMem h u c o
    grw [show dot z (y - x) = ζ - (dot z x + ζ - dot z y) by rw [map_sub]; ring, norm_sub_le] at a
    linarith
  grw [← depth_mono h a, depth_eq h (by positivity) (by linarith [h.pos]), ← h.le_potential (by positivity), mul_div_cancel_right₀ _ q.ne']
  linarith

end Cutoff

open Coordinates.Cutoff Theta.Cutoff

variable (σ) in
theorem exists_cutoff {v w : ℝ} (p : 0 < v) (l : v < w) (M : ℝ) (ρ : ℕ) : ∀ᶠ m in atTop, ∃ (χ : σ → AffineLeaf → Cl) (Ψ : _), IsCutoff v w M ρ m χ Ψ := by
  choose B h using exists_hasBoundedDistortion_region
  have q := p.trans l
  have ε := half_pos (sub_pos.2 l)
  filter_upwards [eventually_le_pow (B ρ), eventually_far (B := B ρ) (M / ((w - v) / 2))] with m b far
  let ψ (y : AffineLeaf) (j) := depth y.1.vec m (reach y.1.vec m (y.2 j))
  have ψ0 (y j) : 0 ≤ ψ y j := (exists_hasBoundedDistortion y.1.indep).elim fun _ h => depth_nonneg h reach_nonneg
  have one {t y} (j) (a : t / ((w - v) / 2) ≤ ψ y j) : t ≤ (w - v) / 2 * ∑ j, ψ y j :=
    (div_le_iff₀' ε).1 (a.trans (Finset.single_le_sum (fun j _ => ψ0 y j) (Finset.mem_univ j)))
  refine ⟨fun i y => ∏ j, factor y.1.vec m (stdLevel σ i) (⌊w * σ.N i⌋₊ * ℓ ^ (3 * m)) (y.2 j), fun y => (w - v) / 2 * ∑ j, ψ y j,
    fun i => .prod fun j _ => .prod fun t _ => isFn_ratio _ j _ _, ?_, fun R => ?_, fun y => mul_nonneg ε.le (Fintype.sum_nonneg (ψ0 y)), fun R t => ?_,
    fun y r o a n => ?_⟩
  · filter_upwards [eventually_error σ q.le m (B ρ), eventually_one_le σ q] with i E n z r a c
    simp only [norm_prod]
    refine ⟨?_, fun y d => ?_⟩
    · refine le_trans (b := ∏ _ : Fin 3, exp (-2 * (1 / 18 * σ.N i))) ?_ ?_
      · rw [← exp_sum, exp_le_exp, Fin.sum_univ_three]; linarith [(σ.N i).cast_nonneg (α := ℝ)]
      · gcongr with j; exact le_norm_factor (h ρ z r) E b (c j) (by simpa)
    · have o : 1 < (ℓ : ℝ≥0) := mod_cast RowVol.one_lt
      have s := mul_height_lt (r := ((ℓ : ℝ≥0) ^ (ρ + 1))⁻¹) r ((inv_mul_lt_one₀ (by positivity)).2 (pow_lt_pow_right₀ o ρ.lt_succ_self))
      exact Finset.prod_congr rfl fun j _ => norm_factor_eq (h ρ z r) b (c j) (norm_dot_eq s fun j => d (.inl j))
        (sub_zero (y.2 j) ▸ NNReal.coe_le_one.2 ((d (.inr ⟨j, ()⟩)).trans (radius_lt_one s).le))
  · filter_upwards [eventually_factor_le σ p l m (B R) (ℓ ^ R)] with i a y r k
    simp only [mem_region_prod, mem_region_pi, mem_region_line] at r
    rw [binomFn_eq, ← Finset.prod_mul_distrib, norm_prod]
    have a (j) := a _ (h R _ r.1) (y.2 j) (mod_cast r.2 j) _ (k j).2
    grw [Fin.prod_univ_three, a, a, a, ← exp_add, ← exp_add, exp_le_exp]
    simp only [growth, ψ, Fin.sum_univ_three, show y.1.form = dot y.1.vec from rfl]; linarith
  · let r := B R * ℓ ^ m * exp |t / ((w - v) / 2)|
    refine ⟨B R * ℓ ^ m + r + 1, fun y c u => ?_⟩
    obtain ⟨j, u⟩ : ∃ j, B R * ℓ ^ m + r < ‖y.2 j‖ := by contrapose! u; linarith [(pi_norm_le_iff_of_nonempty _).2 u]
    obtain ⟨x, a, e⟩ := exists_nearest y.1.vec m (y.2 j)
    have h := h R _ c
    exact one j ((le_abs_self _).trans ((le_depth h (abs_nonneg _)).trans (depth_mono h
      (show r ≤ _ by linarith [Share.norm_le h a, norm_le_insert' (y.2 j) (dot y.1.vec x)]))))
  · obtain ⟨j, n⟩ := not_forall.1 n
    exact one j (far _ (h ρ _ r) _ n _ ((norm_le_pi_norm _ j).trans o))

end SteinbergRankThree.Coordinates.Theta
