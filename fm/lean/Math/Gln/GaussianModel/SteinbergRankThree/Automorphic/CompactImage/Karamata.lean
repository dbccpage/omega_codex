import Gln.GaussianModel.SteinbergRankThree.Automorphic.PrimeMeans
import Gln.GaussianModel.RankTwo.Automorphic.Primes.HeckeResidues

noncomputable section
namespace SteinbergRankThree.Analysis.Image
open Filter Topology Finset Real Polynomial
open Automorphic (Residue primeWeight primeWeight_nonneg mem_primes pnorm_pos onPrimes)
variable {F : Type} [Field F] [NumberField F] {g : Place F → ℂ} {r : ℂ} {C : ℝ}

def Abel (g : Place F → ℂ) (φ : ℝ → ℝ) (r : ℂ) : Prop := ∃ A : ℝ → ℂ, Tendsto A atTop (𝓝 r) ∧
  ∀ x > 1, HasSum (fun v => ((log x)⁻¹ * primeWeight v * φ (exp (-(log (pnorm v) / log x))) : ℝ) * g v) (A x)

theorem abel_pow (h : Residue g 0 r) (n : ℕ) : Abel g (· ^ (n + 1)) (r / (n + 1)) := by
  obtain ⟨B, l, t, s⟩ := h
  have z := tendsto_log_atTop.inv_tendsto_atTop
  have pos {x : ℝ} (o : 1 < x) : 0 < (n + 1) * (log x)⁻¹ := by have := log_pos o; positivity
  have t := t.comp (f := fun x => Complex.ofReal ((n + 1) * (log x)⁻¹)) (tendsto_nhdsWithin_iff.2
    ⟨by simpa using (z.const_mul (n + 1 : ℝ)).ofReal, (eventually_gt_atTop 1).mono fun _ => pos⟩)
  have t := (z.ofReal.mul t).const_add (r / (n + 1))
  rw [Complex.ofReal_zero, zero_mul, add_zero] at t
  refine ⟨_, t, fun x o => ?_⟩
  have := Complex.ofReal_ne_zero.2 (log_pos o).ne'
  convert (s ((n + 1) * (log x)⁻¹ : ℝ) (pos o)).mul_left (log x : ℂ)⁻¹ using 1
  · ext v; simp only [← exp_nat_mul]; generalize log (pnorm v) = y; push_cast; ring_nf
  · simp; field_simp

theorem abel_poly (h : Residue g 0 0) (p : ℝ[X]) : Abel g (fun y => p.eval y * y) 0 := by
  induction p using Polynomial.induction_on' with
  | add p q a b =>
    obtain ⟨A, a, s⟩ := a; obtain ⟨B, b, t⟩ := b
    exact ⟨fun x => A x + B x, by simpa using a.add b, fun x o => ((s x o).add (t x o)).congr_fun fun v => by simp; ring⟩
  | monomial n c =>
    obtain ⟨A, a, s⟩ := abel_pow h n
    exact ⟨fun x => c * A x, by simpa using a.const_mul (c : ℂ), fun x o => ((s x o).mul_left _).congr_fun fun v => by simp; ring⟩

theorem exists_poly_step {a ε : ℝ} (p : 0 < a) (e : 0 < ε) {b} (l : a < b) : ∃ p : ℝ[X], ∀ y ∈ Set.Icc 0 1,
    |(if b ≤ y then 1 else 0) - p.eval y * y| ≤ ε * y + if a ≤ y ∧ y < b then 1 else 0 := by
  obtain ⟨θ, zero, one, mem⟩ := exists_continuous_zero_one_of_isClosed (isClosed_Iic (a := a)) (isClosed_Ici (a := b)) (by simpa)
  obtain ⟨P, h⟩ := exists_polynomial_near_of_continuousOn 0 1 (fun y => θ y / max a y)
    (θ.continuous.div (by fun_prop) fun _ => by positivity).continuousOn ε e
  refine ⟨P, fun y i => ?_⟩
  have : θ y / max a y * y = θ y := by
    rcases le_or_gt y a with k | k
    · simp [zero k]
    rw [max_eq_right k.le, div_mul_cancel₀ _ (p.trans k).ne']
  have k : |P.eval y * y - θ y| ≤ ε * y := by grw [← this, ← sub_mul, abs_mul, h y i, abs_of_nonneg i.1]
  have z : y ≤ a → θ y = 0 := (zero ·)
  have o : b ≤ y → θ y = 1 := (one ·)
  obtain ⟨_, _⟩ := mem y; obtain ⟨_, _⟩ := abs_le.1 k
  rw [abs_le]
  split_ifs with u v v
  · linarith
  · constructor <;> linarith
  · constructor <;> linarith [o v]
  · constructor <;> linarith [z (le_of_not_ge fun k => u ⟨k, not_le.1 v⟩)]

theorem hasMean_onPrimes (b : ∀ v, ‖g v‖ ≤ C) (h : Residue g 0 0) : HasMean (onPrimes g) 0 := by
  refine NormedAddGroup.tendsto_nhds_zero.2 fun η η0 => ?_
  obtain ⟨ε, p, small⟩ := exists_pos_mul_lt η0 (2 * C)
  obtain ⟨P, near⟩ := exists_poly_step (exp_pos (-(1 + ε))) p (b := exp (-1)) (exp_lt_exp.2 (by linarith))
  obtain ⟨A, a, s⟩ := abel_poly h P
  obtain ⟨B, c, t⟩ := abel_pow (Automorphic.Primes.mean_one (F := F) 0) 0
  have one := hasMean_const (F := F) (1 : ℝ)
  filter_upwards [eventually_gt_atTop 1, (a.norm.add (((((Complex.continuous_re.tendsto _).comp c).const_mul ε).add
    ((one.tendsto_rpow (b := 1 + ε) (by positivity)).sub (one.tendsto_rpow zero_le_one))).mul_const C)).eventually_lt_const (u := η)
      (by simp; linarith)] with x o k
  have L := log_pos o
  have mem (v : Place F) (y : ℝ) : exp (-y) ≤ exp (-(log (pnorm v) / log x)) ↔ pnorm v ≤ x ^ y := by
    rw [exp_le_exp, neg_le_neg_iff, div_le_iff₀ L, le_rpow_iff_log_le (pnorm_pos v) (by positivity)]
  have fin {V : Type} [NormedAddCommGroup V] (s : Finset (Place F)) (f : Place F → V) : HasSum (Set.indicator s f) (∑ v ∈ s, f v) :=
    hasSum_subtype_iff_indicator.1 (s.hasSum f)
  refine lt_of_le_of_lt ?_ k
  grw [norm_le_norm_add_norm_sub' _ (A x), add_le_add_iff_left, ← smul_sub, mertensSum_sub _ (rpow_le_rpow_of_exponent_le o.le (by linarith)), smul_sum, smul_sum]
  refine ((fin _ _).sub (s x o)).norm_le_of_bounded ((((Complex.hasSum_re (t x o)).mul_left ε).add (fin _ _)).mul_right C) fun v => ?_
  have near := near (exp (-(log (pnorm v) / log x))) ⟨exp_nonneg _, exp_le_one_iff.2 (neg_nonpos.2 (by positivity))⟩
  simp only [← not_le, mem, rpow_one] at near
  classical
  simp only [Set.indicator_apply, mem_coe, mem_filter, mem_primes, rpow_one, ← not_le, onPrimes, primeWeight, mul_one, Complex.ofReal_re, zero_add, pow_one]
  have c0 := (norm_nonneg _).trans (b v)
  have w := Automorphic.weight_pos v
  generalize exp _ = y at near ⊢; generalize log (pnorm v) / pnorm v = u at w ⊢
  by_cases q : (pnorm v).Prime; swap
  · simp only [q, ite_false, smul_zero, ite_self, mul_zero, zero_mul, Complex.ofReal_zero, sub_self, norm_zero]; positivity
  have := mul_le_mul_of_nonneg_left (mul_le_mul near (b v) (norm_nonneg _) ((abs_nonneg _).trans near)) (a := (log x)⁻¹ * u) (by positivity)
  rw [← norm_eq_abs, ← norm_smul, ← norm_smul_of_nonneg (by positivity)] at this
  simp only [q, ite_true]
  refine (congrArg norm ?_).trans_le (this.trans_eq ?_) <;> split_ifs <;> (try simp only [Complex.real_smul, smul_eq_mul]) <;> (try push_cast) <;> ring

theorem hasMean_of_residue (b : ∀ v, ‖g v‖ ≤ C) (h : Residue g 0 r) : HasMean g r := by
  have le v : ‖g v + -r‖ ≤ C + ‖-r‖ := norm_add_le_of_le (b v) le_rfl
  refine (((hasMean_onPrimes le (by simpa using h.add ((Automorphic.Primes.mean_one 0).mul (-r)))).add (hasMean_const r)).add
    (hasMean_of_tendsto (g := fun v => if (pnorm v).Prime then 0 else g v + -r) (m := 0) (fun v => le_trans (by split_ifs <;> simp) (le v))
      (tendsto_nhds_of_eventually_eq (Automorphic.eventually_prime.mono fun v p => by simp [p])))).of_eq (fun v => ?_) (by simp)
  unfold onPrimes; split_ifs <;> ring

end SteinbergRankThree.Analysis.Image
