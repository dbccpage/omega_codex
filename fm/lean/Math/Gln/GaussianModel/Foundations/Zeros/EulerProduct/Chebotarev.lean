import Gln.GaussianModel.Foundations.Zeros.RiemannZeta.PrimeCounting
import Gln.GaussianModel.Foundations.Zeros.HarmonicAnalysis.TestFunctions

noncomputable section
namespace GaussianFoundations.Zeros.Zeta
open Filter Topology Set MeasureTheory Real Asymptotics
open scoped ContDiff
variable {Z : Flow} {θ : ℕ → Z} {N : ℕ} {φ : ℝ → ℝ} {χ f g : Z → ℂ} {A : Z → ℝ} {u v : ℂ}

def Counts (θ : ℕ → Z) (χ : Z → ℂ) : Prop := ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
  (fun x => (∑' p : Nat.Primes, log p.1 * χ (θ p) * f (log p.1 - x)) - exp x * (∫ g, χ g ∂haar Z) * (∫ ξ, exp ξ * f ξ : ℝ))
    =O[atTop] fun x => exp (x / 2)

def Averages (θ : ℕ → Z) (f : Z → ℂ) (v : ℂ) : Prop := ∃ T : ℝ → ℂ, Tendsto T atTop (𝓝 v) ∧
  ∀ᶠ x in atTop, HasSum (fun p : Nat.Primes => (log p.1 / p.1 : ℝ) * f (θ p * Z.real (-x))) (T x)

theorem Averages.add : Averages θ f u → Averages θ g v → Averages θ (fun z => f z + g z) (u + v) :=
  fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, a.add c, (b.and d).mono fun _ h => by simpa only [mul_add] using h.1.add h.2⟩

theorem Averages.map (L : ℂ →L[ℝ] ℂ) : Averages θ f u → Averages θ (fun z => L (f z)) (L u) :=
  fun ⟨_, a, b⟩ => ⟨_, (L.continuous.tendsto _).comp a, b.mono fun _ h => (h.mapL L).congr_fun fun _ => (L.map_smul _ _).symm⟩

variable (pos : ∀ p : ℕ, p.Prime → N ≤ p → Z.pos (θ p) = log p) (count : ∀ χ ∈ Irr Z, Counts θ χ)
include pos count

theorem averages_span (d : ContDiff ℝ ∞ φ) (c : HasCompactSupport φ) (m : χ ∈ Submodule.span ℂ (Irr Z)) :
    Averages θ (fun z => φ (Z.pos z) * χ z) ((∫ ξ, φ ξ : ℝ) * ∫ g, χ g ∂haar Z) := by
  refine And.right (a := Continuous χ) ?_
  induction m using Submodule.span_induction with
  | zero => exact ⟨continuous_const, fun _ => 0, by simp, by simp⟩
  | add χ ψ _ _ a b =>
    obtain ⟨k, a⟩ := a; obtain ⟨l, b⟩ := b
    simp only [Pi.add_def, mul_add]
    rw [integral_add (integrable_haar (by fun_prop)) (integrable_haar (by fun_prop)), mul_add]
    exact ⟨k.add l, a.add b⟩
  | smul c χ _ a => exact ⟨a.1.const_smul c, by simpa [integral_const_mul, mul_left_comm c] using a.2.map (c • .id ℝ ℂ)⟩
  | mem χ m =>
    have T := ((isBigO_refl (fun x => (exp x)⁻¹) _).smul (count χ m (fun ξ => exp (-ξ) * φ ξ) (by fun_prop) c.mul_left)).trans_tendsto
      ((tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_div_const two_pos)).congr fun x => by simp [← exp_neg, ← exp_add]; ring)
    refine ⟨Irr.continuous m, _, zero_add (M := ℂ) (_ * _) ▸ T.add_const _, ?_⟩
    obtain ⟨L, l⟩ := exists_width c
    filter_upwards [(finite_Iio N).eventually_all.2 fun p _ => (eventually_gt_atTop (Z.pos (θ p) + L)).and (eventually_gt_atTop (log p + L))] with x far
    convert (hasSum_upTo (fun p => log p * χ (θ p) * (exp (-(log p - x)) * φ (log p - x) : ℝ)) (x + L) fun p n => by
      linarith [(l _ (right_ne_zero_of_mul (Complex.ofReal_ne_zero.1 (right_ne_zero_of_mul n)))).2]).summable.hasSum.const_smul (exp x)⁻¹ using 1
    · ext p
      have : φ (Z.pos (θ p * Z.real (-x))) = φ (log p.1 - x) := by
        obtain k | k := le_or_gt N p
        · simp [pos p p.2 k, sub_eq_add_neg]
        have zero {ξ} (h : ξ < -L) : φ ξ = 0 := by_contra fun n => (l _ n).1.not_gt h
        rw [Z.pos_mul, Z.pos_real, zero, zero] <;> linarith [far p k]
      rw [this, Irr.comm m, Irr.real_mul m, neg_sub, exp_sub, exp_log (mod_cast p.2.pos)]
      simp; field_simp
    · simp [exp_neg, mul_sub]; field_simp; ring

theorem averages_test (t : A ∈ flowTestFunctions Z) : Averages θ (fun z => (∫ g, A (g * z * (g : Z)⁻¹) ∂haar Z : ℝ)) (∫ z, A z : ℝ) := by
  induction t using flowTestFunctions.induction with
  | gen φ p d c m =>
    have k := polys.continuous m
    have e : ∫ z, ∫ g, p (g * z * (g : Z)⁻¹) ∂haar Z ∂haar Z = ∫ z, p z ∂haar Z := by
      have (g : Z.ker) : ∫ z, p (g * z * (g : Z)⁻¹) ∂haar Z = ∫ z, p z ∂haar Z :=
        (integral_mul_left_eq_self (fun z : Z.ker => p (z * (g : Z)⁻¹)) g).trans (integral_mul_right_eq_self (fun z : Z.ker => p z) g⁻¹)
      rw [integral_integral_swap_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)]; simp [this]
    have re {f : Z.ker → ℂ} (c : Continuous f) : ∫ g, (f g).re ∂haar Z = (∫ g, f g ∂haar Z).re := integral_re (integrable_haar c)
    convert (averages_span pos count d c (polys.mean_conj m)).map (Complex.ofRealCLM.comp Complex.reCLM) using 1
    · ext z
      simp only [Z.pos_mul, Z.pos_inv, add_neg_cancel_comm]
      rw [integral_const_mul, re (by fun_prop)]; simp
    · rw [e, integral_pos_mul φ (c := fun z => (p z).re) (by simp [polys.real_mul m]), re (by fun_prop)]; simp
  | add A B a b u v =>
    have := flowTestFunctions.continuous a
    have := flowTestFunctions.continuous b
    convert u.add v using 1
    · ext z; exact mod_cast integral_add (integrable_haar (by fun_prop)) (integrable_haar (by fun_prop))
    · exact mod_cast integral_add (flowTestFunctions.isBdd a).integrable (flowTestFunctions.isBdd b).integrable

theorem eventually_lt (k : Continuous A) (c : HasCompactSupport A) (comm : ∀ x y, A (x * y) = A (y * x)) {r : ℝ} (lt : ∫ z, A z < r) :
    ∀ᶠ x in atTop, ∑' p : Nat.Primes, log p.1 / p.1 * A (θ p * Z.real (-x)) < r := by
  obtain ⟨L, l⟩ := (c.image Z.continuous_pos).isBounded.subset_ball 0
  rw [image_subset_iff] at l
  obtain ⟨ε, p, small⟩ := exists_pos_mul_lt (sub_pos.2 lt) (volume.real (Z.pos ⁻¹' Metric.ball 0 L))
  obtain ⟨B, t, s, le⟩ := flowTestFunctions.dense k c Metric.isOpen_ball l p
  obtain ⟨T, lim, sum⟩ := averages_test pos count t
  have near := (le_norm_self _).trans (norm_setIntegral_le_of_norm_le_const (f := fun z => B z - A z) (C := ε)
    ((Z.volume_preimage_pos measurableSet_ball).trans_lt (measure_ball_lt_top (x := 0) (r := L))) fun z _ => abs_le.2 (by constructor <;> linarith [le z]))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z n => by simp [image_eq_zero_of_notMem_tsupport (n <| l ·), image_eq_zero_of_notMem_tsupport (n <| s ·)],
    integral_sub (flowTestFunctions.isBdd t).integrable (k.integrable_of_hasCompactSupport c)] at near
  filter_upwards [sum, ((Complex.continuous_re.tendsto _).comp lim).eventually_lt_const (u := r) (by rw [Complex.ofReal_re]; linarith)] with x sum
  refine lt_of_le_of_lt (hasSum_le (fun p => ?_) (Summable.hasSum (summable_of_hasFiniteSupport ?_)) (Complex.hasSum_re sum))
  · have := flowTestFunctions.continuous t
    rw [Complex.re_ofReal_mul, Complex.ofReal_re]
    generalize θ p * Z.real (-x) = z
    exact mul_le_mul_of_nonneg_left (le_trans (by simp [comm _ _⁻¹]) (integral_mono (f := fun g : Z.ker => A (g * z * (g : Z)⁻¹))
      (integrable_haar (by fun_prop)) (integrable_haar (by fun_prop)) fun _ => (le _).1)) (by positivity)
  · refine (((finite_Iio N).union (upTo (x + L)).finite_toSet).preimage Nat.Primes.coe_nat_injective.injOn).subset fun p n =>
      (lt_or_ge p.1 N).imp_right fun k => mem_upTo.2 ⟨?_, p.2⟩
    have := (le_norm_self _).trans_lt (mem_ball_zero_iff.1 (l (subset_tsupport _ (right_ne_zero_of_mul n))))
    rw [Z.pos_mul, Z.pos_real, pos p p.2 k] at this; linarith

theorem chebotarev (A : Z → ℝ) (k : Continuous A) (c : HasCompactSupport A) (comm : ∀ x y, A (x * y) = A (y * x)) :
    Tendsto (fun x => ∑' p : Nat.Primes, log p.1 / p.1 * A (θ p * Z.real (-x))) atTop (𝓝 (∫ z, A z)) :=
  tendsto_order.2 ⟨fun r l => by
    simpa [tsum_neg] using eventually_lt pos count k.neg c.neg (by simpa) (r := -r) (by simpa [integral_neg]), fun _ => eventually_lt pos count k c comm⟩

end GaussianFoundations.Zeros.Zeta
