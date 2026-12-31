import Gln.GaussianModel.Foundations.Zeros.RiemannZeta.ExceptionalPrimes
import Gln.GaussianModel.Foundations.Zeros.RiemannZeta.Polarization
import Gln.GaussianModel.Foundations.Zeros.ExplicitFormula.Mollifiers
import Gln.GaussianModel.Foundations.Zeros.HarmonicAnalysis.TestFunctions

noncomputable section
namespace GaussianFoundations.Zeros.Zeta
open Filter Topology Set MeasureTheory Real Asymptotics
open scoped ContDiff
variable {Z : Flow} {𝓔 : Energy Z} {κ : Measure Z} {A B : Z → ℝ} {C α : ℝ}

theorem conv_one_pos (a : Continuous A) (b : Continuous B) (c : HasCompactSupport B) (p : 0 ≤ A) (q : 0 ≤ B) (m : A 1 ≠ 0) (n : B 1 ≠ 0) :
    0 < conv A B 1 :=
  Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1) (by fun_prop) c.mul_left (fun _ => mul_nonneg (p _) (q _)) (by simp [m, n])

theorem exists_plain (𝓔 : Energy Z) : ∃ (B : _) (b : ℝ → ℝ), 𝓔.Tame B ∧ ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ 0 ≤ b ∧ 0 < b 0 ∧
    conv (transpose B) B = fun z => b (Z.pos z) := by
  obtain ⟨A, fin, k, p, -⟩ := 𝓔.bump univ_mem
  let φ : ContDiffBump (0 : ℝ) := default
  have t := flowTestFunctions.comp_pos (Z := Z) φ.contDiff φ.hasCompactSupport
  have a := 𝓔.profile fin
  have tame := (Formula.smooth fin (flowTestFunctions.isBdd t) fun _ => φ.nonneg).1
  have one := conv_one_pos k (flowTestFunctions.continuous t) (flowTestFunctions.compact t) a.nonneg (fun _ => φ.nonneg) p.ne' (φ.pos_of_mem_ball (by simpa using φ.rOut_pos)).ne'
  have plain (y z : Z) (e : Z.pos y = Z.pos z) : conv A (fun z => φ (Z.pos z)) y = conv A (fun z => φ (Z.pos z)) z := by simp [conv_apply', e]
  replace t := flowTestFunctions.bdd_conv t a.isBdd
  generalize conv A (fun z => φ (Z.pos z)) = B at *
  have b := 𝓔.profile tame.fin
  replace t := flowTestFunctions.bdd_conv t b.isBdd.transpose
  refine ⟨B, fun ξ => conv (transpose B) B (Z.real ξ), tame, ?_, (flowTestFunctions.compact t).comp_isClosedEmbedding Z.isometry_real.isClosedEmbedding,
    fun _ => conv_nonneg (transpose_nonneg b.nonneg) b.nonneg _, ?_, funext fun z => ?_⟩
  · generalize conv (transpose B) B = F at t
    induction t using flowTestFunctions.induction with
    | gen φ p d k m => simpa [fun t => mul_one (Z.real t) ▸ polys.real_mul m t 1] using d.mul contDiff_const
    | add _ _ _ _ a b => exact a.add b
  · simpa using conv_one_pos (continuous_transpose tame.2) tame.2 b.compact (transpose_nonneg b.nonneg) b.nonneg (by simpa [transpose] using one.ne') one.ne'
  · simp only [conv_apply']; congr 1; ext y; congr 1; exact plain _ _ (by simp)

variable [Riemann] (h : 𝓔.Crosses κ)
include h

theorem weil : ∃ (b : ℝ → ℝ) (K : ℝ), Continuous b ∧ HasCompactSupport b ∧ 0 ≤ b ∧ 0 < b 0 ∧
    ∀ᶠ x in atTop, ∫ ξ, b (ξ - x) ∂κ.map Z.pos ≤ (∑' p : Nat.Primes, log p.1 * b (log p.1 - x)) + K * exp (x / 2) := by
  obtain ⟨B, b, tame, d, c, p, q, e⟩ := exists_plain 𝓔
  obtain ⟨K, le⟩ := (obeys_zeta.primes d c).bound
  have pr := 𝓔.profile tame.fin
  obtain ⟨L, l⟩ := pr.compact.exists_bound_of_continuousOn Z.continuous_pos.continuousOn
  have m : ∫ ξ, exp ξ * b ξ = mass B * comass B := by
    rw [← comass_transpose, ← comass_conv pr.isBdd.transpose pr.isBdd, e, ← integral_comp_pos (Z := Z)]; rfl
  refine ⟨b, K + 2 * 𝓔.E B + mass B * comass B, d.continuous, c, p, q, ?_⟩
  filter_upwards [le, eventually_gt_atTop (2 * L), eventually_ge_atTop 0] with x le far x₀
  simp only [Pi.one_apply, mul_one, ← Complex.ofReal_mul, ← Complex.ofReal_tsum, ← Complex.ofReal_sub, Complex.norm_real, m, norm_eq_abs, abs_exp] at le
  have sh := 𝓔.shift (Z.real x) tame.fin
  have sm := 𝓔.smul tame.fin (exp_nonneg (x / 2))
  have := polar h ⟨sm.1, tame.2.const_smul _⟩ ⟨sh.1, continuous_shift tame.2 _⟩ (disjoint_left.2 fun z u v => by
    rw [tsupport_shift] at v
    have u := l _ (tsupport_smul_subset_right (fun _ => exp (x / 2)) B u)
    have v := l _ v
    simp only [Z.pos_mul, Z.pos_inv, Z.pos_real, norm_eq_abs, abs_le] at u v; linarith)
  rw [integral_map (by fun_prop) (d.continuous.comp' (by fun_prop)).aestronglyMeasurable]
  simp only [sh.2, sm.2, mass_smul, comass_smul, mass_shift, comass_shift, transpose_smul, smul_conv, conv_shift, e, Z.exp_real] at this
  simp only [Pi.smul_apply, shift, smul_eq_mul, integral_const_mul, Z.pos_mul, Z.pos_inv, Z.pos_real, ← sub_eq_add_neg] at this
  have nonneg := 𝓔.nonneg (𝓔.add sm.1 sh.1).1
  have sq : exp x = exp (x / 2) ^ 2 := by rw [sq, ← exp_add, add_halves]
  have : ∫ z, b (Z.pos z - x) ∂κ ≤ (1 + exp x) * (mass B * comass B) + 2 * 𝓔.E B * exp (x / 2) :=
    le_of_mul_le_mul_left (by rw [sq] at this ⊢; linarith) (exp_pos (x / 2))
  linarith [(abs_le.1 le).1, le_mul_of_one_le_right (mul_nonneg (mass_nonneg pr.nonneg) (comass_nonneg pr.nonneg)) (one_le_exp (div_nonneg x₀ zero_le_two))]

theorem room (C₀ : 0 ≤ C) (half : 1 / 2 ≤ α) (big : (fun x => ∑ p ∈ upTo x, loss (κ.map Z.pos) C p) =O[atTop] fun x => exp (α * x)) :
    ∃ K ≥ 0, ∀ᶠ x in atTop, (κ.map Z.pos).restrict primeLogsᶜ (Icc (x / 4) x) ≤ .ofReal (K * exp (α * x)) := by
  obtain ⟨b, K, k, c, p, q, weil⟩ := weil h
  have fin {K} := map_lt_top (K := K) h
  generalize κ.map Z.pos = μ at *
  obtain ⟨D, D₀, big⟩ := big.exists_pos
  obtain ⟨L, l⟩ := exists_width c
  obtain ⟨M, le⟩ := k.bounded_above_of_compact_support c
  have M₀ := (norm_nonneg _).trans (le 0)
  obtain ⟨δ, δ₀, low⟩ := (nhds_basis_Icc_pos 0).eventually_iff.1 (k.continuousAt.eventually_const_le (half_lt_self q))
  refine add_windows (K := (M * (D * exp (α * L)) + |K|) / (b 0 / 2)) (by linarith) δ₀ (by positivity) ?_
  filter_upwards [weil, (tendsto_atTop_add_const_right _ L tendsto_id).eventually big.bound, eventually_right c, eventually_ge_atTop 0]
    with x weil big right x₀
  have i := integrable_right (f := fun ξ => b (ξ - x)) fin (by fun_prop) (c.comp_homeomorph (.subRight x)) right
  have a := ((i.restrict (s := primeLogsᶜ)).div_const (b 0 / 2)).measure_le_integral (s := Icc (x - δ) x)
    (.of_forall fun ξ => div_nonneg (p _) (by positivity)) fun ξ m => (one_le_div (by positivity)).2 (low ⟨by linarith [m.1], by linarith [m.2]⟩)
  refine a.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [integral_div, div_mul_eq_mul_div]; gcongr
  rw [← integral_add_compl measurableSet_primeLogs i,
    (hasSum_upTo (fun p => log p * b (log p - x)) (x + L) fun p n => by linarith [(l _ (right_ne_zero_of_mul n)).2]).tsum_eq] at weil
  have atoms := setIntegral_mono_set (s := ((upTo (x + L)).image fun p : ℕ => log p : Finset ℝ)) (t := primeLogs) i.integrableOn (.of_forall fun ξ => p (ξ - x))
    (LE.le.eventuallyLE (by rw [Finset.coe_image]; exact image_mono fun _ m => (mem_upTo.1 m).2))
  rw [setIntegral_finset _ i.integrableOn, Finset.sum_image fun p a q b e =>
    Nat.cast_injective (log_injOn_pos (by simpa using (mem_upTo.1 a).2.pos) (by simpa using (mem_upTo.1 b).2.pos) e)] at atoms
  have : ∑ p ∈ upTo (x + L), (log p - μ.real {log p}) * b (log p - x) ≤ (∑ p ∈ upTo (x + L), loss μ C p) * M := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun q m => mul_le_mul ?_ ((le_abs_self _).trans (le _)) (p _) (loss_nonneg C₀)
    simpa using le_loss C₀ (mem_upTo.1 m).2 one_pos (fin isCompact_singleton (by simpa using (mem_upTo.1 m).2.log_pos)).ne
  simp only [id, norm_eq_abs, abs_exp] at big
  grw [(le_abs_self _).trans big, mul_add, exp_add] at this
  simp only [sub_mul, Finset.sum_sub_distrib, smul_eq_mul] at this atoms
  have : K * exp (x / 2) ≤ |K| * exp (α * x) := by gcongr; exacts [le_abs_self K, by nlinarith]
  linarith

end Zeta

instance [Riemann] : LossIsFinite := ⟨fun {Z _ κ} h ⟨C, per⟩ => by
  have C₀ := abs_nonneg C
  have step {α} (l : 1 / 2 ≤ α) (big) := Zeta.halve (μ := κ.map Z.pos) C₀ (by linarith) (per.mono fun p k hp => by
    obtain ⟨ℓ, k, e, le⟩ := k hp
    have : 0 < ℓ := pos_of_mul_pos_right (e ▸ hp.log_pos) k.cast_nonneg
    refine ⟨ℓ, k, e, fun j j₀ => ?_⟩
    grw [MeasureTheory.Measure.map_apply Z.measurable_pos (.singleton _), ← le_abs_self C]
    exact le j j₀) (Zeta.room h C₀ l big) big
  have := Zeta.summable_loss C₀ (fun ξ p => (Zeta.map_lt_top h isCompact_singleton (by simpa)).ne) (step le_rfl (step (by norm_num) (Zeta.loss_isBigO C₀)))
  simp only [MeasureTheory.map_measureReal_apply Z.measurable_pos (.singleton _)] at this
  exact this⟩

end GaussianFoundations.Zeros
