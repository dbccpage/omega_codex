import Gln.GaussianModel.Foundations.Moduli.Crossings.WindowSums
import Gln.GaussianModel.Foundations.Zeros.RiemannZeta.FiniteLoss
import Gln.GaussianModel.Foundations.Integers.Basic

noncomputable section
namespace GaussianFoundations.Moduli.Crossings
open Filter Topology Set MeasureTheory Real Zeros
open _root_.GaussianFoundations.Flow (line)
variable {𝓔 : Energy line} {κ : Measure line} {δ : ℝ}

theorem near_conv {A B : line → ℝ} {a b : ℝ} (h : ∀ z, A z ≠ 0 → |line.pos z| ≤ a) (k : ∀ z, B z ≠ 0 → |line.pos z| ≤ b) (z)
    (n : conv A B z ≠ 0) : |line.pos z| ≤ a + b := by
  obtain ⟨x, u, y, v, rfl⟩ := support_conv A B n
  grw [line.pos_mul, abs_add_le, h x u, k y v]

theorem exists_test (𝓔 : Energy line) (δ₀ : 0 < δ) : ∃ B, 𝓔.Tame B ∧ Test δ fun τ => conv (transpose B) B (line.real τ) := by
  obtain ⟨A, fin, k, p, sub⟩ := 𝓔.bump (Metric.closedBall_mem_nhds 1 (div_pos δ₀ four_pos))
  let φ : ContDiffBump (0 : ℝ) := ⟨δ / 8, δ / 4, by positivity, by linarith⟩
  have t := flowTestFunctions.comp_pos (Z := line) φ.contDiff φ.hasCompactSupport
  have a := 𝓔.profile fin
  have tame := (Formula.smooth fin (flowTestFunctions.isBdd t) fun _ => φ.nonneg).1
  have one := Zeta.conv_one_pos k (flowTestFunctions.continuous t) (flowTestFunctions.compact t) a.nonneg (fun _ => φ.nonneg) p.ne' (φ.pos_of_mem_ball (by simpa using φ.rOut_pos)).ne'
  have near := near_conv (A := A) (B := fun z => φ (line.pos z)) (a := δ / 4) (b := δ / 4)
    (fun z n => by simpa [Flow.line.dist_eq] using sub (subset_tsupport _ n)) fun z n => le_of_lt (by simpa using φ.support_eq.subset n)
  replace t := flowTestFunctions.bdd_conv t a.isBdd
  generalize conv A (fun z => φ (line.pos z)) = B at *
  have b := 𝓔.profile tame.fin
  replace t := flowTestFunctions.bdd_conv t b.isBdd.transpose
  refine ⟨B, tame, ?_, fun _ => conv_nonneg (transpose_nonneg b.nonneg) b.nonneg _, ?_, fun n => abs_le.1 ?_⟩
  · generalize conv (transpose B) B = F at t
    induction t using flowTestFunctions.induction with
    | gen φ p d k m => simpa [fun t => mul_one (line.real t) ▸ polys.real_mul m t 1] using d.mul contDiff_const
    | add _ _ _ _ a b => exact a.add b
  · simpa using Zeta.conv_one_pos (continuous_transpose tame.2) tame.2 b.compact (transpose_nonneg b.nonneg) b.nonneg
      (by simpa [transpose] using one.ne') one.ne'
  · exact (near_conv (a := δ / 4 + δ / 4) (fun z n => by simpa using near _ (right_ne_zero_of_mul n)) near _ n).trans_eq (by ring)

theorem lower (h : 𝓔.Crosses κ) (δ₀ : 0 < δ) : ∃ f K, Test δ f ∧
    ∀ᶠ x in atTop, exp x * ∫ τ, exp τ * f τ ≤ (∫ z, f (line.pos z - x) ∂κ) + K * exp (x / 2) := by
  obtain ⟨B, tame, t⟩ := exists_test 𝓔 δ₀
  have b := 𝓔.profile tame.fin
  obtain ⟨L, l⟩ := b.compact.exists_bound_of_continuousOn line.continuous_pos.continuousOn
  refine ⟨_, 2 * 𝓔.E B, t, (eventually_gt_atTop (2 * L)).mono fun x far => ?_⟩
  have m : ∫ τ, exp τ * conv (transpose B) B (line.real τ) = mass B * comass B := by
    rw [← comass_transpose, ← comass_conv b.isBdd.transpose b.isBdd, ← integral_comp_pos (Z := line)]; rfl
  have sh := 𝓔.shift (line.real x) tame.fin
  have e := Zeta.polar h tame ⟨sh.1, continuous_shift tame.2 _⟩ (disjoint_left.2 fun z u v => by
    rw [tsupport_shift] at v
    have u := l _ u; have v := l _ v
    simp only [line.pos_mul, line.pos_inv, line.pos_real, norm_eq_abs, abs_le] at u v; linarith)
  have sub := (sqrt_le_iff.1 (𝓔.add tame.fin sh.1).2).2
  rw [sh.2, line.exp_real, sqrt_mul (exp_nonneg _), ← one_add_mul, mul_pow, sq_sqrt (𝓔.nonneg tame.fin), add_sq, sq_sqrt (exp_nonneg _), ← exp_half] at sub
  simp only [sh.2, mass_shift, comass_shift, conv_shift, line.exp_real] at e
  change _ ≤ (∫ z, shift (line.real x) (conv (transpose B) B) z ∂κ) + _
  rw [m]; linarith [mul_nonneg (mass_nonneg b.nonneg) (comass_nonneg b.nonneg)]

end GaussianFoundations.Moduli.Crossings
