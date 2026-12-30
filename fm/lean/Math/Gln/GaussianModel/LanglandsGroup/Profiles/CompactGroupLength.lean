import Gln.GaussianModel.LanglandsGroup.Profiles.Defs
import Gln.GaussianModel.Foundations.Galois.CompactGroups.PeterWeyl
import Gln.GaussianModel.Foundations.Zeros.HarmonicAnalysis.FourierTransform
import Gln.GaussianModel.Foundations.Zeros.HarmonicAnalysis.TestFunctions
import Gln.GaussianModel.Foundations.Integers.Covers

namespace LanglandsGroupTheory
open GaussianFoundations GaussianFoundations.Rules MeasureTheory Set Metric
open Zeros (haar toKer flowTestFunctions URep)
open scoped ContDiff

variable {Z : Flow}

variable (Z) in
structure Profiles.Gauge where
  q : Z → ℝ
  continuous : Continuous q
  nonneg (z) : 0 ≤ q z
  le_one (z) : q z ≤ 1
  one : q 1 = 0
  mul_le (z u) : q (z * u) ≤ q z + q u
  inv (z) : q z⁻¹ = q z
  central (z u) : q (z * u) = q (u * z)
  real (t z) : q (Z.real t * z) = q z
  eq_one {g} : Z.pos g = 0 → q g = 0 → g = 1
  test {φ : ℝ → ℝ} : ContDiff ℝ ∞ φ → HasCompactSupport φ → (fun z => φ (Z.pos z) * q z ^ 2) ∈ flowTestFunctions Z
  ball : ∃ k : ℕ, ∀ r ∈ Ioc (0 : ℝ) 1, (r / 4) ^ k ≤ (haar Z).real {g | q g < r}

namespace Profiles

theorem le_measure_ball {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {u : Z.ker → E} (c : Continuous u)
    (b : ∀ g, ‖u g‖ ≤ 1) (e : ∀ g h, ‖u (h⁻¹ * g)‖ = dist (u g) (u h)) {r : ℝ} (m : r ∈ Ioc (0 : ℝ) 1) :
    (r / 4) ^ Module.finrank ℝ E ≤ (haar Z).real {g | ‖u g‖ < r} := by
  borelize E
  obtain ⟨p, l⟩ := m
  let μ : Measure E := .addHaar
  have s : MeasurableSet {x : Z.ker × E | dist x.2 (u x.1) < r / 2} := (isOpen_lt (by fun_prop) continuous_const).measurableSet
  have key : μ (ball 0 (r / 2)) ≤ haar Z {g | ‖u g‖ < r} * μ (ball 0 2) := by
    have := (Measure.prod_apply (μ := haar Z) (ν := μ) s).symm.trans (Measure.prod_apply_symm s)
    change ∫⁻ g, μ (ball (u g) _) ∂_ = _ at this
    simp only [μ.addHaar_ball_center (u _), lintegral_const, measure_univ, mul_one] at this
    rw [this, ← lintegral_indicator_const measurableSet_ball]
    refine lintegral_mono fun x => ?_
    obtain z | ⟨h, k⟩ := eq_empty_or_nonempty {g | dist x (u g) < r / 2}
    · simp [z]
    rw [mem_ofPred_eq] at k
    rw [indicator_of_mem (mem_ball.2 (by linarith [dist_triangle x (u h) 0, b h, dist_zero_right (u h)])), ← measure_preimage_mul _ h⁻¹ {g | ‖u g‖ < r}]
    exact measure_mono fun g (j : dist x (u g) < _) => show ‖_‖ < r by linarith [e g h, dist_triangle_left (u g) (u h) x]
  rw [show r / 2 = r / 4 * 2 by ring, μ.addHaar_ball_mul_of_pos _ (by positivity)] at key
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1
    ((ENNReal.mul_le_mul_iff_left (measure_ball_pos μ 0 two_pos).ne' measure_ball_lt_top.ne).1 key)

theorem gauge_of_isometry {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {v : Z → E} (c : Continuous v)
    (real : ∀ t z, v (Z.real t * z) = v z) (e : ∀ g h, ‖v (h⁻¹ * g)‖ = ‖v g - v h‖) (central : ∀ z y, ‖v (z * y)‖ = ‖v (y * z)‖)
    (faithful : ∀ g, Z.pos g = 0 → v g = 0 → g = 1)
    (test : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → (fun z => φ (Z.pos z) * ‖v z‖ ^ 2) ∈ flowTestFunctions Z) : Nonempty (Gauge Z) := by
  obtain ⟨R, p, le⟩ := (Z.isCompact_ker.image c).isBounded.exists_pos_norm_le
  obtain ⟨u, eq⟩ : ∃ u : Z → E, u = fun z => R⁻¹ • v z := ⟨_, rfl⟩
  have cu : Continuous u := eq ▸ c.const_smul R⁻¹
  have norm z : ‖u z‖ = R⁻¹ * ‖v z‖ := by rw [eq, norm_smul, Real.norm_of_nonneg (inv_pos.2 p).le]
  replace e (g h : Z) : ‖u (h⁻¹ * g)‖ = dist (u g) (u h) := by simp only [eq, dist_eq_norm, ← smul_sub, norm_smul, e]
  have one : u 1 = 0 := by simpa using e 1 1
  have b z : ‖u z‖ ≤ 1 := by
    rw [norm, ← Z.real_mul_phase z, real, inv_mul_le_one₀ p]
    exact le _ (mem_image_of_mem _ (Z.pos_phase z))
  refine ⟨⟨(‖u ·‖), cu.norm, fun _ => norm_nonneg _, b, by simp [one], fun z y => ?_, fun z => by simpa [one] using e 1 z,
    fun z y => by rw [norm, norm, central], fun t z => by rw [norm, norm, real], fun z h => faithful _ z (by simpa [norm, p.ne'] using h),
    fun {φ} d s => ?_, Module.finrank ℝ E, fun r => le_measure_ball (u := fun g : Z.ker => u g.1) (cu.comp continuous_subtype_val) (fun g => b g.1) fun g h => e g.1 h.1⟩⟩
  · have := e (z * y) z
    rw [inv_mul_cancel_left, dist_eq_norm] at this
    rw [this]; exact norm_le_insert' (u (z * y)) (u z)
  · simp only [norm, mul_pow, mul_left_comm (φ _)]
    exact (flowTestFunctions Z).smul_mem (R⁻¹ ^ 2) (test φ d s)

theorem exists_faithful (lie : Z.Lie) : ∃ σ : URep Z, ∀ g, Z.pos g = 0 → σ.hom g = 1 → g = 1 := by
  obtain ⟨V, v, small⟩ := Integers.lie_iff.1 lie
  obtain ⟨n, ρ, c, un, ker⟩ := Galois.exists_rep v
  refine ⟨⟨Fin n, ρ.comp (toKer Z), c.comp (by fun_prop), fun z => by simp [un], fun t => by simp⟩, fun g p (h : toKer Z g ∈ ρ.ker) => ?_⟩
  rw [small ρ.ker ker, Zeros.toKer_coe Z ⟨g, p⟩] at h
  exact congrArg Subtype.val (Subgroup.mem_bot.1 h)

open scoped Matrix.Norms.Frobenius

theorem sq_norm_sub_one (σ : URep Z) (z : Z) : ‖σ.hom z - 1‖ ^ 2 = 2 * (Fintype.card σ.ι - (σ.hom z).trace.re) := by
  have (M : Matrix σ.ι σ.ι ℂ) : ‖M‖ ^ 2 = (M * star M).trace.re := by
    simp [Zeros.frobenius_sq, Matrix.trace, Matrix.mul_apply, Complex.sq_norm, Complex.normSq_apply]
  rw [this, star_sub, ← σ.unitary, mul_sub, sub_mul, ← map_mul]
  simp [σ.unitary, Matrix.star_eq_conjTranspose]; ring

theorem nonempty_gauge (lie : Z.Lie) : Nonempty (Gauge Z) := by
  obtain ⟨σ, faithful⟩ := exists_faithful lie
  refine gauge_of_isometry (v := fun z => σ.hom z - 1) (σ.continuous.sub continuous_const) (fun t z => by simp [σ.real]) (fun g h => ?_) (fun z y => ?_)
    (fun g p h => faithful g p (sub_eq_zero.1 h)) fun φ d s => ?_
  · rw [← σ.norm_hom_mul h, mul_sub, ← map_mul]; simp
  · rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), sq_norm_sub_one, sq_norm_sub_one, map_mul, map_mul, Matrix.trace_mul_comm]
  · convert (flowTestFunctions Z).smul_mem 2 (sub_mem ((flowTestFunctions Z).smul_mem (Fintype.card σ.ι : ℝ) (flowTestFunctions.comp_pos d s))
      (Submodule.subset_span ⟨φ, σ, 1, d, s, rfl⟩)) using 1
    ext z; simp [sq_norm_sub_one]; ring

end Profiles
end LanglandsGroupTheory
