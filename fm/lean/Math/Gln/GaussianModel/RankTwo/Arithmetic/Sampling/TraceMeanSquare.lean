import Gln.GaussianModel.RankTwo.Arithmetic.Sampling.GenericPositions
import Gln.GaussianModel.Foundations.Zeros.HarmonicAnalysis.PeterWeyl
import Gln.GaussianModel.MaassForms.Representation.FrobeniusDensity
import Gln.GaussianModel.RankTwo.Arithmetic.GeometricHypotheses
import Gln.GaussianModel.RankTwo.Lattices.DegreeOnePrimes

noncomputable section
namespace RankTwoForms.Arithmetic
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Zeros Filter Topology MeasureTheory Set

variable {L : Lin} [World L] {Θ : Integers.Theta L} {Z : Flow} (N : Cover Θ Z) {Fr : RayPrime → Z} {σ : URep Z}

namespace Sampling

theorem leg_zero : N.leg 0 = 1 := by simpa using N.leg_add 0 0

theorem exists_scalar (irr : σ.Irreducible) : ∃ ψ : AddChar LogLeg Circle, Continuous ψ ∧ ∀ x, σ.hom (N.leg x) = (ψ x : ℂ) • 1 := by
  have key (x) : ∃ c : Circle, σ.hom (N.leg x) = (c : ℂ) • 1 := by
    obtain ⟨c, e⟩ := irr.2 _ fun z => Commute.map (N.leg_comm x z) σ.hom
    have := congr($(σ.mul_inv (N.leg x)) irr.1.some irr.1.some)
    exact ⟨⟨c, mem_sphere_zero_iff_norm.2 ((pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1
      (Complex.ofReal_injective (by simpa [σ.unitary, e, Complex.conj_mul', Complex.mul_conj'] using this)))⟩, e⟩
  choose ψ e using key
  have eq (x) : (ψ x : ℂ) = σ.hom (N.leg x) irr.1.some irr.1.some := by simp [e]
  exact ⟨⟨ψ, by ext; simp [eq, leg_zero], fun x y => by ext; rw [eq, N.leg_add]; simp [e, mul_comm]⟩,
    continuous_induced_rng.2 (.congr (by fun_prop) fun x => (eq x).symm), e⟩

theorem position_leg_lift (v : Posn) : N.posn (N.leg v.lift) = (v.1, v.2.1, 0) :=
  (N.position_leg _).trans (Prod.ext rfl (Prod.ext congr($(position_lift v).2.1) (map_zero rayClass)))

theorem leg_neg (x) : N.leg (-x) = (N.leg x)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← N.leg_add, neg_add_cancel, leg_zero])

theorem integral_position_mul_norm_char_sq (irr : σ.Irreducible) {φ : ℝ × UnitAddTorus (Fin datum.d) → ℝ} (c : Continuous φ) (k : HasCompactSupport φ) :
    ∫ z, φ (Z.pos z, (N.posn z).2.1) * ‖σ.char z‖ ^ 2 = ∫ t, φ t := by
  obtain ⟨ψ, -, e⟩ := exists_scalar N irr
  have one : ∫ g, ‖σ.char g‖ ^ 2 ∂haar Z = 1 := Complex.ofReal_injective (by
    simpa [← integral_complex_ofReal, Complex.mul_conj'] using irr.integral_char irr)
  have inv (v) : ∫ z, φ (Z.pos z, v + (N.posn z).2.1) * ‖σ.char z‖ ^ 2 = ∫ z, φ (Z.pos z, (N.posn z).2.1) * ‖σ.char z‖ ^ 2 := by
    rw [eq_comm, ← integral_mul_left_eq_self _ (N.leg (Posn.lift (0, v, 0)))]
    simp only [← N.toLogPosition_fst, N.toLogPosition_mul, position_leg_lift]; simp [URep.char, e]
  have swap := integral_integral_swap_of_hasCompactSupport (μ := volume) (ν := volume) (f := fun v z => φ (Z.pos z, v + (N.posn z).2.1) * ‖σ.char z‖ ^ 2)
    (by unfold Function.uncurry; fun_prop) (.intro (isCompact_univ.prod (Z.isProperMap_pos.isCompact_preimage (IsCompact.image k continuous_fst))) fun y n =>
      mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport fun m => n ⟨trivial, _, m, rfl⟩) _)
  simp only [inv, integral_mul_const, fun t => integral_add_right_eq_self (μ := volume) fun v => φ (t, v)] at swap
  rw [integral_pos_mul (fun t => ∫ v, φ (t, v)) (by simp), one, ← integral_prod _ (c.integrable_of_hasCompactSupport k)] at swap
  simpa using! swap

end Sampling

namespace AreClasses
open Sampling
variable [Sheaves L] [Places L] {N} (F : AreClasses N Fr) (irr : σ.Irreducible) {η ε : ℝ}
include F

theorem position_real (t) : N.posn (Z.real t) = (t, 0) := by rw [← F.real, N.position_leg]; exact Prod.ext rfl congr($(map_zero RankTwoForms.posn).2)

include irr

theorem sum_compact {K : Set (ℝ × UnitAddTorus (Fin datum.d))} (k : IsCompact K) {c} (lt : volume K < .ofReal c) :
    ∀ᶠ P in atTop, ∀ s : Finset RayPrime, (∀ p ∈ s, (Real.log p - P, p.frob.2.1) ∈ K) → ∑ p ∈ s, Real.log p / p * ‖σ.char (Fr p)‖ ^ 2 ≤ c := by
  have : (volume : Measure (ℝ × UnitAddTorus (Fin datum.d))).Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  simp only [k.measure_eq_biInf_integral_hasCompactSupport volume, iInf_lt_iff, ENNReal.ofReal_lt_ofReal_iff'] at lt
  obtain ⟨φ, cont, supp, one, n, lt, -⟩ := lt
  have k := IsCompact.image supp continuous_fst
  have t := F.chebotarev (fun z => φ (Z.pos z, (N.posn z).2.1) * ‖σ.char z‖ ^ 2) (by fun_prop) (.intro (Z.isProperMap_pos.isCompact_preimage k) fun z n =>
    mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport fun m => n ⟨_, m, by simp⟩) _) fun x y => by simp [σ.char_comm x, add_comm]
  have e (p : RayPrime) (P) : (Z.pos (Fr p * Z.real (-P)), (N.posn (Fr p * Z.real (-P))).2.1) = (Real.log p - P, p.frob.2.1) := by
    simp [F.pos, F.posn, F.position_real, sub_eq_add_neg]
  simp only [integral_position_mul_norm_char_sq N irr cont supp, e, σ.char_mul_real] at t
  obtain ⟨a, bdd⟩ := k.bddAbove
  filter_upwards [t.eventually_le_const lt] with P le s m
  refine le_trans (le_trans (Finset.sum_le_sum fun p i => by simp [one (m p i)]) (Summable.sum_le_tsum s (fun p _ => ?_) (summable_zero.congr_cofinite ?_))) le
  · exact mul_nonneg (weight_pos p).le (mul_nonneg (n _) (sq_nonneg _))
  · filter_upwards [RankTwoForms.tendsto_log_prime.eventually_gt_atTop (a + P)] with p l
    rw [image_eq_zero_of_notMem_tsupport (f := φ) fun m => l.not_ge (sub_le_iff_le_add.1 (bdd ⟨_, m, rfl⟩))]; simp

theorem sum_cube (h : 0 < η) (e : 0 < ε) (u) :
    ∀ᶠ P in atTop, ∑ c : RayClass, ∑ p ∈ primesAt η (P, u, c.lift), Real.log p / p * ‖σ.char (Fr p)‖ ^ 2 ≤ η ^ (datum.d + 1) + ε := by
  simp only [sum_classes]
  refine (F.sum_compact irr (K := Icc 0 η ×ˢ univ.pi fun i => Metric.closedBall ((u i + η / 2 : ℝ) : UnitAddCircle) (η / 2))
    (isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_closedBall ..)) ?_).mono fun P k => k _ fun p m => ?_
  · refine lt_of_le_of_lt ?_ ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (lt_add_of_pos_right _ e))
    simp only [Measure.volume_eq_prod, Measure.prod_prod, volume_pi_pi, AddCircle.volume_closedBall, Fin.prod_const, Real.volume_Icc]
    grw [min_le_right, ENNReal.ofReal_pow h.le, pow_succ', sub_zero, mul_div_cancel₀ _ two_ne_zero]
  simp only [Finset.mem_filter, mem_primesIn] at m
  obtain ⟨a, b⟩ := m
  refine ⟨⟨sub_nonneg.2 a.1, sub_le_iff_le_add'.2 a.2.le⟩, fun i _ => mem_closedBall_iff_norm.2 ?_⟩
  exact (QuotientAddGroup.norm_mk_le_norm (m := p.leg.log.2.1 i - (u i + η / 2))).trans (abs_le.2 (by constructor <;> linarith [(b i).1, (b i).2]))

theorem exists_twist (k : Fin datum.d → ℤ) (ψ : AddChar RayClass Circle) :
    ∃ ρ : URep Z, ρ.Irreducible ∧ ρ.dim = σ.dim ∧ ∀ p, ρ.char (Fr p) = σ.char (Fr p) * (ψ p.frob.2.2 * UnitAddTorus.mFourier k p.frob.2.1) := by
  let χ : Z →* Circle := .mk' (fun z => ψ (N.posn z).2.2 * ∏ i, (k i • (N.posn z).2.1 i).toCircle) fun _ _ =>
    .trans (by simp [AddCircle.toCircle_add, Finset.prod_mul_distrib, ψ.map_add_eq_mul]) (mul_mul_mul_comm ..)
  have c : Continuous χ := Continuous.mul (f := fun z => ψ (N.posn z).2.2) (g := fun z => ∏ i, (k i • (N.posn z).2.1 i).toCircle)
    ((continuous_of_discreteTopology (f := ψ)).comp N.continuous_toLogPosition.snd.snd)
    (continuous_finsetProd .univ fun i _ => AddCircle.continuous_toCircle.comp (f := fun z => k i • (N.posn z).2.1 i) (by fun_prop))
  have e z : χ z = ψ (N.posn z).2.2 * UnitAddTorus.mFourier k (N.posn z).2.1 := (Circle.coe_mul ..).trans (congrArg _ (map_prod Circle.coeHom ..))
  clear_value χ
  refine ⟨⟨σ.ι, ⟨⟨fun z => (χ z : ℂ) • σ.hom z, by simp⟩, by simp [smul_smul, mul_comm]⟩, (continuous_subtype_val.comp c).smul σ.continuous,
    fun z => by simp [σ.unitary, ← Circle.coe_inv_eq_conj], by simp [e, F.position_real, UnitAddTorus.mFourier]⟩,
    ⟨irr.1, fun M c => irr.2 M fun z => (Commute.smul_right_iff₀ (χ z).coe_ne_zero).1 (c z)⟩, rfl, fun p => ?_⟩
  rw [← F.posn, ← e]; exact (Matrix.trace_smul ..).trans (mul_comm ..)

end AreClasses
end RankTwoForms.Arithmetic
