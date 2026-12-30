import Gln.GaussianModel.Foundations.Laurent.Clifford.BoundaryMean

namespace GaussianFoundations.Laurent.Clifford
open Complex Mean

theorem taylor (z : ℂ) (n : ℕ) : ∃ C ≥ 0, ∀ a : ℝ, |a| ≤ 1 / 4 →
    ‖(1 + a : ℂ) ^ z - ∑ k ∈ Finset.range n, Ring.choose z k * a ^ k‖ ≤ C * |a| ^ n := by
  obtain ⟨b, ⟨p, -⟩, C, c, h⟩ := (one_add_cpow_hasFPowerSeriesOnBall_zero (a := z)).uniform_geometric_approx' (r' := 1 / 2) (by norm_num)
  refine ⟨C * (2 * b) ^ n, by positivity, fun a l => ?_⟩
  convert h a (by simp; linarith) n using 1
  · simp only [FormalMultilinearSeries.partialSum, binomialSeries_apply]; simp
  · simp; ring

theorem taylor_one (z : ℂ) : ∃ C ≥ 0, ∀ a : ℝ, |a| ≤ 1 / 4 → ‖(1 + a : ℂ) ^ z - 1‖ ≤ C * |a| := by simpa using taylor z 1

theorem taylor_two (z : ℂ) : ∃ C ≥ 0, ∀ a : ℝ, |a| ≤ 1 / 4 → ‖(1 + a : ℂ) ^ z - (1 + z * a)‖ ≤ C * a ^ 2 := by
  simpa [Finset.sum_range_succ] using taylor z 2

theorem taylor_three (z : ℂ) : ∃ C ≥ 0, ∀ a : ℝ, |a| ≤ 1 / 4 → ‖(1 + a : ℂ) ^ z - (1 + z * a + z * (z - 1) / 2 * a ^ 2)‖ ≤ C * |a| ^ 3 := by
  have : Ring.choose z 2 = z * (z - 1) / 2 := by
    simp [Ring.choose_eq_smul, descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub]; ring
  simpa [Finset.sum_range_succ, this] using taylor z 3

variable {Ω A : Type*} [CStarAlgebra A] {M : Mean Ω}

noncomputable def tilt (z : ℂ) (a : ℝ) (n : A) : A := (1 + a : ℂ) ^ z • (1 + n) - 1

variable (A) in
structure Trace where
  map : A →ₗ[ℂ] ℂ
  one : map 1 = 1
  map_star (x) : map (star x) = star (map x)
  large : ∃ C ≥ 0, ∀ x, ‖x‖ ^ 2 ≤ C * (map (star x * x)).re

noncomputable def Trace.re (τ : Trace A) : A →ₗ[ℝ] ℝ := reLm ∘ₗ τ.map.restrictScalars ℝ

theorem Trace.re_apply (τ : Trace A) (x) : τ.re x = (τ.map x).re := rfl

variable (M) in
structure HasSecondFourthMomentBounds {V : Type*} [NormedAddCommGroup V] (f : Ω → V) : Prop where
  two : M.dom.NormSqMem f
  four : M.null.NormSqMem fun x => ‖f x‖ ^ 2

namespace HasSecondFourthMomentBounds
variable {V W : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W] {f : Ω → V} {g : Ω → W}

theorem of_le (a : HasSecondFourthMomentBounds M f) (b : HasSecondFourthMomentBounds M g) {k : Ω → ℝ} (C : ℝ) (l : ∀ x, |k x| ≤ C * (‖f x‖ + ‖g x‖)) : HasSecondFourthMomentBounds M k where
  two := (a.two.norm.add b.two.norm).of_le C fun x => by rw [Real.norm_of_nonneg (r := _ + _) (by positivity)]; exact l x
  four := (a.four.add b.four).of_le (C ^ 2 * 2) fun x => by
    rw [Real.norm_of_nonneg (r := _ + _) (by positivity), norm_pow, norm_norm, Real.norm_eq_abs]
    grw [l x, mul_pow, add_sq_le, mul_assoc]

theorem mul (a : HasSecondFourthMomentBounds M f) (b : M.dom.NormSqMem g) (l : ∀ x, ‖g x‖ ≤ 2) : M.null.NormSqMem fun x => ‖f x‖ * ‖g x‖ :=
  null_of_le b a.four 2 fun x => by
    have := mul_le_mul_of_nonneg_right (l x) (show 0 ≤ ‖g x‖ * ‖f x‖ ^ 2 by positivity)
    simp; linarith

end HasSecondFourthMomentBounds

variable (M) in
structure Walk (τ : Trace A) (j : ℂ) (a : Ω → ℝ) (n : Ω → A) : Prop where
  small (x) : |a x| ≤ 1 / 4
  mean : a ∈ M.null.set
  momentBounds : HasSecondFourthMomentBounds M a
  unitary (x) : star (n x) * n x = -(star (n x) + n x)
  bounded (x) : ‖n x‖ ≤ 2
  traceless : ∃ C ≥ 0, ∀ x, ‖τ.map (n x)‖ ≤ C * ‖n x‖ ^ 2
  harmonic : M.Zero fun x => tilt (-j) (a x) (star (n x))

variable {τ : Trace A} {j : ℂ} {a a' : Ω → ℝ} {n n' : Ω → A}

theorem tilt_le (z : ℂ) : ∃ C ≥ 0, ∀ (a : ℝ) (n : A), |a| ≤ 1 / 4 → ‖n‖ ≤ 2 → ‖tilt z a n‖ ≤ C * |a| + ‖n‖ := by
  obtain ⟨C, c, h⟩ := taylor_one z
  refine ⟨C * (‖(1 : A)‖ + 2), by positivity, fun a n s b => ?_⟩
  rw [show tilt z a n = ((1 + a : ℂ) ^ z - 1) • (1 + n) + n by unfold tilt; module]
  refine (norm_add_le ..).trans (add_le_add ?_ le_rfl)
  grw [norm_smul, h a s, norm_add_le, b, mul_right_comm]

theorem tilt_linear (z : ℂ) (s : ∀ x, |a x| ≤ 1 / 4) (d : HasSecondFourthMomentBounds M a) (q : M.dom.NormSqMem n) (b : ∀ x, ‖n x‖ ≤ 2) :
    M.null.NormSqMem fun x => tilt z (a x) (n x) - (n x + a x • z • 1) := by
  obtain ⟨C, -, h⟩ := taylor_one z
  obtain ⟨D, -, k⟩ := taylor_two z
  have u : M.null.NormSqMem fun x => ((1 + a x : ℂ) ^ z - 1) • n x := (d.mul q b).of_le C fun x => by grw [norm_smul, h _ (s x)]; simp [mul_assoc]
  have v : M.null.NormSqMem fun x => ((1 + a x : ℂ) ^ z - (1 + z * a x)) • (1 : A) := d.four.of_le (D * ‖(1 : A)‖) fun x => by
    grw [norm_smul, k _ (s x)]; simp [mul_right_comm]
  exact (u.add v).congr fun x => by rw [tilt, ← coe_smul]; module

namespace Walk
variable (w : Walk M τ j a n) (w' : Walk M τ j a' n')
include w

theorem expand : ∃ u ∈ M.null.set, ∃ C ≥ 0, ∀ x,
    |τ.re (star (n x) * n x) - (j * (1 + j)).re * a x ^ 2 - u x| ≤ C * |a x| * (a x ^ 2 + ‖n x‖ ^ 2) := by
  obtain ⟨C, c, h⟩ := taylor_one (-j)
  obtain ⟨D, d, k⟩ := taylor_three (-j)
  obtain ⟨F, f, t⟩ := w.traceless
  refine ⟨_, M.null.set.smul_mem (-2) (add_mem (M.null.set.smul_mem j.re w.mean) (w.harmonic τ.re)), 2 * (D + C * F), by positivity, fun x => ?_⟩
  let y := (1 + a x : ℂ) ^ (-j)
  calc _ = |(2 * (y - (1 + -j * a x + -j * (-j - 1) / 2 * a x ^ 2) + (y - 1) * star (τ.map (n x)))).re| := by
        congr 1
        simp [w.unitary, Trace.re_apply, tilt, τ.one, τ.map_star, y, sq]; ring
    _ ≤ 2 * (D * |a x| ^ 3 + C * |a x| * (F * ‖n x‖ ^ 2)) := by
        grw [abs_re_le_norm, norm_mul, norm_add_le, norm_mul, norm_star, k _ (w.small x), h _ (w.small x), t]; simp
    _ ≤ _ := by
        rw [← sq_abs (a x)]
        linarith [show 0 ≤ D * |a x| * ‖n x‖ ^ 2 + C * F * |a x| ^ 3 by positivity]

theorem two : M.dom.NormSqMem n := by
  obtain ⟨u, m, C, c, h⟩ := w.expand
  obtain ⟨K, k, l⟩ := τ.large
  refine M.dom.mem (add_mem (M.dom.set.smul_mem (2 * K) m.1)
    (M.dom.set.smul_mem (2 * K * ((j * (1 + j)).re + C / 4 + 2 * K * C ^ 2)) w.momentBounds.two)) (fun _ => sq_nonneg _) fun x => ?_
  have h := mul_le_mul_of_nonneg_left (le_of_abs_le (h x)) k
  have s := mul_le_mul_of_nonneg_left (w.small x) (show 0 ≤ K * C * a x ^ 2 by positivity)
  have b := mul_le_mul_of_nonneg_left (w.bounded x) (show 0 ≤ K * C * |a x| * ‖n x‖ by positivity)
  rw [← sq_abs (a x)] at h s
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, Trace.re_apply] at h ⊢
  linarith [l (n x), sq_nonneg (‖n x‖ - 2 * K * C * |a x|)]

theorem variance : (fun x => τ.re (star (n x) * n x) - (j * (1 + j)).re * a x ^ 2) ∈ M.null.set := by
  obtain ⟨u, m, C, c, h⟩ := w.expand
  refine (M.null.set.sub_mem_iff_left m).1 (null_of_le (w.momentBounds.two.norm.add w.two.norm)
    (w.momentBounds.four.add (w.momentBounds.mul w.two w.bounded)) C fun x => (h x).trans ?_)
  rw [Real.norm_of_nonneg (r := _ + _) (by positivity), Real.norm_of_nonneg (r := _ + _) (by positivity), Real.norm_eq_abs, ← sq_abs (a x)]
  linarith [show 0 ≤ C * |a x| ^ 2 * ‖n x‖ by positivity]

theorem two_star : M.dom.NormSqMem fun x => star (n x) := w.two.of_le 1 (by simp)

theorem plus : M.null.NormSqMem fun x => tilt (1 + j) (a x) (n x) - (n x + a x • (1 + j) • 1) := tilt_linear _ w.small w.momentBounds w.two w.bounded

theorem minus : M.null.NormSqMem fun x => tilt (-j) (a x) (star (n x)) - (star (n x) + a x • (-j) • 1) :=
  tilt_linear _ w.small w.momentBounds w.two_star (by simpa using w.bounded)

theorem two_plus : M.dom.NormSqMem fun x => tilt (1 + j) (a x) (n x) :=
  ((sq_of_null w.plus).add (w.two.add (w.momentBounds.two.smul_const _))).congr fun _ => sub_add_cancel ..

theorem two_minus : M.dom.NormSqMem fun x => tilt (-j) (a x) (star (n x)) :=
  ((sq_of_null w.minus).add (w.two_star.add (w.momentBounds.two.smul_const _))).congr fun _ => sub_add_cancel ..

theorem const (e : a = 0) : M.null.NormSqMem fun x => tilt (-j) (a x) (star (n x)) := by
  obtain ⟨K, -, l⟩ := τ.large
  exact M.null.mem (M.null.set.smul_mem K w.variance) (fun _ => sq_nonneg _) fun x => by simpa [e, tilt, Trace.re_apply] using l (n x)

theorem trace_mul (d : HasSecondFourthMomentBounds M a') (z : ℂ) : (fun x => a' x * (z * τ.map (n x)).re) ∈ M.null.set := by
  obtain ⟨F, -, t⟩ := w.traceless
  refine null_of_le w.two (d.mul w.two w.bounded) (‖z‖ * F) fun x => ?_
  grw [abs_mul, abs_re_le_norm, norm_mul, t]
  simp; linarith

include w'

theorem covariance [FiniteDimensional ℂ A] (h : M.Zero fun x => tilt (-j) (a x) (star (n x)) * tilt (1 + j) (a' x) (n' x)) :
    M.Zero fun x => (star (n x) + a x • (-j) • 1) * (n' x + a' x • (1 + j) • 1) :=
  h.congr_mul w.two_minus w'.two_plus w.minus w'.plus

theorem half (e : ∀ x, a x = 2⁻¹ * a' x) (h : M.Zero fun x => (star (n x) + a x • (-j) • 1) * (n' x + a' x • (1 + j) • 1)) :
    M.null.NormSqMem fun x => n x - (2⁻¹ : ℝ) • n' x := by
  obtain ⟨K, -, l⟩ := τ.large
  have := sub_mem (add_mem (sub_mem (add_mem w.variance (M.null.set.smul_mem 4⁻¹ w'.variance)) (h τ.re))
    (w.trace_mul w'.momentBounds (star (1 + j)))) (w'.trace_mul w.momentBounds j)
  refine M.null.mem (M.null.set.smul_mem K this) (fun _ => sq_nonneg _) fun x => (l _).trans_eq (congrArg (K * ·) ?_)
  have s : τ.map (star (n' x) * n x) = star (τ.map (star (n x) * n' x)) := by rw [← τ.map_star]; simp
  simp [Trace.re_apply, mul_sub, sub_mul, mul_add, add_mul, τ.one, τ.map_star, s, e]; ring

theorem no_jump (h : M.null.NormSqMem fun x => n x - (2⁻¹ : ℝ) • n' x) : HasSecondFourthMomentBounds M n' := by
  refine ⟨w'.two, h.of_le 20 fun x => ?_⟩
  set e := n x - (2⁻¹ : ℝ) • n' x with he
  have : star (n' x) * n' x = (4 : ℝ) • (star e + e + star e * n x + (2⁻¹ : ℝ) • (star (n' x) * e)) := by
    simp only [he, star_sub, star_smul, star_trivial, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, w.unitary, w'.unitary]; module
  rw [norm_pow, norm_norm, sq, ← CStarRing.norm_star_mul_self, this]
  grw [norm_smul, norm_add_le, norm_add_le, norm_add_le, norm_smul, norm_mul_le, norm_mul_le, norm_star, norm_star, w.bounded, w'.bounded]
  simp; linarith

end Walk
end GaussianFoundations.Laurent.Clifford
