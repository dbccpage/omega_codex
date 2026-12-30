import Gln.GaussianModel.Foundations.Zeros.Margin.Existence

noncomputable section
namespace GaussianFoundations.Zeros.Margins
open MeasureTheory Filter Topology
open Complex (I)
open scoped ContDiff Matrix Matrix.Norms.Frobenius ComplexOrder
variable {Z : Flow}

structure Approaches (f : ℕ → Z → ℝ) (c : ∀ σ : URep Z, ℝ → Matrix σ.ι σ.ι ℂ) : Prop where
  mem (n) : f n ∈ flowTestFunctions Z ∧ 0 ≤ f n
  finite : ∃ F : Finset (Z → ℂ), ∀ σ : URep Z, σ.Irreducible → σ.char ∉ F → ∀ n (t : ℝ), σ.hat (1 / 2 + t * I) (f n) = 0
  decay (σ : URep Z) : ∃ C, ∀ n (t : ℝ), (1 + t ^ 2) * ‖σ.hat (1 / 2 + t * I) (f n)‖ ≤ C
  tendsto (σ : URep Z) (t : ℝ) : Tendsto (fun n => σ.hat (1 / 2 + t * I) (f n)) atTop (𝓝 (c σ t))

theorem exists_window : ∃ b : ℕ → ℝ → ℝ, (∀ n, ContDiff ℝ ∞ (b n) ∧ HasCompactSupport (b n) ∧ ∀ x, 0 ≤ b n x) ∧
    (∃ C, ∀ n (t : ℝ), (1 + t ^ 2) * ‖ft (b n) t‖ ≤ C) ∧ ∀ t : ℝ, Tendsto (fun n => ft (b n) t) atTop (𝓝 (if t = 0 then 1 else 0)) := by
  obtain ⟨b, d, k, p, one⟩ : ∃ b : ℝ → ℝ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ (∀ x, 0 ≤ b x) ∧ ∫ x, b x = 1 :=
    ⟨_, (bump 0).contDiff_normed, (bump 0).hasCompactSupport_normed, (bump 0).nonneg_normed, (bump 0).integral_normed⟩
  obtain ⟨C, -, h⟩ := fourier_quadratic_decay_real d k
  have e (n : ℕ) (t : ℝ) : ft (fun x => b (x / (n + 1)) / (n + 1)) t = ft b ((n + 1) * t : ℝ) := by
    have pos : (0 : ℝ) < n + 1 := n.cast_add_one_pos
    have := Measure.integral_comp_div (fun x : ℝ => b x * Complex.exp (((n + 1) * t : ℝ) * x * I)) (n + 1)
    rw [abs_of_pos pos, ← inv_smul_eq_iff₀ pos.ne', ← integral_smul] at this
    refine .trans (integral_congr_ae (.of_forall fun x => ?_)) this
    have := n.cast_add_one_ne_zero (R := ℂ)
    simp; field_simp
  refine ⟨fun n x => b (x / (n + 1)) / (n + 1), fun n => ⟨by fun_prop,
    (k.comp_homeomorph (.mulRight₀ (n + 1 : ℝ)⁻¹ (by positivity))).mul_right, fun x => div_nonneg (p _) (by positivity)⟩, ⟨C, fun n t => ?_⟩, fun t => ?_⟩
  · grw [e, ← h ((n + 1) * t)]
    gcongr (1 + ?_) * _
    rw [mul_pow]; exact le_mul_of_one_le_left (sq_nonneg t) (one_le_pow₀ (by simp))
  simp only [e]
  split_ifs with z
  · simp [z, fourierTransform_zero, one]
  refine squeeze_zero_norm (fun n => ?_) (tendsto_const_nhds (x := C).div_atTop
    ((tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := 1))).atTop_mul_const (abs_pos.2 z)))
  grw [le_div_iff₀' (by positivity), ← h ((n + 1) * t)]
  gcongr ?_ * _
  rw [mul_pow, ← sq_abs t]; nlinarith [sq_nonneg ((n + 1) * |t| - 1), sq_nonneg ((n + 1) * |t|)]

theorem exists_approaches {κ : Type} [Fintype κ] (T : κ → ℝ) (p : κ → Z → ℂ) (m : ∀ k, p k ∈ polys Z)
    (pos : ∀ z, 0 ≤ ∑ k, Complex.exp (-(T k * Z.pos z * I)) * p k z) :
    ∃ f, Approaches f fun σ t => ∑ k, if t = T k then σ.mean (p k) else 0 := by
  classical
  obtain ⟨b, hb, ⟨C, le⟩, lim⟩ := exists_window
  choose d s nonneg using hb
  let φ (n k) (x : ℝ) : ℂ := (Real.exp (-(1 / 2) * x) * b n x) • Complex.exp (-(T k * x * I))
  have dφ (n k) : ContDiff ℝ ∞ (φ n k) := by
    have := d n
    have : ContDiff ℝ ∞ Complex.ofReal := Complex.ofRealCLM.contDiff
    fun_prop
  have sφ (n k) : HasCompactSupport (φ n k) := (s n).mono fun x => by contrapose!; simp +contextual [φ]
  let f (n) (z : Z) := (∑ k, φ n k (Z.pos z) * p k z).re
  replace pos (n z) : 0 ≤ ∑ k, φ n k (Z.pos z) * p k z := by
    simp only [φ, smul_mul_assoc, ← Finset.smul_sum]; exact smul_nonneg (mul_nonneg (Real.exp_nonneg _) (nonneg ..)) (pos z)
  have e (σ : URep Z) (n) (t : ℝ) : σ.hat (1 / 2 + t * I) (f n) = ∑ k, ft (b n) (t - T k : ℝ) • σ.mean (p k) := by
    ext i j
    simp only [σ.hat_apply, f, ← Complex.eq_re_of_ofReal_le (r := 0) (pos ..), Finset.sum_mul, Matrix.sum_apply]
    rw [integral_finsetSum]
    · congr with k
      refine .trans ?_ (integral_pos_mul (c := fun z => p k z * σ.hom z i j) _ (by simp [polys.real_mul (m k)]))
      congr with z
      rw [show (t - T k : ℝ) * Z.pos z * I = -(1 / 2) * Z.pos z + -(T k * Z.pos z * I) + (1 / 2 + t * I) * Z.pos z by push_cast; ring]
      simp [φ, Complex.exp_add]; ring
    intro k _
    have := (dφ n k).continuous
    have := polys.continuous (m k)
    exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (hasCompactSupport_comp_pos (sφ n k)).mul_right.mul_right.mul_right
  choose F zero using fun k => polys.finite (m k)
  refine ⟨f, fun n => ⟨?_, fun z => (pos n z).1⟩, ⟨.biUnion .univ F, fun σ i h n t => ?_⟩,
    fun σ => ⟨∑ k, 2 * (1 + T k ^ 2) * C * ‖σ.mean (p k)‖, fun n t => ?_⟩, fun σ t => ?_⟩
  · convert sum_mem (t := .univ) fun k _ => flowTestFunctions.re_mem (dφ n k) (sφ n k) (m k) using 1
    ext; simp only [f, Complex.re_sum, Finset.sum_apply]
  · rw [e]; simp [fun k => zero k σ i fun m => h (by simpa using ⟨k, m⟩)]
  · grw [e, norm_sum_le, Finset.mul_sum]
    gcongr ∑ _, ?_ with k
    grw [norm_smul, ← le n (t - T k)]
    simp only [← mul_assoc]
    gcongr ?_ * _ * _
    nlinarith [sq_nonneg (t - 2 * T k), sq_nonneg (T k * (t - T k))]
  · simp only [e]
    exact tendsto_finsetSum _ fun k _ => by simpa [sub_eq_zero] using (lim (t - T k)).smul_const (σ.mean (p k))

def power (A : Z → ℝ) (l : ℕ) : Z → ℝ := (conv (conv (transpose A) A))^[l] (conv (transpose A) A)

theorem trace_power {A : Z → ℝ} (a : IsBdd A) (σ : URep Z) (t : ℝ) (l : ℕ) :
    trace σ.char t (power A l) = (((σ.hat (1 / 2 + t * I) A)ᴴ * σ.hat (1 / 2 + t * I) A) ^ (l + 1)).trace := by
  have b := a.transpose.conv a
  have : IsBdd (power A l) ∧ ∀ s, σ.hat s (power A l) = σ.hat s (conv (transpose A) A) ^ (l + 1) := by
    induction l with
    | zero => simpa [power]
    | succ l h =>
      rw [power, Function.iterate_succ_apply']
      exact ⟨b.conv h.1, fun s => by rw [pow_succ', ← h.2]; exact σ.hat_conv s b h.1⟩
  rw [σ.trace_eq t this.1, this.2, σ.hat_conv _ a.transpose a, σ.hat_transpose']

namespace Approaches
variable {f : ℕ → Z → ℝ} {c} (h : Approaches f c)
include h

theorem dominated (l) : Spectrum.Dominated fun n χ t => (trace χ t (power (f n) l)).re := by
  have e (n) := trace_power (flowTestFunctions.isBdd (h.mem n).1)
  refine ⟨h.finite.imp fun F k σ i m n t => by rw [e, k σ i m]; simp, fun σ => ?_⟩
  obtain ⟨C, k⟩ := h.decay σ
  refine ⟨C ^ (2 * l + 1) * ‖(1 : Matrix σ.ι σ.ι ℂ)‖ * C, fun n t => ?_⟩
  specialize k n t
  rw [e]
  generalize σ.hat _ (f n) = M at k
  have le : ‖M‖ ≤ C := (le_mul_of_one_le_left (norm_nonneg M) (by simp [sq_nonneg])).trans k
  have := (norm_nonneg M).trans le
  grw [Complex.abs_re_le_norm, ← mul_one ((Mᴴ * M) ^ _), norm_trace_mul_le, norm_pow_le' _ l.succ_pos, norm_mul_le, Matrix.frobenius_norm_conjTranspose]
  calc _ = ‖M‖ ^ (2 * l + 1) * ‖(1 : Matrix σ.ι σ.ι ℂ)‖ * ((1 + t ^ 2) * ‖M‖) := by simp only [pow_succ, mul_pow, pow_mul]; ring
    _ ≤ _ := by gcongr

theorem tendsto_trace {σ : URep Z} {t} (p : IsStarProjection (c σ t)) (l) :
    Tendsto (fun n => (trace σ.char t (power (f n) l)).re) atTop (𝓝 (c σ t).trace.re) := by
  have := ((by fun_prop : Continuous fun M : Matrix σ.ι σ.ι ℂ => ((star M * M) ^ (l + 1)).trace.re).tendsto _).comp (h.tendsto σ t)
  rw [p.2.star_eq, p.1.eq, p.1.pow_succ_eq] at this
  exact this.congr fun n => by rw [trace_power (flowTestFunctions.isBdd (h.mem n).1)]; rfl

open scoped Classical in
theorem exists_nat {S : Spectrum Z} (H : ThetaNonneg S.τ) {σ : URep Z} {t} (p : IsStarProjection (c σ t))
    (zero : ∀ ρ : URep Z, ρ.Irreducible → ∀ s, S.m ρ.char s ≠ 0 → (ρ.char, s) ≠ (σ.char, t) → (ρ.char, s) ≠ (star σ.char, -t) → c ρ s = 0) :
    ∃ n : ℕ, Finset.card {(σ.char, t), (star σ.char, -t)} * (S.m σ.char t * (c σ t).trace.re) / 2 = n := by
  set P : Finset _ := {(σ.char, t), (star σ.char, -t)}
  refine H.exists_nat (F := atTop) (.of_forall h.mem) fun l => .div_const ?_ 2
  have key := S.tendsto_terms (h.dominated l) (F := atTop) (g := fun χ s => if (χ, s) ∈ P then (c σ t).trace.re else 0) fun χ s n => by
    split_ifs with m
    · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : χ = σ.char ∧ s = t ∨ χ = star σ.char ∧ s = -t := by simpa [P] using m
      all_goals simpa only [trace_star, Complex.conj_re] using h.tendsto_trace p l
    obtain ⟨ρ, i, rfl⟩ := S.irr n
    have e := zero ρ i s n (fun e => m (by simp [e, P])) fun e => m (by simp [e, P])
    simpa [e] using h.tendsto_trace (σ := ρ) (t := s) (by simp [e]) l
  rwa [tsum_eq_sum (s := P) (by simp +contextual [Spectrum.terms]), Finset.sum_eq_card_nsmul (b := S.m σ.char t * (c σ t).trace.re)
    (by simp [Spectrum.terms, P, S.conj]), nsmul_eq_mul] at key

end Approaches
end GaussianFoundations.Zeros.Margins
