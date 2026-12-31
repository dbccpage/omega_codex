import Gln.GaussianModel.SteinbergRankThree.Automorphic.LargeSieve.Basic
import Gln.GaussianModel.RankTwo.Automorphic.CharacterFamilies.PoissonOnUnits
import Gln.GaussianModel.RankTwo.Automorphic.FourthMoment.LargeSieve.BesselAdditiveLargeSieve

noncomputable section

namespace SteinbergRankThree.Analysis.Sieve.Poisson

open NumberField Finset ComplexConjugate MeasureTheory
open Complex (I)
open scoped Classical Real FourierTransform ComplexOrder

export Automorphic.Fourth.Large (cis norm_cis cis_add)

variable {F ι : Type} [Field F] [NumberField F] [Fintype ι]

@[fun_prop] theorem continuous_cis : Continuous cis := by unfold cis; fun_prop

def transform (k : (ι → ℝ) → ℂ) (ξ : ι → ℝ) : ℂ := ∫ x, k x * cis (-(ξ ⬝ᵥ x))

def size (ξ : ι → ℝ) : ℝ := ∏ w, (2 + |ξ w|)

theorem size_pos (ξ : ι → ℝ) : 0 < size ξ := prod_pos fun _ _ => by positivity

theorem le_size (ξ : ι → ℝ) (w) : 2 + |ξ w| ≤ size ξ := by
  rw [size, ← mul_prod_erase _ _ (mem_univ w)]
  exact le_mul_of_one_le_right (by positivity) (one_le_prod₀ fun w _ => by linarith [abs_nonneg (ξ w)])

theorem transform_eq (k : (ι → ℝ) → ℂ) (y) : transform k ((2 * π) • y) = GaussianFoundations.HeckeCharacters₂.hat k y := by
  simp [transform, GaussianFoundations.HeckeCharacters₂.hat, GaussianFoundations.HeckeCharacters₂.ec, cis, mul_comm (k _)]

section

variable {k : (ι → ℝ) → ℂ} (h : IsTest k)
include h

theorem transform_le (N : ℕ) : ∃ C ≥ 0, ∀ ξ, ‖transform k ξ‖ ≤ C / size ξ ^ N := by
  obtain ⟨B, t⟩ := Automorphic.Abelian.exists_test h.smooth h.compact (Fintype.card ι * N)
  obtain ⟨C, le⟩ : ∃ C, ∀ y, (1 + ‖y‖) ^ (Fintype.card ι * N) * ‖GaussianFoundations.HeckeCharacters₂.hat k y‖ ≤ C := ⟨_, t.hat_le h.compact⟩
  refine ⟨8 ^ (Fintype.card ι * N) * |C|, by positivity, fun ξ => ?_⟩
  obtain ⟨y, rfl⟩ : ∃ y, (2 * π) • y = ξ := ⟨_, smul_inv_smul₀ Real.two_pi_pos.ne' ξ⟩
  have p := size_pos ((2 * π) • y)
  have : size ((2 * π) • y) ≤ ∏ _w : ι, 8 * (1 + ‖y‖) := by
    unfold size; gcongr with w
    grw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos Real.two_pi_pos, Real.pi_le_four, ← norm_le_pi_norm y w]
    simp; linarith
  grw [le_div_iff₀ (by positivity), this, transform_eq, ← le_abs_self, ← le y]
  simp [pow_mul, mul_pow]; linarith

theorem continuous_transform : Continuous (transform k) :=
  have := h.smooth.continuous
  continuous_of_dominated (bound := (‖k ·‖)) (fun _ => by fun_prop) (by simp) (this.integrable_of_hasCompactSupport h.compact).norm
    (.of_forall fun _ => by fun_prop)

theorem integrable_line [Nonempty ι] (t : ι → ℝ) : Integrable fun τ : ℝ => transform k (t - fun _ => τ) := by
  obtain ⟨C, p, le⟩ := transform_le h 2
  obtain ⟨w⟩ := ‹Nonempty ι›
  have := continuous_transform h
  refine ((integrable_inv_one_add_sq.comp_sub_left (t w)).const_mul C).mono' (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun τ => ?_)
  grw [le, ← le_size _ w, ← div_eq_mul_inv]
  gcongr C / ?_
  simp [add_sq]; linarith [abs_nonneg (t w - τ)]

end

theorem inversion {g : ℝ → ℂ} (c : Continuous g) (i : Integrable g) (j : Integrable fun τ => ∫ s, g s * cis (τ * s)) (x) :
    ∫ τ, (∫ s, g s * cis (τ * s)) * cis (-(τ * x)) = (2 * π : ℝ) * g x := by
  have e : 𝓕 g = fun τ => ∫ s, g s * cis (-(2 * π) * τ * s) := by
    ext τ; simp [Real.fourier_real_eq_integral_exp_smul, cis]; congr! 2; ring_nf
  rw [← i.fourierInv_fourier_eq (e ▸ j.comp_mul_left' (by simp)) c.continuousAt (v := x), Real.fourierInv_eq', e]
  have := Measure.integral_comp_mul_left (fun τ => (∫ s, g s * cis (τ * s)) * cis (-(τ * x))) (-(2 * π))
  rw [abs_inv, abs_neg, abs_of_pos Real.two_pi_pos, eq_inv_smul_iff₀ Real.two_pi_pos.ne'] at this
  rw [← this, Complex.real_smul]; congr! 3
  rw [smul_eq_mul, mul_comm]; congr 1; simp [cis]; ring_nf

theorem hat_eq (k) (ψ : Hecke F) (t) : hat k ψ t = transform k (ψ.t - fun _ => t) := by
  simp only [hat, transform, cis, dotProduct, ← sum_neg_distrib, ← neg_mul, Pi.sub_apply, neg_sub]

theorem archSize_eq_size [IsTotallyReal F] (ψ : Hecke F) (t) : archSize ψ t = size (ψ.t - fun _ => t) := by simp [archSize_eq, size, abs_sub_comm]

theorem exists_line (B : ℝ) : ∃ g : ℝ → ℂ, IsTest g ∧ 0 < g 0 ∧ ∀ ξ, 0 ≤ ∫ x, g x * cis (ξ * x) ∧ (|ξ| ≤ B → 1 ≤ ∫ x, g x * cis (ξ * x)) := by
  obtain ⟨g, c, one, pos⟩ := Automorphic.Family.exists_definite
  obtain ⟨t, n⟩ : ∃ t, 𝓕 g t ≠ 0 := by
    by_contra! h
    simpa [one] using congr(𝓕⁻ $(show 𝓕 g = 0 from SchwartzMap.ext h) 0)
  obtain ⟨a, p, lt⟩ := exists_between (norm_pos_iff.2 n)
  obtain ⟨δ, d, near⟩ := Metric.eventually_nhds_iff.1 ((𝓕 g).continuous.norm.continuousAt.eventually_const_lt lt)
  obtain ⟨R, r, big⟩ := exists_pos_mul_lt d (B / (2 * π))
  have s := g.smooth ⊤
  have : ContDiff ℝ (⊤ : ℕ∞) Complex.ofReal := Complex.ofRealCLM.contDiff
  refine ⟨fun x => ((a * R)⁻¹ : ℝ) * (cis (-2 * π * t * (x / R)) * g (x / R)), ⟨by unfold cis; fun_prop,
    (c.comp_homeomorph (.mulRight₀ R⁻¹ (by positivity))).mul_left.mul_left⟩, by simp [one, -Complex.ofReal_inv, -mul_inv_rev, p, r], fun ξ => ?_⟩
  have e : ∫ x, ((a * R)⁻¹ : ℝ) * (cis (-2 * π * t * (x / R)) * g (x / R)) * cis (ξ * x) = (‖𝓕 g (t - ξ / (2 * π) * R)‖ / a : ℝ) := by
    have key (x) : cis (-2 * π * t * (x / R)) * g (x / R) * cis (ξ * x) = cis (-2 * π * (x / R) * (t - ξ / (2 * π) * R)) * g (x / R) := by
      rw [mul_right_comm, ← cis_add]; congr 2; field_simp; ring
    simp only [mul_assoc (Complex.ofReal _), key]
    rw [integral_const_mul, Measure.integral_comp_div fun x => cis (-2 * π * x * _) * g x, Complex.ofReal_div, Complex.norm_of_nonneg' (pos _),
      SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul, abs_of_pos r, Complex.real_smul, ← mul_assoc, div_eq_inv_mul (a := (∫ _, _ : ℂ))]
    congr 1; norm_cast; field_simp
  rw [e]
  exact ⟨Complex.zero_le_real.2 (by positivity), fun l => mod_cast (one_le_div p).2 (near (by
    grw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_mul, abs_div, abs_of_pos r, abs_of_pos Real.two_pi_pos, l]; exact big)).le⟩

theorem exists_kernel (B : ℝ) : ∃ k, IsTest k ∧ 0 < k 0 ∧ ∀ (ψ : Hecke F) t, 0 ≤ hat k ψ t ∧ ((∀ w, |t - ψ.t w| ≤ B) → 1 ≤ hat k ψ t) := by
  obtain ⟨g, ⟨s, c⟩, p, h⟩ := exists_line B
  refine ⟨fun x => ∏ w, g (x w), ⟨by fun_prop, .intro (isCompact_univ_pi fun _ => c) fun x n => ?_⟩, prod_pos fun _ _ => p, fun ψ t => ?_⟩
  · obtain ⟨w, n⟩ := not_forall.1 (mt Set.mem_univ_pi.2 n)
    exact prod_eq_zero (mem_univ w) (image_eq_zero_of_notMem_tsupport n)
  have : hat (fun x => ∏ w, g (x w)) ψ t = ∏ w, ∫ x, g x * cis ((t - ψ.t w) * x) := by
    rw [← integral_fintype_prod_volume_eq_prod]; simp [hat, cis, prod_mul_distrib, sum_mul, Complex.exp_sum]
  exact this ▸ ⟨prod_nonneg fun _ _ => (h _).1, fun l => one_le_prod₀ fun w _ => (h _).2 (l w)⟩

end SteinbergRankThree.Analysis.Sieve.Poisson
