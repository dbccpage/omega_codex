import Gln.GaussianModel.RankTwo.Automorphic.RankinSelberg.IdelicCharacters
import Gln.GaussianModel.RankTwo.Automorphic.RankinSelberg.EulerProducts

noncomputable section
namespace Automorphic.Rankin
open NumberField Filter Topology ComplexConjugate GaussianFoundations.Ideles RankTwoForms.Statement
open MeasureTheory hiding integral
open Complex (I)
open mixedEmbedding (mixedSpace)
open scoped SchwartzMap Classical
variable {F : Type} [Field F] [NumberField F]
open InfinitePlace.Completion

theorem exists_idele_ideal {𝔫 : Ideal (𝓞 F)} (n : 𝔫 ≠ ⊥) :
    ∃ x : Idele F, arch x.1 = 1 ∧ inorm x = (𝔫.absNorm : ℝ)⁻¹ ∧ ∀ v, ‖ev v x.1‖ = absAt v 𝔫 := by
  induction 𝔫 using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl n
  | h₂ _ u => exact ⟨1, by simp [Ideal.isUnit_iff.1 u]⟩
  | h₃ 𝔞 𝔭 z p h =>
    obtain ⟨w, rfl⟩ : ∃ w : Place F, w.asIdeal = 𝔭 := ⟨⟨𝔭, Ideal.isPrime_of_prime p, p.ne_zero⟩, rfl⟩
    obtain ⟨x, a, b, c⟩ := h z
    refine ⟨primeIdele w * x, by simpa, by simp [b, mul_comm], fun v => ?_⟩
    rw [absAt_mul p.ne_zero z, Units.val_mul, map_mul, norm_mul, c]
    obtain rfl | e := eq_or_ne v w
    · simp [absAt, multiplicity_self, FiniteMultiplicity.of_prime_left p p.ne_zero]
    · simp [ev_primeIdele_ne e, absAt_eq_one fun d => e (IsDedekindDomain.HeightOneSpectrum.ext ((prime_dvd_prime_iff_eq v.prime p).1 d))]

theorem exists_character_log_norm_le (w : InfinitePlace F) (t : ℝ) (n : ℤ) {s : ℂ} {A : ℝ} (a : |s.re| ≤ A) {u : w.Completion} (h : ‖u - 1‖ ≤ 1 / 2) :
    ∃ l, (GaussianFoundations.Statement.Hecke.unitaryComplexCharacter t n (extensionEmbedding w u))⁻¹ * Complex.exp (w.mult * Real.log ‖u‖ * (s - 1)) = Complex.exp l ∧
      ‖l‖ ≤ 3 * (A + 1) * (2 + |s.im - t / w.mult| + if w.IsReal then 0 else |(n : ℝ)|) * ‖u - 1‖ := by
  have iso := (isometry_extensionEmbedding w).norm_map_of_map_zero (map_zero _)
  have real (r : w.IsReal) : (extensionEmbedding w u).im = 0 := by rw [← extensionEmbeddingOfIsReal_apply r]; rfl
  simp only [← iso, map_sub, map_one] at h ⊢
  generalize extensionEmbedding w u = z at *
  have pos : 0 < z.re := by have := abs_le.1 ((Complex.abs_re_le_norm _).trans h); simp at this; linarith
  have le := Complex.norm_log_one_add_half_le_self h
  rw [add_sub_cancel] at le
  have e := GaussianFoundations.HeckeCharacters₂.unitaryChar_exp t n z.log
  rw [Complex.exp_log (Complex.ne_zero_of_re_pos pos), Circle.coe_exp] at e
  have m0 : (w.mult : ℂ) ≠ 0 := mod_cast w.mult_ne_zero
  have m2 : (w.mult : ℝ) ≤ 2 := by unfold InfinitePlace.mult; split_ifs <;> norm_num
  have A0 : 0 ≤ A := (abs_nonneg _).trans a
  refine ⟨w.mult * (s - (t / w.mult : ℝ) * I - 1) * z.log.re - n * z.log.im * I, ?_, ?_⟩
  · rw [e, ← Complex.exp_neg, ← Complex.exp_add, Complex.log_re]; congr 1; push_cast; field_simp; ring
  have b : ‖s - (t / w.mult : ℝ) * I‖ ≤ A + |s.im - t / w.mult| := (Complex.norm_le_abs_re_add_abs_im _).trans (by simpa)
  have c : ‖n * z.log.im * I‖ ≤ (if w.IsReal then 0 else |(n : ℝ)|) * ‖z.log‖ := by
    split_ifs with r
    · simp [Complex.log_im, Complex.arg_eq_zero_iff.2 ⟨pos.le, real r⟩]
    · grw [← z.log.abs_im_le_norm]; simp
  have c0 : 0 ≤ if w.IsReal then 0 else |(n : ℝ)| := by positivity
  have b0 := abs_nonneg (s.im - t / w.mult)
  grw [norm_sub_le, c, norm_mul, norm_mul, norm_sub_le, b, norm_one, Complex.norm_natCast, m2, Complex.norm_real, Real.norm_eq_abs,
    z.log.abs_re_le_norm, ← add_mul, le, ← mul_assoc]
  gcongr ?_ * _
  nlinarith

theorem exists_scale (S : Finset (Place F)) (A : ℝ) : ∃ C, ∀ (ψ : Hecke F) (S' : Finset (Place F)) (s : ℂ), (∀ v, v ∈ S' ↔ v ∈ S ∨ v.asIdeal ∣ ψ.𝔪) →
    |s.re| ≤ A → ∃ m, Large S' m ∧ Slow m (idelic ψ) s ∧ inorm m = C * (ψ.𝔪.absNorm * archSize ψ s.im) := by
  let d : ℝ := Fintype.card (InfinitePlace F)
  have d1 : 1 ≤ d := Nat.one_le_cast.2 Fintype.card_pos
  refine ⟨(∏ v ∈ S, v.asIdeal).absNorm * ∏ w : InfinitePlace F, (16 * d * (3 * (A + 1))) ^ w.mult, fun ψ S' s mem a => ?_⟩
  have A0 : 0 ≤ A := (abs_nonneg _).trans a
  have n : ∏ v ∈ S, v.asIdeal ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ => v.ne_bot
  obtain ⟨x, x₁, x₂, x₃⟩ := exists_idele_ideal (mul_ne_zero n ψ.ne_bot)
  obtain ⟨T, hT⟩ : ∃ T : InfinitePlace F → ℝ, ∀ w, T w = 16 * d * (3 * (A + 1)) * (2 + |s.im - ψ.t w / w.mult| + if w.IsReal then 0 else |(ψ.n w : ℝ)|) :=
    ⟨_, fun _ => rfl⟩
  have two (w) : 2 ≤ T w := by
    rw [hT, add_assoc]; exact (le_add_of_nonneg_right (by positivity)).trans (le_mul_of_one_le_left (by positivity) (by nlinarith))
  have pos (w) := two_pos.trans_le (two w)
  obtain ⟨z, hz⟩ : ∃ z : (mixedSpace F)ˣ, ∀ w, mixedEmbedding.normAtPlace w z.1 = (T w)⁻¹ := by
    refine ⟨.mkOfMulEqOne (fun w => (T w)⁻¹, fun w => (T w : ℂ)⁻¹) (fun w => T w, fun w => T w) (by ext <;> simp [(pos _).ne']), fun w => ?_⟩
    simp [mixedEmbedding.normAtPlace, (pos w).le]
  obtain ⟨m, e⟩ : ∃ m, m⁻¹ = archIdele z * x := ⟨_, inv_inv _⟩
  have inf' (w) : mixedEmbedding.normAtPlace w (arch m⁻¹.1) = (T w)⁻¹ := by simp [e, x₁, hz]
  have fin' (v) : ‖ev v m⁻¹.1‖ = absAt v ((∏ v ∈ S, v.asIdeal) * ψ.𝔪) := by simp [e, x₃]
  have key {y : Idele F} {r} (u : ∀ v, ‖ev v y.1‖ = 1) (h : m.1 * (y.1 - 1) ∈ cube F r) := And.intro (idelic_of_congr ψ u fun v => by
      grw [← map_one (ev v), ← map_sub, ← m.inv_mul_cancel_left (y.1 - 1), map_mul, norm_mul, h.2 v, fin', absAt_mul n ψ.ne_bot, mul_one]
      exact mul_le_of_le_one_left (absAt_pos ..).le (absAt_le_one ..))
    fun w => show ‖(inf w y).1 - 1‖ ≤ (T w)⁻¹ * r from (normAtPlace_arch w (y.1 - 1)).ge.trans (by
      rw [← m.inv_mul_cancel_left (y.1 - 1), map_mul, map_mul, inf']
      exact mul_le_mul_of_nonneg_left (norm_le_iff_normAtPlace.1 h.1 w) (inv_pos.2 (pos w)).le)
  refine ⟨m, ⟨⟨norm_le_iff_normAtPlace.2 fun w => (inf' w).trans_le (inv_le_one_of_one_le₀ (one_le_two.trans (two w))),
    fun v => (fin' v).trans_le (absAt_le_one ..)⟩, fun v => ?_⟩, ⟨fun y u h => ?_, fun y u h => ?_⟩, ?_⟩
  · rw [← inv_eq_one, ← norm_inv, ← ev_inv, fin', absAt_eq_one_iff (mul_ne_zero n ψ.ne_bot), mem, v.prime.dvd_mul]
    simp [v.prime.dvd_finsetProd_iff, prime_dvd_prime_iff_eq, IsDedekindDomain.HeightOneSpectrum.prime, ← IsDedekindDomain.HeightOneSpectrum.ext_iff]
  · have k (w) : inf w y = 1 := by simpa [sub_eq_zero] using (key u h).2 w
    simp [(key u h).1, k]
  · choose l p q using fun w => exists_character_log_norm_le w (ψ.t w) (ψ.n w) a (((key u h).2 w).trans (by grw [← two w]; simp))
    have le : ‖∑ w, l w‖ ≤ 1 / 16 := (norm_sum_le_of_le _ (n := fun _ => (16 * d)⁻¹) fun w _ => by
      grw [q, (key u h).2, hT]; field_simp; rfl).trans (by simp [d])
    suffices power (idelic ψ) (s - 1) y = Complex.exp (∑ w, l w) by grw [this, Complex.norm_exp_sub_one_le] <;> linarith
    simp only [Complex.exp_sum, ← p, Finset.prod_mul_distrib, Finset.prod_inv_distrib, power_apply, (key u h).1, pos_mk, inorm_apply, fin_eq_ev, u,
      finprod_one, mul_one]
    rw [← Complex.exp_sum, ← Finset.sum_mul, Real.log_prod (by simp)]
    congr 1
    exacts [by rw [Circle.coe_inv, circle_prod]; rfl, by simp; ring_nf]
  · rw [← inv_inv m, map_inv, e, map_mul, x₂, inorm_eq]
    simp only [arch_archIdele, mixedEmbedding.norm_apply, hz, ev_archIdele, norm_one, finprod_one, inv_pow, Finset.prod_inv_distrib, mul_one, ← mul_inv,
      inv_inv, hT, mul_pow, Finset.prod_mul_distrib, map_mul, Nat.cast_mul, archSize]
    ring

end Automorphic.Rankin
