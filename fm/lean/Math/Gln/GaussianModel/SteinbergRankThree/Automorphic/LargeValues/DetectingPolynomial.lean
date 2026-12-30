import Gln.GaussianModel.SteinbergRankThree.Automorphic.LargeValues.PrimeSumDomination
import Gln.GaussianModel.SteinbergRankThree.Automorphic.PrimeMeans
import Gln.GaussianModel.SteinbergRankThree.Automorphic.LargeSieve.Basic
import Gln.GaussianModel.RankTwo.Automorphic.AdjointSquare.AnalyticConductor

noncomputable section

namespace SteinbergRankThree.Analysis.Detect

open NumberField Filter Finset Real Sieve ComplexConjugate
open Automorphic (pnorm_pos one_le_absNorm isCoprime_place absNorm_le_of_dvd)
open Automorphic.Adjoint (archSize_add le_sizeAt sizeAt_le)
open scoped Classical

variable {F : Type} [Field F] [NumberField F] {S : Finset (Place F)} {A : Series S} {C q : ℝ} {g s : Ideal (𝓞 F) → ℂ} {𝔡 𝔵 : Ideal (𝓞 F)}

structure Detector (C q : ℝ) (g s : Ideal (𝓞 F) → ℂ) : Prop where
  one_le : 1 ≤ q
  coprime {𝔫 𝔵} : g 𝔫 ≠ 0 → 𝔵 ∈ ideals F (q ^ 200) → IsCoprime 𝔫 𝔵
  mass_le : mass (q ^ 4) s ≤ C
  le {ψ : Hecke F} {t a} : ψ.Primitive → Sieve.Normal ψ → 1 ≤ a → condAt ψ t ≤ q ^ 200 * a → ‖poly (q ^ 350) g ψ t‖ ≤ C * a + 2 * √‖poly (q ^ 4) s ψ t‖

theorem Detector.part_top (d : Detector C q g s) (m : 𝔵 ∈ ideals F (q ^ 200)) (X) : part X g ⊤ 𝔵 = poly X g := by
  simp only [part, Ideal.absNorm_top, Nat.cast_one, div_one, Ideal.top_mul]
  exact congr_arg _ (funext fun 𝔫 => ite_eq_left_iff.2 fun n => (not_not.1 (mt (d.coprime · m) n)).symm)

theorem Detector.part_zero (d : Detector C q g s) (m : 𝔡 ∈ ideals F (q ^ 200)) (n : 𝔡 ≠ ⊤) (X 𝔵 ψ t) : part X g 𝔡 𝔵 ψ t = 0 := by
  have this (𝔫) : g (𝔡 * 𝔫) = 0 := not_not.1 fun z => n (Ideal.isUnit_iff.1 (isCoprime_self.1 (d.coprime z m).of_mul_left_left))
  simp [part, poly, coprimeRestrict, this]

theorem height_le {ψ : Hecke F} (n : Sieve.Normal ψ) (t) : 2 + |t| ≤ archSize ψ t := by
  simpa [n.first] using (le_sizeAt ψ t Units.dirichletUnitTheorem.w₀).trans (sizeAt_le ..)

theorem exists_detector (h : A.IsCover) : ∃ C ≥ 1, ∃ D > (0 : ℝ), ∀ᶠ q : ℝ in atTop, ∃ g s, Detector C q g s ∧ ∀ c : Ideal (𝓞 F) → ℂ,
    (∀ v : Place F, q ^ 298 ≤ pnorm v → pnorm v ≤ q ^ 302 → ∃ w ≥ (1 : ℝ), c v.asIdeal = w * A.trace v) →
      D ≤ ‖∑ 𝔫 ∈ ideals F (q ^ 350), c 𝔫 * conj (g 𝔫) / 𝔫.absNorm‖ := by
  obtain ⟨φ, k⟩ := exists_kernel
  obtain ⟨C, _, H⟩ := k.poly_le h
  have := k.smooth.continuous
  have z := k.nonneg
  have t₁ := h.mean.tendsto_integral₀ (fun _ => sq_nonneg _) (φ := fun x => x * (exp (-x) * φ x) ^ 2) zero_le_two (by fun_prop)
  have t₂ := h.mean.tendsto_integral₀ (fun _ => sq_nonneg _) (φ := fun x => exp (-x) * φ (x - 300)) (b := 350) (by simp) (by fun_prop)
  have p : 0 < ∫ x in (0 : ℝ)..350, exp (-x) * φ (x - 300) := intervalIntegral.integral_pos (by simp) (by fun_prop)
    (fun x _ => mul_nonneg (exp_nonneg _) (z _)) ⟨300, by norm_num, mul_pos (exp_pos _) (by simpa using k.pos)⟩
  rw [one_smul] at t₂
  obtain ⟨M, m⟩ := t₁.isBoundedUnder_le
  obtain ⟨K, o, u⟩ := exists_ge_ge 1 (max (2 * M ^ 2) (C * (403 + 201 * Module.finrank ℚ F)))
  refine ⟨K, o, _, half_pos p, ?_⟩
  filter_upwards [tendsto_log_atTop.eventually H, eventually_map.1 m, t₂.eventually_const_le (half_lt_self p), tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_ge_atTop 1] with q H m D l Q
  have L : 0 < log q := by positivity
  have e (n : ℕ) {y : ℝ} (e : y = n) : exp (y * log q) = q ^ n := by rw [e, exp_nat_mul, exp_log (by positivity)]
  have sup {v} (n : window A φ (log q) 300 v ≠ 0) := k.support L n
  rw [e 298 (by norm_num), e 302 (by norm_num)] at sup
  obtain ⟨s, ms, es⟩ := exists_square (window A φ (log q) 0) (q ^ 2)
  simp only [← pow_mul, Nat.reduceMul, rpow_ofNat, smul_eq_mul, mul_sum] at ms es m D
  refine ⟨atPrimes (window A φ (log q) 300), s, ⟨Q, fun {𝔫 𝔵} n x => ?_, ms.trans ?_, fun {ψ t a} p n one c => ?_⟩, fun c w => ?_⟩
  · obtain ⟨v, rfl⟩ := exists_of_atPrimes n
    rw [atPrimes_apply] at n; rw [mem_ideals] at x
    exact isCoprime_place.2 fun d => (sup n).1.not_ge (((absNorm_le_of_dvd x.1 d).trans x.2).trans (pow_le_pow_right₀ Q (by simp)))
  · grw [← u, ← le_max_left, mass]
    gcongr
    rw [sum_atPrimes (window A φ (log q) 0) (by simp +contextual)]
    refine (sum_congr rfl fun v _ => ?_).trans_le m
    rw [atPrimes_apply, window, norm_mul, mul_pow, Complex.norm_real, norm_eq_abs, sq_abs, sub_zero]; ring
  · have b := H ψ p t 300 (by norm_num) (q ^ 350) ((e 302 (by norm_num)).trans_le (pow_le_pow_right₀ Q (by simp)))
    rw [e 2 (by simp)] at b
    have N := one_le_absNorm ψ.ne_bot
    have := one_le_cond ψ
    have := archSize_pos ψ t
    have : cond ψ * (2 + |t|) ≤ (q ^ 200 * a) ^ (Module.finrank ℚ F + 2) := by
      have r := archSize_add ψ t (-t)
      have : 0 ≤ condAt ψ t := by unfold condAt; positivity
      rw [neg_add_cancel, abs_neg] at r
      grw [cond, r, show 1 + |t| ≤ 2 + |t| by linarith, height_le n, height_le n, ← c, condAt, mul_pow, ← le_self_pow₀ N (by simp)]; ring_nf; rfl
    have : log (cond ψ * (2 + |t|)) / log q ≤ (Module.finrank ℚ F + 2) * (200 + a) := by
      grw [this, log_pow, log_mul (by positivity) (by positivity), log_pow, log_le_self (x := a) (by positivity), mul_div_assoc, add_div,
        mul_div_cancel_right₀ _ L.ne', ← l]; simp
    grw [b, es, norm_pow, sqrt_sq (norm_nonneg _), this, ← u, ← le_max_right, mul_assoc]
    gcongr C * ?_ + _
    nlinarith [(Module.finrank ℚ F).cast_nonneg (α := ℝ)]
  grw [← Complex.re_le_norm, sum_atPrimes (window A φ (log q) 300) (by simp +contextual), Complex.re_sum, D]
  refine sum_le_sum fun v _ => ?_
  obtain ⟨w, o, r⟩ : ∃ w ≥ (1 : ℝ), c v.asIdeal * conj (window A φ (log q) 300 v) = w * A.trace v * conj (window A φ (log q) 300 v) := by
    by_cases n : window A φ (log q) 300 v = 0
    exacts [⟨1, by simp [n]⟩, (w v (sup n).1.le (sup n).2.le).imp fun _ h => ⟨h.1, by rw [h.2]⟩]
  have := z (log (pnorm v) / log q - 300)
  rw [atPrimes_apply, r, window, map_mul, Complex.conj_ofReal, mul_mul_mul_comm (w : ℂ), Complex.mul_conj', Complex.div_natCast_re]
  grw [← Complex.ofReal_mul, ← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.ofReal_re, o]
  ring_nf; rfl

theorem mass_nonneg (Z) (c : Ideal (𝓞 F) → ℂ) : 0 ≤ mass Z c := by unfold mass; positivity

theorem mass_sift_le (Z 𝔵) (c : Ideal (𝓞 F) → ℂ) : mass Z (coprimeRestrict 𝔵 c) ≤ mass Z c := by
  unfold mass coprimeRestrict; gcongr; split <;> simp

theorem part_top (X 𝔵) (c : Ideal (𝓞 F) → ℂ) : part X c ⊤ 𝔵 = poly X (coprimeRestrict 𝔵 c) := by simp [part]

theorem ideals_one : ideals F 1 = {⊤} := by
  ext 𝔫
  by_cases h : 𝔫 = ⊥ <;> simp [mem_ideals, Nat.le_one_iff_eq_zero_or_eq_one, Ideal.absNorm_eq_zero_iff, h]

@[simp] theorem poly_one (ψ : Hecke F) (t) : poly 1 1 ψ t = 1 := by simpa [poly, ideals_one] using ψ.χ.map_one

@[simp] theorem mass_one : mass (F := F) 1 1 = 1 := by simp [mass, ideals_one]

end SteinbergRankThree.Analysis.Detect
