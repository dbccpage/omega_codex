import Gln.GaussianModel.RankTwo.Automorphic.Primes.CorrelationResidues
import Gln.GaussianModel.Foundations.Hecke.LFunctions.HigherPrimePowers

namespace Automorphic.Primes
open Filter Topology Finset ComplexConjugate GaussianFoundations.HeckeCharacters₂ GaussianFoundations.Statement.Hecke
open Complex (I)
variable {F : Type} [Field F] [NumberField F]

theorem hasSum_primed (ψ : Hecke F) {s : ℂ} (l : 0 < s.re) :
    HasSum (fun v : Place F => primeWeight v * Complex.exp (-s * Real.log (pnorm v)) * ψ.χ v.asIdeal) (LSeries (primed ψ.coeff) (1 + s)) := by
  obtain ⟨σ, a, b⟩ := exists_between (show 1 < (1 + s).re by simpa)
  have h := (dirichlet_deriv (N := Ideal.absNorm) (a := fun 𝔫 => if 𝔫.absNorm.Prime then ψ.χ 𝔫 else 0) ((summable_ideals F a).of_nonneg_of_le (fun _ => by positivity)
    fun 𝔫 => by rw [← one_div]; gcongr; split_ifs <;> simp [ψ.norm_le]) (one_pos.trans a) b).2
  rw [show LSeries _ _ = _ from ((h.tsum_fiberwise Ideal.absNorm).congr_fun fun n => ?_).tsum_eq]
  · refine ((IsDedekindDomain.HeightOneSpectrum.asIdeal_injective.hasSum_iff fun 𝔫 n => ?_).2 h).congr_fun fun v => ?_
    · rw [ite_eq_right fun P : 𝔫.absNorm.Prime => n ⟨⟨𝔫, Ideal.isPrime_of_irreducible_absNorm P, mt Ideal.absNorm_eq_zero_iff.2 P.ne_zero⟩, rfl⟩]; simp
    have z : (pnorm v : ℂ) ≠ 0 := mod_cast (one_lt_pnorm v).ne_bot
    rw [Function.comp, Complex.cpow_add _ _ z, Complex.cpow_one, Complex.cpow_def_of_ne_zero z, primeWeight]
    split_ifs <;> simp [Complex.exp_neg]; ring_nf
  rw [show Ideal.absNorm ⁻¹' {n} = ofNorm F n by ext; simp, tsum_fintype, sum_finset_coe fun 𝔫 : Ideal _ =>
    Real.log 𝔫.absNorm * ((if 𝔫.absNorm.Prime then ψ.χ 𝔫 else 0) / 𝔫.absNorm ^ (1 + s)), sum_congr rfl fun _ e => by rw [mem_ofNorm.1 e]]
  by_cases P : n.Prime
  · simp [P, P.ne_zero, primed, GaussianFoundations.Statement.Hecke.coeff, ← mul_sum, ← sum_div, mul_div_assoc]
  · simp [P, primed, LSeries.term]

open Classical in
theorem residue_hecke (ψ : Hecke F) (τ : ℝ) : Residue (fun v : Place F => ψ.χ v.asIdeal) τ (if ψ.IsPower (τ * I) then 1 else 0) := by
  obtain ⟨m, u, E, h⟩ := ψ.exists_E
  have a := h.mild.1.analyticAt (1 + τ * I)
  have c := (((a.deriv.div a (h.ne_zero (by simp))).add (LSeries_analyticOnNhd _ _ ((LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
    fun y => ψ.summable_rest y).trans_lt (EReal.coe_lt_coe (by norm_num))))).continuousAt.comp (continuous_const_add 1).continuousAt).neg
  refine ⟨fun s => m / (s - u * I) - (if ψ.IsPower (τ * I) then 1 else 0) / (s - τ * I) + _, _, (ContinuousAt.add ?_ c).continuousWithinAt, fun s l => ?_⟩
  · simp only [h.isPower_iff]
    obtain rfl | rfl := Nat.le_one_iff_eq_zero_or_eq_one.1 h.le
    · simpa using continuousAt_const
    by_cases e : τ = u
    exacts [by simpa [e] using continuousAt_const, by simp [e]; fun_prop (disch := simpa [sub_eq_zero])]
  convert hasSum_primed ψ l using 1
  have o : 1 < (1 + s).re := by simpa
  simp only [Pi.neg_apply, Function.comp, Pi.add_apply, Pi.div_apply, ← logDeriv_apply, h.logDeriv_eq o, LSeries_sub (ψ.summable_mangoldt o) (ψ.summable_primed _ o)]
  ring_nf

theorem mean_one : Mean (fun _ : Place F => 1) 1 := fun τ => residue_congr (residue_hecke 1 τ) (.of_forall fun v => one_χ v.ne_bot) <| by
  congr 1; exact propext ⟨fun h => by simpa using h.unique isPower_one, fun e => by simpa [e] using isPower_one⟩

end Automorphic.Primes
