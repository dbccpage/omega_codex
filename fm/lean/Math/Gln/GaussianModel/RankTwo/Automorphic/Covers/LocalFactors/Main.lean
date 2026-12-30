import Gln.GaussianModel.RankTwo.Automorphic.Covers.LocalFactors.PrimePowerMeasures
import Gln.GaussianModel.RankTwo.Automorphic.Covers.LocalFactors.NewtonIdentities
import Gln.GaussianModel.RankTwo.Automorphic.Ideals.EulerProducts

noncomputable section
namespace Automorphic.Local
open GaussianFoundations HeckeCharacters₂ Filter Finset Zeros LFun
open ArithmeticFunction (vonMangoldt)
variable {F G : Type} [Field F] [NumberField F] [Group G] [TopologicalSpace G] [MeasurableSpace G] {b : Place F → ℕ → ℂ} {ψ : Hecke F} {s : ℂ} {a : ℝ → ℂ}

theorem hasSum_newton (le : ∀ v k, ‖b v k‖ ≤ 2) (e : ∀ n : ℕ, vonMangoldt n * a (Real.log n) = powerSum (fun x => b x.1 x.2 * values ψ x) n) (l : 1 < s.re) :
    HasSum (fun 𝔫 => euler (fun v => newton (b v)) 𝔫 * ψ.χ 𝔫 / (𝔫.absNorm : ℂ) ^ s) (Complex.exp (LSeries (logCoeff a) s)) := by
  have m := moment_euler (c := fun v => newton (b v)) (by simp) (fun v => norm_newton (le v)) 1
  have S : Summable fun x : Power F => b x.1 x.2 * ψ.logTerm s x :=
    ((ψ.summable_logTerm l).norm.mul_left 2).of_norm_bounded fun x => norm_mul_le_of_le (le ..) le_rfl
  have L : LSeries (logCoeff a) s = _ := ((S.hasSum.tsum_fiberwise size).congr_fun fun n => ?_).tsum_eq
  swap
  · rw [show size ⁻¹' {n} = (powers F n : Set (Power F)) by ext; simp, Finset.tsum_subtype' _ fun x : Power F => b x.1 x.2 * ψ.logTerm s x,
      LSeries.term_of_ne_zero' (Complex.ne_zero_of_one_lt_re l), logCoeff, Complex.ofReal_div, div_mul_eq_mul_div, e, powerSum_eq, mul_sum, sum_div, sum_div]
    refine sum_congr rfl fun x k => ?_
    obtain rfl := mem_powers.1 k
    rw [mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (Real.log_pos (x := size x) (Nat.one_lt_cast.2 (Nat.one_lt_pow x.2.ne_zero (one_lt_pnorm x.1)))).ne'),
      Statement.Hecke.logTerm, values]; ring
  convert ((m.twist ψ).summable le_rfl l).hasSum
  rw [L]
  refine ((S.hasSum.prod_fiberwise fun v => (S.prod_factor v).hasSum).cexp.congr_fun fun v => ?_).unique (hasProd_twist (by simp) m ψ l)
  rw [Complex.cpow_neg]
  refine (tsum_newton (le v) (ψ.norm_term_lt (one_pos.trans l) v)).trans (congrArg Complex.exp ?_)
  refine (PNat.coe_injective.tsum_eq fun j n => ⟨⟨j, Nat.pos_of_ne_zero (by rintro rfl; simp at n)⟩, rfl⟩).symm.trans (tsum_congr fun j => ?_)
  rw [ψ.logTerm_eq, map_pow]; ring

instance hasLocal [OpensMeasurableSpace G] (W : Weil F G) : W.HasLocal where
  terms_eq {χ ψ} h := by
    obtain ⟨φ, p, -, t, n, e⟩ := ψ.exists_primitive
    have k : W.Matches χ φ := ⟨h.1, by filter_upwards [h.2, eventually_not_dvd ψ.ne_bot] with v h c using h.trans (e _ (isCoprime_place.2 c)).symm⟩
    simpa only [Statement.Hecke.shifts, Statement.Hecke.shift, Statement.Hecke.order, t, n] using (classical_terms k p).2.1
  conductor_eq h p := (classical_terms h p).2.2 _
  coefficients h roots := by
    obtain ⟨b, le, e⟩ := exists_means W h
    exact ⟨fun v => newton fun k => b (v, k.toPNat'), by simp, fun v => norm_newton fun _ => le _,
      e.mono fun v e => funext (newton_eq fun j p => by simp [e.1, roots, p]),
      e.mono fun v e χ ψ m p mod s => hasSum_newton (fun _ _ => le _) (by simpa using! e.2 χ ψ m p mod)⟩

end Automorphic.Local
