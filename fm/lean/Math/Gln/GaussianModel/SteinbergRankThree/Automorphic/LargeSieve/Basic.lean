import Gln.GaussianModel.SteinbergRankThree.Automorphic.LargeSieve.Defs
import Gln.GaussianModel.RankTwo.Automorphic.FourthMoment.Mellin.InfinityType
import Gln.GaussianModel.RankTwo.Automorphic.FourthMoment.Resolution.ResidueCharacterOrthogonality

noncomputable section

namespace SteinbergRankThree.Analysis.Sieve

open NumberField Finset ComplexConjugate MeasureTheory
open Complex (I)
open scoped Classical

export Automorphic (mem_ideals absNorm_pos)
export Automorphic.Fourth.Mellin (one_le_archSize)
export Automorphic.Fourth.Resolve (totient_pos)

variable {F : Type} [Field F] [NumberField F] {ψ φ : Hecke F} {𝔫 : Ideal (𝓞 F)}

theorem hecke_ext (m : ψ.𝔪 = φ.𝔪) (t : ψ.t = φ.t) (n : ψ.n = φ.n) (h : ∀ 𝔫 ≠ ⊥, IsCoprime 𝔫 ψ.𝔪 → ψ.χ 𝔫 = φ.χ 𝔫) : ψ = φ := by
  have : ψ.χ = φ.χ := by
    ext 𝔫
    by_cases b : 𝔫 = ⊥; simp [b]
    by_cases c : IsCoprime 𝔫 ψ.𝔪
    exacts [h 𝔫 b c, (ψ.eq_zero _ c).trans (φ.eq_zero _ (m ▸ c)).symm]
  cases ψ; cases φ; congr

theorem archSize_eq [IsTotallyReal F] (ψ : Hecke F) (t) : archSize ψ t = ∏ w, (2 + |t - ψ.t w|) := by
  simp [archSize, IsTotallyReal.isReal]

theorem archSize_pos (ψ : Hecke F) (t) : 0 < archSize ψ t := one_pos.trans_le (one_le_archSize ψ t)

@[fun_prop] theorem continuous_archSize (ψ : Hecke F) : Continuous (archSize ψ) := by unfold archSize; fun_prop

theorem twistedChar_eq (ψ : Hecke F) (t 𝔫) : twistedChar ψ t 𝔫 = ψ.χ 𝔫 * Complex.exp ((-(t * Real.log 𝔫.absNorm) : ℝ) * I) := by
  by_cases b : 𝔫 = ⊥; simp [twistedChar, b]
  rw [twistedChar, ← Complex.ofReal_natCast, GaussianFoundations.Statement.Hecke.ofReal_cpow_eq (absNorm_pos b), div_eq_mul_inv, ← Complex.exp_neg]
  push_cast; ring_nf

theorem norm_twistedChar_le (ψ : Hecke F) (t 𝔫) : ‖twistedChar ψ t 𝔫‖ ≤ 1 := by
  rw [twistedChar_eq, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]; exact ψ.norm_le _

@[fun_prop] theorem continuous_twistedChar (ψ : Hecke F) (𝔫) : Continuous (twistedChar ψ · 𝔫) := by simp only [twistedChar_eq]; fun_prop

theorem poly_eq (Z c) (ψ : Hecke F) (t) : poly Z c ψ t = ∑ 𝔫 ∈ ideals F Z, c 𝔫 / √𝔫.absNorm * twistedChar ψ t 𝔫 := sum_congr rfl fun 𝔫 m => by
  have p := absNorm_pos (mem_ideals.1 m).1
  rw [twistedChar, Complex.cpow_add _ _ (mod_cast p.ne'), Real.sqrt_eq_rpow, Complex.ofReal_cpow p.le]
  push_cast; ring

@[fun_prop] theorem continuous_poly (Z c) (ψ : Hecke F) : Continuous (poly Z c ψ) := by rw [funext (poly_eq Z c ψ)]; fun_prop

theorem exists_poly_le (Z c) : ∃ C, ∀ (ψ : Hecke F) t, ‖poly Z c ψ t‖ ≤ C :=
  ⟨_, fun ψ t => poly_eq Z c ψ t ▸ norm_sum_le_of_le _ fun 𝔫 _ => norm_mul_le_of_le le_rfl (norm_twistedChar_le ψ t 𝔫)⟩

def pairBy (K : F → ℂ) (X : ℝ) (a b : Ideal (𝓞 F) → ℂ) (𝔮 : Ideal (𝓞 F)) : ℂ :=
  ∑ 𝔪 ∈ ideals F X, ∑ 𝔫 ∈ ideals F X, a 𝔪 / √𝔪.absNorm * conj (b 𝔫 / √𝔫.absNorm) * ∑' γ : F, if Links 𝔮 𝔪 𝔫 γ then K γ else 0

variable (F) in
class HasSigned : Prop where
  pair_eq {k} {𝔮 : Ideal (𝓞 F)} (e X a b) : IsTest k → 𝔮 ≠ ⊥ → pairBy (fun γ => sign e γ * k fun w => Real.log (w γ)) X a b 𝔮 = ∑ x ∈ triples 𝔮,
    (density F / (x.1.1.absNorm * totient (x.1.2 * x.2)) : ℝ) *
      ∑' ψ : {ψ ∈ signed e x.2 | ψ.Primitive}, ∫ t, hat k ψ t * (part X a x.1.1 x.1.2 ψ t * conj (part X b x.1.1 x.1.2 ψ t))

end SteinbergRankThree.Analysis.Sieve
