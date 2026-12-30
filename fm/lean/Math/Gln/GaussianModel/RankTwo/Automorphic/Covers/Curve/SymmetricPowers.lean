import Gln.GaussianModel.RankTwo.Automorphic.Covers.LocalFactors.HeckeCharacter
import Gln.GaussianModel.RankTwo.Automorphic.Covers.Characters
import Gln.GaussianModel.Foundations.SlidingFunctions.EllipticCurves.MatrixSymmetricPowers

noncomputable section
namespace Automorphic
open GaussianFoundations HeckeCharacters₂ Filter Finset Zeros.LFun Motives.Conductors Local ComplexConjugate
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
open Complex (I exp)
variable {F G : Type} [Field F] [NumberField F] [Group G] [TopologicalSpace G] {f : G → ℂ}

namespace Curve

open Matrix SlidingFunctions.Elliptic in
theorem sym_form (m : ℕ) {A B : Matrix (Fin 2) (Fin 2) ℂ} (h : Bᵀ * A = 1) :
    (symHom m B)ᵀ * diagonal (fun i : Fin (m + 1) => (m.choose i : ℂ)) * symHom m A = diagonal fun i : Fin (m + 1) => (m.choose i : ℂ) := by
  have form (u v : Fin 2 → ℂ) : monomials m u ⬝ᵥ diagonal (fun i : Fin (m + 1) => (m.choose i : ℂ)) *ᵥ monomials m v = (u ⬝ᵥ v) ^ m := by
    simp only [dotProduct, mulVec_diagonal, Fin.sum_univ_two, add_comm (u 0 * _), add_pow, sum_range, monomials]
    congr! 1; ring
  have sep {x y : Fin (m + 1) → ℂ} (e : ∀ u, monomials m u ⬝ᵥ x = monomials m u ⬝ᵥ y) : x = y :=
    congrFun (ext_monomials (M := of fun _ => x) (N := of fun _ => y) fun u => funext fun _ => by simpa [mulVec, dotProduct_comm] using e u) 0
  refine ext_monomials fun v => sep fun u => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  simp only [symHom, MonoidHom.coe_mk, OneHom.coe_mk, sym_monomials, form]
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, h, one_mulVec]

open Matrix SlidingFunctions.Elliptic in
theorem exists_symmetric (h : IsChar 2 f) (m : ℕ) : ∃ χ : G → ℂ, IsChar (m + 1) χ ∧
    ∀ g α β, f g = α + β → f (g ^ 2) = α ^ 2 + β ^ 2 → χ g = Automorphic.sym α β m := by
  obtain ⟨ρ, c, u, t⟩ := h
  let w (i : Fin (m + 1)) : ℂ := √(m.choose i : ℝ)
  have ne i : w i ≠ 0 := by simp [w, Nat.choose_ne_zero i.is_le]
  let D := diagonal w
  let E := diagonal w⁻¹
  have DE : D * E = 1 := by simp [D, E, ne]
  have ED : E * D = 1 := by simp [D, E, ne]
  have sq : D * D = diagonal fun i : Fin (m + 1) => (m.choose i : ℂ) := by simp [D, w, ← Complex.ofReal_mul]
  have real : star D = D ∧ star E = E := by simp [D, E, star_eq_conjTranspose, w]
  refine ⟨fun g => (symHom m (ρ g)).trace, ⟨⟨⟨fun g => D * symHom m (ρ g) * E, by simpa⟩, by simp [mul_assoc, ← mul_assoc E D, ED]⟩,
    (continuous_const.mul (continuous_sym.comp c)).mul continuous_const, fun g => ?_, by simp [trace_mul_cycle D, ED]⟩, fun g α β a b => ?_⟩
  · have := sym_form m (B := (ρ g).map conj) (u g).1
    rw [show (symHom m ((ρ g).map conj))ᵀ = star (symHom m (ρ g)) from congrArg transpose (SlidingFunctions.Elliptic.sym_map _).symm, ← sq] at this
    simpa [mem_unitaryGroup_iff', real, mul_assoc, DE, ED] using congr(E * $this * E)
  rw [← t] at a b
  refine (trace_sym (α := β) (β := α) (a.trans (add_comm ..)) ?_).trans (by simp [Automorphic.sym, sum_range, mul_comm])
  simp only [pow_two, map_mul, trace_fin_two, det_fin_two, Matrix.mul_apply, Fin.sum_univ_two] at a b ⊢
  linear_combination (ρ g 0 0 + ρ g 1 1 + α + β) / 2 * a - b / 2

variable {g : Power F → ℂ} {d : ℝ} {a : ℝ → ℂ} {s : ℂ}

theorem exists_mangoldt (p : 0 ≤ d) (b : ∀ x, ‖g x‖ ≤ d) :
    ∃ (a : ℝ → ℂ) (d : ℝ), (∀ ξ, ‖a ξ‖ ≤ d) ∧ ∀ n, vonMangoldt n * a (Real.log n) = powerSum g n := by
  have le n : ‖powerSum g n‖ ≤ Module.finrank ℚ F * d * vonMangoldt n := by
    grw [powerSum, norm_sum_le_of_le _ fun x _ => norm_mul_le_of_le (Complex.norm_of_nonneg (Real.log_natCast_nonneg _)).le (b x), ← sum_mul, sum_log_le]
    linarith
  refine ⟨fun ξ => powerSum g ⌊Real.exp ξ⌋₊ / vonMangoldt ⌊Real.exp ξ⌋₊, Module.finrank ℚ F * d, fun ξ => ?_, fun n => ?_⟩
  · rw [norm_div, Complex.norm_of_nonneg vonMangoldt_nonneg]; exact div_le_of_le_mul₀ vonMangoldt_nonneg (by positivity) (le _)
  by_cases z : vonMangoldt n = 0
  · simpa [z, eq_comm] using le n
  beta_reduce
  rw [Real.exp_log (mod_cast (ArithmeticFunction.vonMangoldt_ne_zero_iff.1 z).pos), Nat.floor_natCast, mul_div_cancel₀ _ (mod_cast z)]

theorem logCoeff_eq {n} (e : vonMangoldt n * a (Real.log n) = powerSum g n) : logCoeff a n = ∑ x ∈ powers F n, g x / (x.2 : ℕ) := by
  rw [logCoeff, Complex.ofReal_div, div_mul_eq_mul_div, e, powerSum_eq]
  obtain z | ⟨x, m⟩ := (powers F n).eq_empty_or_nonempty
  · simp [z]
  exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (Real.log_pos (mod_cast mem_powers.1 m ▸ Nat.one_lt_pow x.2.ne_zero (one_lt_pnorm x.1))).ne')

theorem hasSum_powers (b : ∀ x, ‖g x‖ ≤ d) (e : ∀ n, vonMangoldt n * a (Real.log n) = powerSum g n) (l : 1 < s.re) :
    HasSum (fun x => g x / (x.2 : ℕ) / (size x : ℂ) ^ s) (LSeries (logCoeff a) s) := by
  have fibre (n) : size ⁻¹' {n} = (powers F n : Set (Power F)) := by ext; simp
  have z := Complex.ne_zero_of_one_lt_re l
  obtain ⟨a₁, _, b₁, e₁⟩ := exists_mangoldt (F := F) (g := 1) zero_le_one (by simp)
  have : Summable fun x : Power F => 1 / ((x.2 : ℕ) : ℝ) / ‖(size x : ℂ) ^ s‖ := by
    refine (summable_partition (fun _ => by positivity) (s := fun n => (powers F n : Set (Power F))) (by simp)).2 ⟨fun _ => .of_finite,
      (LSeriesSummable_of_abscissaOfAbsConv_lt_re (abscissa_lt b₁ l)).norm.congr fun n => ?_⟩
    rw [Finset.tsum_subtype' _ fun x : Power F => 1 / ((x.2 : ℕ) : ℝ) / ‖(size x : ℂ) ^ s‖, sum_congr rfl fun x m => by rw [mem_powers.1 m], ← sum_div,
      LSeries.term_of_ne_zero' z, logCoeff_eq (e₁ n), norm_div, ← Complex.norm_of_nonneg (r := ∑ _ ∈ _, _) (by positivity)]
    simp
  obtain ⟨X, sum⟩ : Summable fun x => g x / (x.2 : ℕ) / (size x : ℂ) ^ s := (this.mul_left d).of_norm_bounded fun x => by
    grw [norm_div, norm_div, b, Complex.norm_natCast]; exact le_of_eq (by ring)
  rwa [LSeries, ((sum.tsum_fiberwise size).congr_fun fun n => ?_).tsum_eq]
  rw [fibre, Finset.tsum_subtype' _ fun x => g x / (x.2 : ℕ) / (size x : ℂ) ^ s, LSeries.term_of_ne_zero' z, logCoeff_eq (e n), sum_div]
  exact sum_congr rfl fun x m => by rw [mem_powers.1 m]

end Curve
open Automorphic.Curve

variable [MeasurableSpace G] (W : Weil F G)

theorem Weil.riemann {κ : Type} {J : Finset κ} {n : ℕ} {χ : G → ℂ} (k : IsChar n χ) (P : Place F → Prop) (γ : Place F → κ → ℂ)
    (unit : ∀ v, P v → ∀ j, ‖γ v j‖ = 1) (roots : ∀ᶠ v in cofinite, P v ∧ ∀ k : ℕ, χ (W.Fr v ^ k) = ∑ j ∈ J, γ v j ^ k) :
    ∃ (L : ℂ → ℂ) (poles : Multiset ℝ), DifferentiableOn ℂ L {s | 0 < s.re} ∧ (∀ s : ℂ, 1 < s.re →
      HasProd (fun v : Subtype P => ∏ j ∈ J, (1 - γ v j * (pnorm v.1 : ℂ) ^ (-s))⁻¹) (L s / (poles.map fun τ : ℝ => s - (1 + τ * I)).prod)) ∧
        ∀ s : ℂ, 0 < s.re → L s = 0 → s.re = 1 / 2 := by
  classical
  let δ v j := if P v then γ v j else 0
  have one v j : ‖δ v j‖ ≤ 1 := by by_cases h : P v <;> simp [δ, h, unit]
  let g (x : Power F) := ∑ j ∈ J, δ x.1 j ^ (x.2 : ℕ)
  have card x : ‖g x‖ ≤ #J := (norm_sum_le_of_le J fun j _ => (norm_pow ..).trans_le (pow_le_one₀ (norm_nonneg _) (one x.1 j))).trans (by simp)
  obtain ⟨a, d, bound, e⟩ := exists_mangoldt (Nat.cast_nonneg _) card
  obtain ⟨Λ, c⟩ := W.completed k
  have le ξ : ‖W.terms χ ξ‖ ≤ n * (Module.finrank ℚ F : ℝ) := by
    have : MeasureTheory.IsFiniteMeasure (W.μ ξ) := ⟨(W.mass ξ).trans_lt (by simp)⟩
    refine (MeasureTheory.norm_integral_le_of_norm_le_const (.of_forall k.norm_le)).trans ?_
    gcongr; exact ENNReal.toReal_le_of_le_ofReal (by simp) (by simpa using W.mass ξ)
  have small {s} := abscissa_small (s := s) (b := a - W.terms χ) (fun ξ => norm_sub_le_of_le (bound ξ) (le ξ))
    ((Local.large (W := W) (g := g) k (roots.mono fun v h _ => by simp [g, δ, h])).mono fun p z hp j pos => sub_eq_zero.2 (mul_left_cancel₀
      (Complex.ofReal_ne_zero.2 (ArithmeticFunction.vonMangoldt_ne_zero_iff.2 (hp.isPrimePow.pow pos.ne'))) ((e _).trans (z hp j pos).symm)))
  have ne {s : ℂ} (p : 0 < s.re) : ((W.poles χ).map fun τ : ℝ => s - τ * I).prod ≠ 0 := by
    simp only [ne_eq, Multiset.prod_eq_zero_iff, Multiset.mem_map, sub_eq_zero]; rintro ⟨τ, -, rfl⟩; simp at p
  have diff (P : Multiset ℝ) : Differentiable ℂ fun s => (P.map fun τ : ℝ => s - τ * I).prod := by induction P using Multiset.induction <;> simp; fun_prop
  refine ⟨fun s => Λ s * exp (LSeries (logCoeff (a - W.terms χ)) s - arch k0 (W.terms χ) s - W.scale χ * s) / ((W.poles χ).map fun τ : ℝ => s - τ * I).prod,
    W.poles χ, fun s p => (((c.entire s).fun_mul (((LSeries_hasDerivAt (small p)).fun_sub (hasDerivAt_archimedean_k0 c.measurable le p)).differentiableAt.fun_sub
      (by fun_prop)).cexp).fun_div (diff _ s) (ne p)).differentiableWithinAt, fun s l => ?_,
    fun s p z => c.riemann s (by simpa only [div_eq_zero_iff, ne p, mul_eq_zero, Complex.exp_ne_zero, or_false] using z)⟩
  have lt v j : ‖δ v j * (pnorm v : ℂ) ^ (-s)‖ < 1 := by
    grw [norm_mul, one, one_mul, Complex.norm_natCast_cpow_of_pos (one_lt_pnorm v).le]
    exact Real.rpow_lt_one_of_one_lt_of_neg (z := -s.re) (mod_cast one_lt_pnorm v) (by linarith)
  have prod := ((hasSum_powers card e l).prod_fiberwise fun v => (hasSum_sum (s := J) fun i _ =>
    (PNat.coe_injective.hasSum_iff fun n z => by simp [show n = 0 by by_contra p; exact z ⟨⟨n, by omega⟩, rfl⟩]).2
      (Complex.hasSum_taylorSeries_neg_log (lt v i))).congr_fun fun j => by
        simp only [g, Function.comp, size, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul, Complex.cpow_neg, sum_div]
        congr! 1; ring).cexp
  refine (hasProd_subtype_iff_mulIndicator (f := fun v => ∏ j ∈ J, (1 - γ v j * (pnorm v : ℂ) ^ (-s))⁻¹) (s := {v | P v})).2 ?_
  convert prod using 1
  · ext v
    simp only [Function.comp, Complex.exp_sum, Complex.exp_neg, Complex.exp_log (isUnit_one_sub_of_norm_lt_one (lt v _)).ne_zero]
    by_cases h : P v <;> simp [δ, h]
  have n := ne (s := s - 1) (by simpa)
  have n' := ne (one_pos.trans l)
  rw [show logCoeff (a - W.terms χ) = logCoeff a - logCoeff (W.terms χ) from funext fun _ => mul_sub ..]
  beta_reduce
  rw [LSeries_sub (LSeriesSummable_of_abscissaOfAbsConv_lt_re (abscissa_lt bound l)) (LSeriesSummable_of_abscissaOfAbsConv_lt_re (abscissa_lt le l)), c.eq s l]
  unfold LGroup.terms
  simp only [Multiset.prod_map_mul, logLocalFactorProduct, Complex.exp_add, Complex.exp_sub, ← sub_sub, sub_right_comm s (_ * I) 1]
  generalize ((W.poles χ).map fun τ : ℝ => s - τ * I).prod = A at n'
  generalize ((W.poles χ).map fun τ : ℝ => s - 1 - τ * I).prod = B at n
  field_simp

theorem Weil.powers (h : IsChar 2 f) {α β : Place F → ℂ} (unit : ∀ v, ‖α v‖ = 1 ∧ ‖β v‖ = 1)
    (roots : ∀ v, ∀ k : ℕ, f (W.Fr v ^ k) = α v ^ k + β v ^ k) (m : ℕ) : ∃ S, Powers S α β m := by
  obtain ⟨χ, k, sym⟩ := exists_symmetric h m
  refine ⟨∅, W.riemann k _ (fun v i => α v ^ i * β v ^ (m - i)) (by simp [unit]) (.of_forall fun v => ⟨notMem_empty v, fun j => ?_⟩)⟩
  rw [sym _ _ _ (roots v j) (by simp only [← pow_mul, roots]), Automorphic.sym]
  congr! 1; ring

end Automorphic
