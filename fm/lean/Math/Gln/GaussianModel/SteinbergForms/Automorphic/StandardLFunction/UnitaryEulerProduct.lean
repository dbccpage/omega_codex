import Gln.GaussianModel.FiniteCovers.CuspForms.AllPrimes.EulerProducts
import Gln.GaussianModel.Foundations.Ideles.Defs

noncomputable section
namespace SteinbergForms.Analysis.Standard
open GaussianFoundations.Ideles (Place pnorm)
open GaussianFoundations.HeckeCharacters₂ (Power size isOpen_re)
open FiniteCoverTheory.Forms.AllPrimesCuspForms Complex ComplexConjugate
open scoped Classical

variable {F : Type} [Field F] [NumberField F] {n : ℕ} (S : Finset (Place F)) (α : Place F → Fin n → ℂ) {s : ℂ}

def traces (x : Power F) : ℂ := if x.1 ∈ S then 0 else ∑ i, α x.1 i ^ (x.2 : ℕ)

def euler (s : ℂ) : ℂ := exp (∑' x, traces S α x / (x.2 : ℕ) / (size x : ℂ) ^ s)

variable {S α} (h : ∀ v ∉ S, ∀ i, ‖α v i‖ = 1)
include h

theorem norm_traces (x) : ‖traces S α x‖ ≤ n := by
  unfold traces; split_ifs with k
  exacts [by simp, (norm_sum_le ..).trans (by simp [h _ k])]

theorem summable_traces (l : 1 < s.re) : Summable fun x => traces S α x / (x.2 : ℕ) / (size x : ℂ) ^ s :=
  (summable_term (norm_traces h) l).congr fun _ => (div_div ..).symm

theorem hasProd_euler (l : 1 < s.re) : HasProd (fun v : {v // v ∉ S} => ∏ i, (1 - α v i * (pnorm v.1 : ℂ) ^ (-s))⁻¹) (euler S α s) := by
  let z (i v) := if v ∈ S then 0 else α v i
  have b (i v) : ‖z i v‖ ≤ 1 := by by_cases k : v ∈ S <;> simp [z, k, h]
  have := hasProd_prod (s := .univ) fun i _ => hasProd_term (b i) l
  rw [← exp_sum, ← Summable.tsum_finsetSum fun i _ => summable_term (fun x => (norm_pow ..).trans_le (pow_le_one₀ (norm_nonneg _) (b i x.1))) l,
    ← (Subtype.val_injective (p := (· ∉ S))).hasProd_iff (by simp +contextual [z])] at this
  convert this using 1
  · ext v; simp [z, v.2]
  · exact congrArg exp (tsum_congr fun x => by by_cases k : x.1 ∈ S <;> simp [traces, term, z, k, div_div, Finset.sum_div])

theorem differentiableAt_euler (l : 1 < s.re) : DifferentiableAt ℂ (euler S α) s := by
  obtain ⟨σ, p, q⟩ := exists_between l
  unfold euler; simp only [div_div]
  refine ((differentiableOn_tsum_of_summable_norm (F := fun x s => term (traces S α) s x) ((GaussianFoundations.Statement.Hecke.summable_logTerm 1 (s := σ) p).norm.mul_left (n : ℝ))
    (fun x s _ => ?_) (isOpen_re σ) fun x s l => norm_term_le (norm_traces h) l.out.le x).differentiableAt ((isOpen_re σ).mem_nhds q)).cexp
  have n : (size x : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ (GaussianFoundations.HeckeCharacters₂.isPrimePow_absNorm _).ne_zero)
  exact ((differentiableAt_const _).div ((differentiableAt_id.const_cpow (.inl n)).const_mul _) (mul_ne_zero (by simp) (cpow_ne_zero_iff.2 (.inl n)))).differentiableWithinAt

theorem euler_inv : euler S α⁻¹ (conj s) = conj (euler S α s) := by
  rw [euler, euler, ← exp_conj, conj_tsum]
  congr 2; ext x
  rw [cpow_conj _ _ (by simp [Real.pi_ne_zero.symm])]
  by_cases k : x.1 ∈ S
  · simp [traces, k]
  · simp [traces, k, -inv_pow, fun i => inv_eq_conj (h _ k i)]

end SteinbergForms.Analysis.Standard
