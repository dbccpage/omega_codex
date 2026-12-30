import Gln.GaussianModel.SteinbergRankThree.Automorphic.Defs
import Gln.GaussianModel.RankTwo.Automorphic.Ideals.Basic

noncomputable section

namespace SteinbergRankThree.Analysis.Phase

open NumberField Filter Topology Finset ComplexConjugate MeasureTheory
open Complex (I)

variable {F : Type} [Field F] [NumberField F]

scoped instance instMeasurableSpaceHecke : MeasurableSpace (Hecke F) := ⊤

scoped instance instDiscreteMeasurableSpaceHecke : DiscreteMeasurableSpace (Hecke F) := ⟨fun _ => trivial⟩

structure Orthogonal (𝔪 : Ideal (𝓞 F)) (μ : Measure (Hecke F)) (L : ℝ) : Prop where
  modulus : ∀ᵐ ψ ∂μ, ψ.𝔪 = 𝔪
  zero (𝔞 𝔟 : Ideal (𝓞 F)) (ξ : InfinitePlace F → ℝ) : 𝔞 ≠ 𝔟 → (𝔞 * 𝔟).absNorm ≤ Real.exp L → ‖ξ‖ ≤ L →
    ∫ ψ, Circle.exp (∑ w, ψ.t w * ξ w) * (ψ.χ 𝔞 * conj (ψ.χ 𝔟)) ∂μ = 0

def level (v : Place F) : ℕ := Nat.log 2 (Nat.log 2 (pnorm v))

variable (F) in
def block (i : ℕ) : Finset (Place F) := {v ∈ primes F (2 ^ 2 ^ (i + 1)) | level v = i}

theorem le_level (v : Place F) : (pnorm v : ℝ) ≤ 2 ^ 2 ^ (level v + 1) := by
  exact_mod_cast (Nat.lt_pow_of_log_lt one_lt_two (Nat.lt_pow_succ_log_self one_lt_two _)).le

theorem level_le (v : Place F) : 2 ^ 2 ^ level v ≤ (pnorm v : ℝ) := by
  have := Automorphic.one_lt_pnorm v
  exact_mod_cast Nat.pow_le_of_le_log (by omega) (Nat.pow_log_le_self 2 (Nat.log_pos one_lt_two this).ne')

theorem le_exp_level (v : Place F) : (pnorm v : ℝ) ≤ Real.exp (2 ^ (level v + 1)) := by
  grw [le_level, pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp 1] : 2 ≤ Real.exp 1)]
  simp

@[simp] theorem mem_block {v : Place F} {i} : v ∈ block F i ↔ level v = i := by
  simp only [block, mem_filter, Automorphic.mem_primes, and_iff_right_iff_imp]
  exact fun h => h ▸ le_level v

def Small (c : Place F → ℕ → ℂ) : Prop := ∃ r : Place F → ℝ, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, (∀ v k, ‖c v k‖ ≤ r v * ρ ^ k) ∧
  Tendsto (fun i => ∑ v ∈ block F i, r v ^ 2) atTop (𝓝 0)

def term (c : ℕ → ℂ) (K : ℕ) (z : ℂ) : ℝ := (∑ k ∈ Icc 1 K, c k * z ^ k).im

def head (c : Place F → ℕ → ℂ) (n : ℕ) (ψ : Hecke F) : ℝ := ∑ i ∈ range n, ∑ v ∈ block F i, term (c v) (n - i) (ψ.χ v.asIdeal)

end SteinbergRankThree.Analysis.Phase
