import Gln.GaussianModel.RankTwo.Automorphic.HeckeCharacters.Main
import Gln.GaussianModel.RankTwo.Automorphic.Covers.CharacterExtension
import Gln.GaussianModel.RankTwo.Automorphic.Ideals.MeanSquare
import Gln.GaussianModel.RankTwo.Automorphic.Primes.Correlation

namespace Automorphic
open Filter Matrix Module ComplexConjugate Primes
variable {F G : Type} [Field F] [NumberField F] [Group G] [TopologicalSpace G] (ρ : G →* U 2) (c : Continuous ρ)
  {V : Submodule ℂ (Fin 2 → ℂ)} (stable : ∀ g, ∀ x ∈ V, (ρ g).1 *ᵥ x ∈ V)
include c stable

theorem exists_ratio (bot : V ≠ ⊥) (top : V ≠ ⊤) : ∃ χ : G → ℂ, IsChar 1 χ ∧ ∀ g, ‖(ρ g).1.trace‖ = ‖1 + χ g‖ := by
  obtain ⟨x, m, z⟩ := V.ne_bot_iff.1 bot
  obtain rfl : ℂ ∙ x = V := Submodule.eq_of_le_of_finrank_le (by simpa) (by
    rw [finrank_span_singleton z]; exact Nat.le_of_lt_succ ((Submodule.finrank_lt top).trans_eq (by simp)))
  choose a e using fun g => Submodule.mem_span_singleton.1 (stable g x m)
  have root g : (ρ g).1.charpoly.IsRoot (a g) := by
    rw [Polynomial.IsRoot, eval_charpoly]
    exact exists_mulVec_eq_zero_iff.1 ⟨x, z, by ext; simp [sub_mulVec, ← e, mulVec_diagonal]⟩
  have unit g : ‖a g‖ = 1 := by
    open scoped Matrix.Norms.L2Operator in
    exact spectrum.norm_eq_one_of_unitary (ρ g).2 (mem_spectrum_iff_isRoot_charpoly.2 (root g))
  have ne g : a g ≠ 0 := norm_ne_zero_iff.1 (by simp [unit g])
  have mul g h : a (g * h) = a g * a h := smul_left_injective ℂ z <| by
    simp only [e (g * h), map_mul, Submonoid.coe_mul, ← mulVec_mulVec, ← e g, ← e h, mulVec_smul, smul_smul, mul_comm]
  obtain ⟨i, (n : x i ≠ 0)⟩ := Function.ne_iff.1 z
  have k : Continuous a := (((continuous_apply i).comp (c.subtype_val.matrix_mulVec (continuous_const (y := x)))).div_const (x i)).congr
    fun g => (div_eq_iff n).2 (congrFun (e g) i).symm
  have det g : ‖(ρ g).1.det‖ = 1 := have := det_of_mem_unitary (ρ g).2; CStarRing.norm_of_mem_unitary this
  refine ⟨fun g => (ρ g).1.det / a g ^ 2, isChar_one_iff.2 ⟨c.subtype_val.matrix_det.div (k.pow 2) (by simp [ne]),
    fun g => by simp [unit, det], fun g h => by simp [mul]; ring⟩, fun g => ?_⟩
  rw [← one_mul ‖1 + _‖, ← unit g, ← norm_mul]
  have r := root g
  simp [charpoly_fin_two] at r
  congr 1; field_simp [ne g]; linear_combination -r

theorem Weil.irreducible [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [HasFourth] [Known.RankinSelberg] (W : Weil F G) (f : Eigenform F)
    (h : ∀ᶠ v in cofinite, (ρ (W.Fr v)).1.trace = f.α v + f.β v) : V = ⊥ ∨ V = ⊤ := by
  by_contra! n
  obtain ⟨χ, k, e⟩ := exists_ratio ρ c stable n.1 n.2
  obtain ⟨ψ, -, m⟩ := W.exists_matches k
  have r := (residue_hecke ψ 0).add (mean_one 0)
  have := (residue_congr ((mean_eigenvalue f 0).add ((r.add (Residue.star (t := 0) (by rw [neg_zero]; exact r))).mul (-1))) (g' := 0)
    (degOne_le ((h.and m).mono fun v ⟨h, m⟩ => ?_)) rfl).nonneg (by simp)
  · split_ifs at this <;> norm_num at *
  have u : χ (W.Fr v) * conj (χ (W.Fr v)) = 1 := by simp [Complex.mul_conj', k.norm_eq]
  simp only [← h, ← m, e, Complex.ofReal_pow, ← Complex.mul_conj', map_add, map_one, Pi.zero_apply]
  linear_combination u

end Automorphic
