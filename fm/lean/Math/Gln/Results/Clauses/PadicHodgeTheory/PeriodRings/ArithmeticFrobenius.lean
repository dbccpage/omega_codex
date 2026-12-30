import Gln.Results.Clauses.PadicHodgeTheory.PeriodRings.Defs
import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.LocalRestriction

set_option autoImplicit false

open PadicHodge

namespace MainClauses.ArithmeticGeometry.Ring.RingConstants

open FontaineMazurTheory.Character FontaineMazurTheory.Local FontaineMazurTheory.Local.Monodromy in
theorem exists_frobenius (p : ℕ) [Fact p.Prime] : ∃ g : Γ p, HasDegree g 1 0 := by
  have := isGalois_rat ℚ (AlgebraicClosure ℚ)
  let ε := (IsAlgClosed.lift (R := ℚ) (S := AlgebraicClosure ℚ) (M := PadicAlgCl p)).toRingHom
  obtain ⟨I, max, mem, iff⟩ := Parameters.AtEll.exists_ideal ε
  obtain ⟨φ, hφ⟩ := FontaineMazurTheory.Primes.exists_inv_smul_sub_pow_mem (Fact.out : p.Prime) I mem
  have frob : IsFrobeniusPow I p 1 φ := fun x => by rw [pow_one]; exact hφ x
  let 𝔓 : Parameters.PrimeAbove (AlgebraicClosure ℚ) ⟨p, Fact.out⟩ := ⟨I, max, mem⟩
  let E : Parameters.AtEll.Embedding p 𝔓 := ⟨ε, rfl, iff⟩
  obtain ⟨γ, hγ : Periods.restrict ε γ = φ⟩ := E.exists_restrict_eq ⟨φ, 𝔓.mem_group frob⟩
  have hn : γ ∈ (⊥ : PadicCoeffField p).fixingSubgroup := by simp
  have h := (ReciprocityAllWeights.EtaleCohomologyOfVarieties.Arithmetic.hasDegree_iff_isFrobeniusPow iff (g := (⊥ : PadicCoeffField p).fixingSubgroupEquiv ⟨γ, hn⟩) (φ := φ)
    fun x => by rw [← hγ, Periods.restrict_apply]; rfl).2 frob
  refine ⟨γ⁻¹, fun x hx => ?_⟩
  rw [pow_zero, pow_one (γ⁻¹ x)]
  exact h x hx

end MainClauses.ArithmeticGeometry.Ring.RingConstants
