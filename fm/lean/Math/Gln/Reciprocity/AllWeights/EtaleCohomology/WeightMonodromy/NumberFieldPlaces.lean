import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.DeRhamOfWeight
import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.ArithmeticOfWeight
import Gln.Reciprocity.AllWeights.GaloisRepresentations.WeightMonodromy.Main

set_option synthInstance.maxHeartbeats 200000

noncomputable section

open NumberField IsDedekindDomain

namespace FontaineMazurTheory.Automorphy.CMFields

open Character Character.Euler Traces.Galois Completion Parameters Local.Parameters Above ReciprocityAllWeights.EtaleCohomologyOfVarieties

variable {k : CharactersWithLocalConditions.Fld} [NumberField k] {ℓ r w : ℕ} [prime : Fact ℓ.Prime] {ρ ρ' : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin r) (PadicAlgCl ℓ)}

theorem _root_.ReciprocityAllWeights.EtaleCohomologyOfVarieties.HasWeight.isPureAway (h : HasWeight ρ w) (cont : Continuous ρ) : IsPureAway ρ w := by
  obtain ⟨bad, ar⟩ := h.isArithmetic cont
  intro v out
  have ne := mt ((Completion.natCast_mem_iff v ℓ).trans (Nat.prime_dvd_prime_iff_eq v.residueChar_prime prime.out)).2 out
  exact ⟨exists_isWeilDeligne_of_ne_residueChar cont ne, fun V => isPureWeilDeligne_of_residueChar_ne ar ne⟩

theorem _root_.ReciprocityAllWeights.EtaleCohomologyOfVarieties.HasWeight.isPureAbove (h : HasWeight ρ w) (cont : Continuous ρ) (ι : CharactersWithLocalConditions.Qb ≃ₐ[k] AlgebraicClosure k)
    (deRham : FontaineMazurTheory.IsDeRham (ρ.comp ι.autCongr.symm.toMonoidHom)) : IsPureAbove ρ w := by
  obtain ⟨bad, ar⟩ := h.isArithmetic cont
  have coefficients : DeRham.Kummer.CoefficientsIn (ℓ := ℓ) ⊤ ρ := fun e φ v => by
    obtain ⟨f, mem, eq⟩ := deRham.coefficientsIn (e.comp ι.symm.toRingEquiv.toRingHom) φ v
    refine ⟨f, mem, fun g s k => ?_⟩
    have := eq g (ι.autCongr s) fun x => by simpa using k (ι.symm x)
    rwa [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] at this
  intro v mem
  exact isPureWeilDeligne_of_residueChar_eq ar (fun a b x y => entry_mem (f := (matrixOf ρ · a b)) cont coefficients
    (fun g => congrFun₂ (matrixOf_inclusion ρ g) _ _) (fun g no => congrFun₂ ((isExtended_matrixOf ρ).zero g no) _ _) x y)
    (((Completion.natCast_mem_iff v ℓ).trans (Nat.prime_dvd_prime_iff_eq v.residueChar_prime prime.out)).1 mem)

theorem _root_.ReciprocityAllWeights.EtaleCohomologyOfVarieties.HasWeight.semisimplified (eleven : ArithmeticRepresentationsAreDeRham) (h : HasWeight ρ w)
    (ss : IsSemisimplification ρ ρ') : IsPureAway ρ' w ∧ IsPureAbove ρ' w :=
  have h' := h.of_isSemisimplification ss
  have ⟨ι, deRham⟩ := h'.isDeRham eleven ss.1 ss.2.2
  ⟨h'.isPureAway ss.1, h'.isPureAbove ss.1 ι deRham⟩

end FontaineMazurTheory.Automorphy.CMFields
