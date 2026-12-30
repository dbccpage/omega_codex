import Gln.Results.Clauses.AutomorphicForms.Newforms.Steps

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField

namespace MainClauses.ArithmeticGeometry.Newform
open GeneralLinearForms.MainStatements₂.Classical2

theorem pow_card {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {d : ℕ} {r : Gal(E/ℚ) →* GL (Fin d) ℂ} {β a} (h : IsArtin r β a)
    {p : ℕ} (hp : p.Prime) : ∀ z ∈ β p, z ^ Nat.card Gal(E/ℚ) = 1 := by
  have := Fact.mk hp
  obtain ⟨P, max, lo⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 E) (Ideal.span {(p : ℤ)})
  have mem : (p : 𝓞 E) ∈ P := by
    have : (p : ℤ) ∈ P.under ℤ := lo.1 ▸ Ideal.mem_span_singleton_self _
    simpa [Ideal.mem_comap] using this
  have : Finite (𝓞 E ⧸ P) := Ideal.finiteQuotientOfFreeOfNeBot _ fun z => hp.ne_zero (by simpa [z] using mem)
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ Gal(E/ℚ) P
  obtain ⟨keeps, e⟩ := (h p P hp max.isPrime mem).2 σ fun x => by
    have := hσ x
    rwa [← lo.1, Int.card_ideal_quot] at this
  intro z hz
  obtain ⟨v, hv⟩ := ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ z).2 (Polynomial.isRoot_of_mem_roots (e ▸ hz))).exists_hasEigenvector
  have ne : v.1 ≠ 0 := fun z => hv.2 (Subtype.ext z)
  have big : Module.End.HasEigenvector (r σ).val.toLin' z v.1 := ⟨Module.End.mem_eigenspace_iff.2 (congrArg Subtype.val hv.apply_eq_smul), ne⟩
  have := big.pow_apply (Nat.card Gal(E/ℚ))
  rw [← Matrix.toLin'_pow, ← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one', map_one, Units.val_one, Matrix.toLin'_one, LinearMap.id_apply] at this
  exact smul_left_injective ℂ ne (this.symm.trans (one_smul _ _).symm)

end MainClauses.ArithmeticGeometry.Newform
