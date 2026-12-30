import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.CanonicalLifts.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalThetaHeight.ComplexAutomorphisms

set_option autoImplicit false

namespace AbelianMotives.ClassicalResults₂.CanonicalLifts₂
open Polynomial CanonicalThetaHeight.SteinitzComplexAutomorphisms
open ShtukaTheory.Abelian (Qbar)

theorem aOrbit : AOrbit := by
  intro e z h
  let := e.toAlgebra
  by_contra n
  have inj (w : ℂ) (hw : w ∉ Set.range e) : Function.Injective (aeval w : Qbar[X] →ₐ[Qbar] ℂ).toRingHom :=
    transcendental_iff_injective.1 fun k => hw (mem_range k.isIntegral)
  have : Countable Qbar := Cardinal.mk_le_aleph0_iff.1 countable
  have : Uncountable ℂ := Cardinal.aleph0_lt_mk_iff.1 uncountable
  refine Set.not_countable_univ ((h.union (Set.countable_range e)).mono fun w _ => or_iff_not_imp_right.2 fun hw => ?_)
  obtain ⟨τ, hτ⟩ := exists_ringEquiv _ _ (inj z n) (inj w hw)
    (Polynomial.cardinalMk_le_max.trans (max_le countable le_rfl)) uncountable rfl
  refine ⟨τ.toRingHom, RingHom.ext fun a => ?_, by simpa using hτ X⟩
  have := hτ (C a)
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C] at this
  exact this

end AbelianMotives.ClassicalResults₂.CanonicalLifts₂
