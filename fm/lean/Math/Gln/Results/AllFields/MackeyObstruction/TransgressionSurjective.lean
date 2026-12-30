import Gln.Results.AllFields.MackeyObstruction.GaloisTransgression

set_option autoImplicit false

open groupCohomology

namespace SectionsAndComplements.Close.Gu
open Grp

theorem st_onto : St_onto := fun T F K _ _ _ _ _ _ x => by
  induction x using H2_induction_on with | h z => ?_
  have : IsAlgClosure ℚ CharactersWithLocalConditions.Qb := AlgebraicClosure.instIsAlgClosure ℚ
  have : IsAlgClosure ℚ (AlgebraicClosure K) := .ofAlgebraic ℚ K _
  have := IsAlgClosure.isGalois K (AlgebraicClosure K)
  have := krullTopology_t2 (K := ℚ) (L := CharactersWithLocalConditions.Qb)
  let J := IsAlgClosure.equiv ℚ (AlgebraicClosure K) CharactersWithLocalConditions.Qb
  obtain ⟨k, σ, θ, hθ⟩ := chart F J
  have := NumberField.of_ringEquiv _ _ σ
  obtain ⟨r, cr, inv, h⟩ := (exact F K).tate (c := fun g h => (z (g, h)).toMul) θ
    ((continuous_induced_rng (f := Subtype.val)).2 (continuous_conj (k.fixingSubgroup.subtype.comp (θ.toMonoidHom.comp (incl F K))) J.toRingEquiv fun g => hθ _)) (T k)
    fun g h j => (mul_comm _ _).trans ((mem_cocycles₂_iff _).1 z.2 g h j)
  have inv : Inv F r := fun s n n' e => inv s n n' (AlgEquiv.ext e)
  obtain ⟨y, t⟩ := transgression_exists inv
  exact ⟨r, cr, inv, (class_iff inv t ⟨z, fun _ _ => rfl, rfl⟩).2 h ▸ t⟩

end SectionsAndComplements.Close.Gu
