import Gln.Results.Clauses.Schemes.Modifications.ResolutionStatement
import Gln.Reciprocity.AllWeights.Schemes.Bertini.ProjectiveSpace
import Gln.AlgebraicGeometry.Flattening.Chow.Defs

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits ReciprocityAllWeights.EtaleCohomologyOfVarieties MainClauses.ArithmeticGeometry.Resolution

namespace MainClauses.ArithmeticGeometry.SchemeModifications

theorem exists_iso_space (R : Type) [CommRing R] (n : ℕ) :
    ∃ e : Space R n ≅ FlatteningTheory.projSpace n (Spec (.of R)), e.hom ≫ FlatteningTheory.projSpace.over n _ = Space.π R n := by
  obtain ⟨m, sq, -⟩ := Space.exists_isPullback ((Int.castRingHom R).comp (ULift.ringEquiv : ULift.{0} ℤ ≃+* ℤ).toRingHom) n
  have : IsIso (terminal.from (Spec (.of (ULift.{0} ℤ)))) := isIso_of_isTerminal specULiftZIsTerminal terminalIsTerminal _
  have sq' : IsPullback (Space.π R n) m (terminal.from _) (terminal.from _) :=
    sq.flip.of_iso (.refl _) (.refl _) (.refl _) (asIso (terminal.from _)) (by simp) (by simp) (terminal.hom_ext _ _) (terminal.hom_ext _ _)
  exact ⟨sq'.isoPullback, sq'.isoPullback_hom_fst⟩

theorem isHProjective_iff {R : Type} [CommRing R] {X : Scheme.{0}} (f : X ⟶ Spec (.of R)) : FlatteningTheory.IsHProjective f ↔ IsProjective f := by
  refine exists_congr fun n => ?_
  obtain ⟨e, he⟩ := exists_iso_space R n
  exact ⟨fun ⟨i, _, h⟩ => ⟨i ≫ e.inv, inferInstance, by rw [← he, Category.assoc, e.inv_hom_id_assoc, h]⟩,
    fun ⟨i, _, h⟩ => ⟨i ≫ e.hom, inferInstance, by rw [Category.assoc, he, h]⟩⟩

end MainClauses.ArithmeticGeometry.SchemeModifications
