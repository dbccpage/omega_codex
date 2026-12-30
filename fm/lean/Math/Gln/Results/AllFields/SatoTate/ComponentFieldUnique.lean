import Gln.Results.AllFields.SatoTate.Statement
import Gln.Results.AllFields.SatoTate.IntermediateFields
import Gln.Results.Clauses.AutomorphicForms.JointSatoTate.Chebotarev

set_option autoImplicit false

noncomputable section

namespace SectionsAndComplements.Close.Gb
open LocalLanglandsTheory MainClauses.ArithmeticGeometry Fields
open CharactersWithLocalConditions (Fld)
open Lift (U)
open Transfer (Grp)
open MainClauses.ArithmeticGeometry.Param (mat)
open Joint (image toImage)

variable {D : Datum} {k : Fld} [NumberField k] {F : Type} [Field F] [NumberField F] {σ : k ≃+* F} {n : ℕ} {ρ : Param.Rep D k n} {θ : Gal(Qb/k) ≃* Gal(AlgebraicClosure F/F)}

omit [NumberField k] in
theorem component_move {k' : Fld} {ρ' : Param.Rep D k' n} {x : D.Z} (i : Param.Iso (mat ρ') fun z => mat ρ (x⁻¹ * z * x)) (m : ∀ z : Grp D k', x⁻¹ * z * x ∈ (CharactersWithLocalConditions.Gal k).comap D.gal) (z)
    (h : toImage ρ' z ∈ connectedComponent 1) : toImage ρ ⟨_, m z⟩ ∈ connectedComponent 1 := by
  obtain ⟨X, Y, -, o, e⟩ := i
  have := Joint.compact_image ρ
  have v (w : Grp D k') : Y * (toImage ρ' w).val.val * X = (toImage ρ ⟨_, m w⟩).val.val := show Y * (ρ' w).val * X = (ρ ⟨_, m w⟩).val by
    have a := e w
    simp only [mat, dite_eq_left w.2, dite_eq_left (m w)] at a
    rw [mul_assoc, a, ← mul_assoc, o, one_mul]
  refine conjugate (Γ' := image ρ') (S := ρ'.toMonoidHom.range) (a := toImage ρ' z) o (fun y => y.2) ?_ (v z) h
  rintro _ ⟨w, rfl⟩
  exact ⟨toImage ρ ⟨_, m w⟩, (v w).symm⟩

theorem field_le {rec} (P : Parameters rec D σ) {k' : Fld} [NumberField k'] {σ' : k' ≃+* F} {θ' ψ} {ρ' : Param.Rep D k' n} {L L' q q'} (c : Field.IsChart σ θ) (c' : Field.IsChart σ' θ')
    (p : IsParameter σ ψ ρ) (p' : IsParameter σ' ψ ρ') (f : IsField ρ θ L q) (f' : IsField ρ' θ' L' q') : L ≤ L' := by
  obtain ⟨J, h, e⟩ := c
  obtain ⟨J', h', e'⟩ := c'
  obtain ⟨x, hx⟩ := D.onto (J.trans J'.symm).toRatAlgEquiv
  have u (w) : J' (D.gal x w) = J w := by rw [hx]; exact J'.apply_symm_apply _
  have s (z : Grp D k') (w) : J (D.gal (x⁻¹ * z * x) w) = θ' (k'.fixingSubgroupEquiv ⟨D.gal z, z.2⟩) (J w) := by
    rw [← u, ← u, e', ← AlgEquiv.mul_apply, ← map_mul, mul_assoc, mul_inv_cancel_left, map_mul]
    rfl
  have m (z : Grp D k') : x⁻¹ * z * x ∈ (CharactersWithLocalConditions.Gal k).comap D.gal := fun a => J.injective ((s z a).trans (by rw [show J a = _ from h a, AlgEquiv.commutes]))
  have i := ((P.model k' σ').2.1 x (fun a => J'.injective (by
    rw [u, show J (embedding σ a) = _ from h (σ.symm a), show J' (embedding σ' a) = _ from h' (σ'.symm a), σ.apply_symm_apply, σ'.apply_symm_apply])) n ψ ρ ρ' p).1 p'
  refine le_of_fixes fun g w a => ?_
  obtain ⟨g, rfl⟩ := θ'.surjective g
  obtain ⟨⟨g, b⟩, rfl⟩ := k'.fixingSubgroupEquiv.surjective g
  obtain ⟨z, rfl⟩ := D.onto g
  have o := (f.components.2 _).2 (component_move i m ⟨z, b⟩ ((f'.components.2 _).1 (AlgEquiv.ext fun a => Subtype.ext ((f'.gal ⟨z, b⟩ a).trans (w a)))))
  have r := f.gal ⟨_, m ⟨z, b⟩⟩ a
  rw [o, ← J.apply_symm_apply a, e] at r
  rw [← J.apply_symm_apply a]
  exact (s ⟨z, b⟩ _).symm.trans (r.symm.trans (J.apply_symm_apply _).symm)

end SectionsAndComplements.Close.Gb
