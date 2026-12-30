import Gln.Results.AllFields.MackeyObstruction.Statement
import Gln.Results.AllFields.MackeyObstruction.ConjugateRepresentation
import Gln.Results.Clauses.GaloisRepresentations.LGroup.ParameterExtension

set_option autoImplicit false

open MainClauses.ArithmeticGeometry AllSums Transfer
open CharactersWithLocalConditions (Gal)

theorem SectionsAndComplements.Close.Gu.extension (G : Groups) (T : Transfer.BaseChange) : SectionsAndComplements.Close.Gu.Extension := fun D l c k K _ _ h B n τ b => by
  have O := (G.2.2 D l c k).1
  have le : (Gal K).comap D.gal ≤ (Gal k).comap D.gal := Subgroup.comap_mono (IntermediateField.fixingSubgroup_le h)
  have up (ρ : AllSums.Rep D k n) (z : Grp D K) : mat ρ z = (ρ ⟨z, le z.2⟩).val := dite_eq_left (le z.2)
  obtain ⟨e, he⟩ := (O.bijection n).sums
  have down (ρ : AllSums.Rep D k n) (r : ∀ z : Grp D K, mat ρ z = mat τ z) : ∃ A, IsParameter A ρ ∧ IsBaseChange h A B := by
    have : IsGalois ℚ CharactersWithLocalConditions.Qb := IsAlgClosure.isGalois ℚ _
    have := (Gal K).quotient_finite_of_isOpen K.fixingSubgroup_isOpen
    have : (Gal K).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    have : ((Gal K).comap D.gal).FiniteIndex := ⟨by rw [Subgroup.index_comap]; exact Subgroup.FiniteIndex.index_ne_zero⟩
    have : (Subgroup.inclusion le).range.FiniteIndex := by rw [Subgroup.inclusion_range]; infer_instance
    have t : τ.toMonoidHom = ρ.toMonoidHom.comp (Subgroup.inclusion le) := MonoidHom.ext fun z => Units.ext (((up ρ z).symm.trans (r z)).trans (dite_eq_left z.2)).symm
    have a := (he _ ⟨ρ, LGroupGaloisRepresentations.Extend.isSemisimple (t ▸ b.semisimple)⟩).1 (e.apply_symm_apply _)
    exact ⟨_, a, (O.extensions K h n n _ B ρ τ a b).1.2 ⟨1, 1, one_mul _, one_mul _, fun z => by simp only [r, mul_one, one_mul]⟩⟩
  refine ⟨⟨fun ⟨A, a⟩ => ?_, fun ⟨ρ, r⟩ => (down ρ r).imp fun _ => And.right⟩, down⟩
  obtain ⟨ρ, p⟩ := Quot.exists_rep (e ⟨A, (((T k K h A).2 B).2 a).1.symm.trans ((((G.2.2 D l c K).1.bijection n).rank B τ b))⟩)
  obtain ⟨X, Y, u, v, w⟩ := (O.extensions K h n n A B ρ τ ((he _ ρ).1 p.symm) b).1.1 a
  obtain ⟨r, j⟩ := exists_conj ρ.1 ⟨X, Y, u, v⟩
  refine ⟨r, fun z => ((up r z).trans (j _)).trans ?_⟩
  show X * (ρ.1 ⟨z, le z.2⟩).val * Y = _
  rw [← up, ← w, mul_assoc, u, mul_one]
