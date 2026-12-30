import Gln.Results.AllFields.Lifts.NormalMatrices
import Gln.Results.Clauses.AutomorphicForms.AbstractNumberField.BaseChangeInduction
import Gln.Results.Clauses.GaloisRepresentations.LGroup.ParameterExtension
import Gln.Results.Clauses.AutomorphicForms.IsobaricReciprocity.BrauerNesbitt
import Gln.Results.Clauses.AutomorphicForms.IsobaricReciprocity.SemisimpleDecomposition
import Gln.Results.Clauses.AutomorphicForms.LanglandsParameters.ArchimedeanPlaces
import Gln.Functoriality.Statements.ArchimedeanWeilGroups.MapToGaloisGroup

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Matrix Complex
open scoped Classical ComplexConjugate

noncomputable section
namespace SectionsAndComplements.Close.FunctorialLifts.Weil
open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.Model ArchimedeanWeilGroup.WeilGroupStructure
open ArchimedeanLanglandsParameter (W)
open LocalLanglandsTheory (characterOnComplexUnits characterOnNontrivialCoset)
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (Isob)

variable {F : Type} [Field F] {τ : F →+* ℂ} {n : ℕ}

theorem inJ (u : ℂˣ) : ArchimedeanWeilGroup.InJ (quatJUnit * complexUnitToQuat u) := j_mul u ▸ inJ_complexUnitToQuat_mul_quatJUnit _

theorem real {w : W τ} {u : ℂˣ} (e : w.1 = quatJUnit * complexUnitToQuat u) : ArchimedeanWeilGroup.IsRealEmbedding τ :=
  by_contra fun h => not_both (inC_of_not_isRealEmbedding h w) (e ▸ inJ u)

theorem split (w : W τ) : (∃ u, w.1 = complexUnitToQuat u) ∨ ∃ u, w.1 = quatJUnit * complexUnitToQuat u :=
  (cases τ w).imp (fun h => (exists_eq_complexUnitToQuat_of_inC h).imp fun _ e => e.1) fun h => (exists_eq_mul_quatJUnit_of_inJ h).elim fun z e => ⟨star z, by rw [j_mul, star_star, e]⟩

theorem unitC_injective : Function.Injective complexUnitToQuat := fun _ _ e => Units.ext (ArchimedeanWeilGroup.WeilToGaloisMap.coe_inj (congrArg Units.val e))

theorem exists_hom {H : Type} [Group H] (l : ℂˣ →* H) (J : H) (h : ArchimedeanWeilGroup.IsRealEmbedding τ → J * J = l (-1) ∧ ∀ u, J * l u = l (star u) * J) :
    ∃ L : W τ →* H, (∀ w u, w.1 = complexUnitToQuat u → L w = l u) ∧ ∀ w u, w.1 = quatJUnit * complexUnitToQuat u → L w = J * l u := by
  have ne {w : W τ} {u u'} (a : w.1 = complexUnitToQuat u) (b : w.1 = quatJUnit * complexUnitToQuat u') : False := not_both (a ▸ inC_complexUnitToQuat u) (b ▸ inJ u')
  have ex (w : W τ) : ∃ y, (∀ u, w.1 = complexUnitToQuat u → y = l u) ∧ ∀ u, w.1 = quatJUnit * complexUnitToQuat u → y = J * l u := by
    obtain ⟨u, e⟩ | ⟨u, e⟩ := split w
    · exact ⟨l u, fun u' e' => congrArg l (unitC_injective (e.symm.trans e')), fun _ e' => (ne e e').elim⟩
    · exact ⟨J * l u, fun _ e' => (ne e' e).elim, fun u' e' => congrArg (J * l ·) (unitC_injective (mul_left_cancel (e.symm.trans e')))⟩
  choose f c j using ex
  have sw (u) : complexUnitToQuat u * quatJUnit = quatJUnit * complexUnitToQuat (star u) := by rw [j_mul, star_star]
  refine ⟨.mk' f fun a b => ?_, c, j⟩
  have m : (a * b).1 = a.1 * b.1 := rfl
  obtain ⟨u', e'⟩ | ⟨u', e'⟩ := split b
  · obtain ⟨u, e⟩ | ⟨u, e⟩ := split a
    · rw [c a u e, c b u' e', c _ (u * u') (by rw [m, e, e', map_mul]), map_mul]
    · rw [j a u e, c b u' e', j _ (u * u') (by rw [m, e, e', map_mul, mul_assoc]), map_mul, mul_assoc]
  obtain ⟨p, q⟩ := h (real e')
  replace q (u) : l u * J = J * l (star u) := by rw [q, star_star]
  obtain ⟨u, e⟩ | ⟨u, e⟩ := split a
  · rw [c a u e, j b u' e', j _ (star u * u') (by rw [m, e, e', map_mul, ← mul_assoc, sw, mul_assoc]), map_mul, ← mul_assoc (l u), q, mul_assoc]
  · rw [j a u e, j b u' e', c _ (-1 * (star u * u')) (by rw [m, e, e', map_mul, map_mul, ← j_sq, mul_assoc, mul_assoc, ← mul_assoc (complexUnitToQuat u), sw, mul_assoc]),
      map_mul, map_mul, ← p, mul_assoc, mul_assoc, ← mul_assoc (l u), q, mul_assoc]

theorem finiteIndex : (toW τ).range.FiniteIndex := by
  have : Finite (Subtype.val ⁻¹' {1, quatJUnit} : Set (W τ)) := (Set.toFinite _).preimage Subtype.val_injective.injOn
  have : Finite (W τ ⧸ (toW τ).range) := .of_surjective (fun s : (Subtype.val ⁻¹' {1, quatJUnit} : Set (W τ)) => (s.1 : W τ ⧸ (toW τ).range)) fun y => by
    obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨u, e⟩ | ⟨u, e⟩ := split w
    · exact ⟨⟨1, .inl rfl⟩, QuotientGroup.eq.2 ⟨u, Subtype.ext (eq_inv_mul_of_mul_eq ((one_mul _).trans e.symm))⟩⟩
    · exact ⟨⟨⟨_, j_mem τ (real e)⟩, .inr rfl⟩, QuotientGroup.eq.2 ⟨u, Subtype.ext (eq_inv_mul_of_mul_eq e.symm)⟩⟩
  exact Subgroup.finiteIndex_of_finite_quotient

variable (a : Representation ℂ (W τ) (Fin n → ℂ))
def mat : W τ →* GL (Fin n) ℂ := MonoidHom.toHomUnits
  ⟨⟨fun w => LinearMap.toMatrix' (a w), by rw [map_one, LinearMap.toMatrix'_one]⟩, fun x y => (congrArg LinearMap.toMatrix' (map_mul a x y)).trans (LinearMap.toMatrix'_mul ..)⟩
theorem mat_lin (w) : (mat a w).val.mulVecLin = a w := toLin'_toMatrix' (a w)
theorem mat_vec (w z) : (mat a w).val *ᵥ z = a w z := LinearMap.congr_fun (mat_lin a w) z
theorem eq_mat {w} {g : GL (Fin n) ℂ} (e : g.val.mulVecLin = a w) : g = mat a w :=
  Units.ext (ext_iff_mulVec.2 fun z => (LinearMap.congr_fun e z).trans (mat_vec a w z).symm)
theorem mat_tr (w) : (mat a w).val.trace = LinearMap.trace ℂ _ (a w) := by
  rw [← mat_lin]
  exact (trace_toLin'_eq _).symm
theorem intertwine_iff (w) (X M : Matrix (Fin n) (Fin n) ℂ) : (∀ z, a w (X *ᵥ z) = X *ᵥ M *ᵥ z) ↔ (mat a w).val * X = X * M := by
  simp only [ext_iff_mulVec, ← mulVec_mulVec, mat_vec]

variable {a}
theorem semisimple (h : ArchimedeanWeilGroup.Diag a) : IsSemisimple (mat a) := by
  have := finiteIndex (τ := τ)
  obtain ⟨ι, _, b, l, s, h⟩ := h
  let e := b.indexEquiv (Pi.basisFun ℂ (Fin n))
  have := (Pi.basisFun ℂ (Fin n)).invertibleToMatrix (b.reindex e)
  refine LGroupGaloisRepresentations.Extend.isSemisimple (res := toW τ) (Normal.semisimple (unitOfInvertible ((Pi.basisFun ℂ (Fin n)).toMatrix (b.reindex e))) fun u =>
    ⟨diagonal fun j => ArchimedeanLanglandsParameter.complexQuasiCharacter (l (e.symm j)) (s (e.symm j)) u, Matrix.ext fun i j => ?_, ?_⟩)
  · have := congrFun ((mat_vec a _ _).trans (h (toW τ u) u (e.symm j) rfl)) i
    rw [mul_diagonal, mul_comm, Matrix.mul_apply]
    simp only [val_unitOfInvertible, Module.Basis.toMatrix_apply, Pi.basisFun_repr, Module.Basis.reindex_apply]
    exact this
  · rw [diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_mul_diagonal]
    exact congrArg _ (funext fun _ => mul_comm _ _)

variable {k : Fld} [NumberField k]

theorem trace_conjugate_star (A : Isob k) (t : k →+* ℂ) (u : ℂˣ) : characterOnComplexUnits A (ComplexEmbedding.conjugate t) (star u) = characterOnComplexUnits A t u := by
  have : BaseChangeAndInduction.pE A (ComplexEmbedding.conjugate t) = (BaseChangeAndInduction.pE A t).map fun a => (-a.1, a.2) :=
    (Multiset.bind_congr fun π _ => AutomorphicRepresentationsGL.GaloisRepresentationBasics.embeddingParam_conj π.f t).trans (Multiset.map_bind ..).symm
  rw [characterOnComplexUnits, this, Multiset.map_map]
  exact congrArg _ (Multiset.map_congr rfl fun a _ => (Param.chC_conj _ _ u).trans (congrArg (AutomorphicRepresentationsGL.chC · _ _) (neg_neg _)))

def HasCharacter (L : W τ →* GL (Fin n) ℂ) (A : Isob k) (t : k →+* ℂ) : Prop :=
  (∀ w u, w.1 = complexUnitToQuat u → (L w).val.trace = characterOnComplexUnits A t u) ∧ ∀ w u, w.1 = quatJUnit * complexUnitToQuat u → (L w).val.trace = characterOnNontrivialCoset A t u

variable [NumberField F] {σ : k ≃+* F} {ψ : AutomorphicRepresentation.Fam F n} {A : Isob k} (E : Transfer.Embeddings) (h : Has σ ψ A)
include E h

theorem has (τ) : IsSemisimple (mat (ψ.inf τ)) ∧ HasCharacter (mat (ψ.inf τ)) A (τ.comp σ.toRingHom) := by
  have t := atEm_family E A (τ.comp σ.toRingHom)
  by_cases r : (InfinitePlace.mk (τ.comp σ.toRingHom)).IsReal
  · obtain ⟨d, c⟩ := (h.2 τ).1 r
    refine ⟨semisimple d, fun w u e => ?_, fun w u e => ?_⟩
    · rw [mat_tr, c, e, ArchimedeanWeilGroup.trR, if_pos (inC_complexUnitToQuat u), characterOnComplexUnits, ← t, AdmissibleField.In.atEm, dif_pos r]
      rfl
    · rw [mat_tr, c, e, ArchimedeanWeilGroup.trR, if_neg fun i => not_both i (inJ u), characterOnNontrivialCoset, dif_pos r, Units.val_mul, norm_mul, norm_j, norm_complexUnitToQuat, one_mul]
      rfl
  · obtain ⟨d, c⟩ := (h.2 τ).2 r
    refine ⟨semisimple d, fun w u e => ?_, fun w u e => (r (InfinitePlace.isReal_mk_iff.2 ((ComplexEmbedding.isReal_comp_iff (f := σ)).2 (real e)))).elim⟩
    rw [mat_tr, c, e, t]
    rfl

theorem conjugate {L : W τ →* GL (Fin n) ℂ} (s : IsSemisimple L) (c : HasCharacter L A (τ.comp σ.toRingHom)) :
    ∃ X : GL (Fin n) ℂ, ∀ w z, ψ.inf τ w (X.val *ᵥ z) = X.val *ᵥ (L w).val *ᵥ z := by
  obtain ⟨s', c'⟩ := has E h τ
  obtain ⟨X, x⟩ := IsobaricReciprocityDirectSums.st_brauerNesbitt IsobaricReciprocityDirectSums.st_decompose _ ℂ _ _ _ s s' fun w =>
    (split w).elim (fun ⟨u, e⟩ => (c.1 w u e).trans (c'.1 w u e).symm) fun ⟨u, e⟩ => (c.2 w u e).trans (c'.2 w u e).symm
  exact ⟨X, fun w => (intertwine_iff ..).2 (by rw [x, Units.val_mul, Units.inv_mul_cancel_right, Units.val_mul])⟩

end SectionsAndComplements.Close.FunctorialLifts.Weil
