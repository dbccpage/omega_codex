import Gln.Results.Clauses.AutomorphicForms.JointSatoTate.Steps
import Gln.Results.Clauses.AutomorphicForms.JointSatoTate.AdicSatoTateGroup
import Gln.Results.Clauses.AutomorphicForms.CuspFormCorrespondence.RealExponents
import Gln.Results.Clauses.LFunctions.Varieties.Statement

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open NumberField MeasureTheory Filter FontaineMazurTheory.SatoTate

namespace MainClauses.ArithmeticGeometry.Joint
open LocalLanglandsTheory MainClauses.ArithmeticGeometry.Param Law.Indep
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (Isob satI)

variable {D : Datum} {k : Fld} [NumberField k] {A B : Isob k}

theorem unitaryPart (W : AutomorphicFormDictionary) (G : GaloisRepDefinitionsComparison) (O : GeneralLinearForms.MainStatements₂.OverField k) (T : Twists k) (alg : IsLAlgebraic A) :
    ∃ B, (∀ B', IsUnitaryPart (satI A) B' ↔ B' = B) ∧ IsNormalised B ∧ AutomorphicTensorProduct.rank B = AutomorphicTensorProduct.rank A := by
  obtain ⟨P, same, -⟩ := (G k).1.2.1 A
  obtain ⟨B, sB, -⟩ := (W.2 k).bijection.1 (P.map Prod.fst)
  have u := roots_unit O P ((((G k).1.2.2 P A).2 same).2.2 alg)
  have e : ∀ᶠ v in cofinite, satI B v = (satI A v).map fun α : ℂ => α / ‖α‖ := by
    filter_upwards [u, same, sB.2] with v a b c
    rw [c, a.1, b]
  refine ⟨B, fun B' => ⟨fun h => Dict.isobaric_unique (EventuallyEq.trans h.2 (EventuallyEq.symm e)), fun h => h ▸ ⟨sB.1, e⟩⟩, fun π m =>
    ((T π).2 (sB.1 π m)).2.2 (.inr ?_) π (Multiset.mem_singleton_self _), ?_⟩
  · filter_upwards [u, sB.2] with v a c z hz
    rw [satI, Multiset.singleton_bind] at hz
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_of_le (c.trans a.1).le (Multiset.mem_bind.2 ⟨π, m, hz⟩))
    exact isAlgebraic_unit (a.2 w hw)
  · have : Infinite (AutomorphicTensorProduct.Pl k) := WeilDeligneTheory.A.infinite_heightOneSpectrum₂
    obtain ⟨v, ⟨e, a⟩, b⟩ := ((e.and (LocalLanglandsTheory.Dict.sph_ae compatibilityPrerequisites_holds.inn.glob A)).and (LocalLanglandsTheory.Dict.sph_ae compatibilityPrerequisites_holds.inn.glob B)).exists
    rw [← LocalLanglandsTheory.Dict.card_satake_eq_rank₄ compatibilityPrerequisites_holds.inn.glob a, ← LocalLanglandsTheory.Dict.card_satake_eq_rank₄ compatibilityPrerequisites_holds.inn.glob b, e, Multiset.card_map]

theorem governs (geometric : SatoTateMaximalCompact.Geometric) (S : Sums D k) {r ℓ : ℕ} [Fact ℓ.Prime] {ρ : Rep D k r} {σ : PadicAlgCl ℓ ≃+* ℂ}
    {R : Gal(AlgebraicClosure k/k) →* GL (Fin r) (PadicAlgCl ℓ)} (part : IsUnitaryPart (satI A) B) (norm : IsNormalised B) (par : IsParameter B ρ) (geo : IsGeometric R)
    (mat : MainClauses.ArithmeticGeometry.Matches σ R A) : Governs ρ σ R := by
  choose z hz using S.frobenius
  have d := (S.single r ρ).1 z hz
  have law := geometric k ℓ σ.toRingHom _ R geo
  exact ⟨law, same_law law geo mat d.compact (d.natural.2.2 ((S.single r ρ).2 B par norm))
    ((part.2.and (S.satake r B ρ par).1).mono fun v e => ((S.satake r B ρ par).2 v _ e.2 (hz v)).trans e.1)⟩

theorem s_algebraic (W : AutomorphicFormDictionary) (G : GaloisRepDefinitionsComparison) (N : GeneralLinearForms.MainStatements₂.Result) (geometric : SatoTateMaximalCompact.Geometric) (isobaric : SatoTateMaximalCompact.Isobaric)
    (V : Variety.HasseWeilSerre) : St_algebraic := fun D _ k _ T S => by
  refine ⟨fun A alg => (unitaryPart W G (N.fields k) T alg).imp fun B ⟨a, b, c⟩ => ⟨a, b, c, fun ℓ _ => ⟨SatoTateMaximalCompact.GeometricRepresentations₃.nonempty_ringEquiv ℓ, fun σ =>
    ⟨((isobaric k A alg).1 ℓ σ).imp fun ρ h => ⟨h.1, h.2.2.1⟩, fun _ _ _ => governs geometric S ((a B).2 rfl) b⟩⟩⟩, fun X f d var => ?_⟩
  obtain ⟨b, P, sys, h⟩ := V k X f d var
  obtain ⟨_, _, _, _, -, ⟨c₀⟩, -⟩ := h 0
  refine ⟨b, P, sys, ⟨c₀⟩, fun i => ?_⟩
  obtain ⟨A, _, _, _, L, -, gal⟩ := h i
  obtain ⟨B, a, norm, rank⟩ := unitaryPart W G (N.fields k) T L.system.algebraic
  have part := (a B).2 rfl
  obtain ⟨σ₀⟩ := (gal 2).1
  obtain ⟨R₀, coh⟩ := sys.cohomology 2 i
  exact ⟨B, ⟨part.1, (part.2.and sys.good).mono fun v e => by rw [e.1, (L.satake v e.2).2]⟩, norm, rank.trans ((gal 2).2 c₀ σ₀ R₀ coh).realises.compatible.rank,
    fun ρ ℓ _ c σ R par coh => governs geometric S part norm par ((gal ℓ).2 c σ R coh).geometric ((gal ℓ).2 c σ R coh).realises.satake⟩

end MainClauses.ArithmeticGeometry.Joint
