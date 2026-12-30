import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.IwahoriEigenvectors
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.FrobeniusElements
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.HeckePolynomialLimits
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.Places
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.Basic
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.ArchimedeanParameters
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.UniformiserEmbeddings
section
open scoped NumberField Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.AuxiliarySplitPlace
variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem exists_weight_of_cohomological (I : SpectralInputs) {a : (k →+* ℂ) → Fin (n + 1) → ℤ} {P : Cusp k (Fin (n + 1))} (h : Coh a P) :
    ∃ (l : AlgebraicWeight₂ (A0 k n)) (D : DefiniteUnitaryForms₂ l), l.a = a := by
  have ac := UnitarySimilitudeShimura.HeckePolynomialTransfer.weight_conjugate_eq_neg_rev h.2.1 h.2.2
  obtain ⟨l, hl⟩ := AttachedGaloisRepresentation.exists_algebraicWeight_of_antitone I (k := k) (n := n) (fun i j => a (AutomorphicRepresentationsGL.coE i) j) (fun i => (h.2.2 _).1)
  have la : l.a = a := AttachedGaloisRepresentation.a_eq l.cj ac fun i => congrFun hl i
  obtain ⟨-, q, qe, -⟩ := (AttachedGaloisRepresentation.i_fr I).1 k n
  obtain ⟨M, i, af, tr⟩ := AttachedGaloisRepresentation.definiteGroupStatement_holds I I.1 k (n + 1) (StandardMatrixAlgebra k (n + 1)) (A0 k n) q (Nat.succ_pos n) (fun _ _ => rfl) l
  exact ⟨l, ⟨q, qe, M, i, af, tr⟩, la⟩

theorem ex_split {E₀ : Fld} (hB : UnitarySimilitudeShimura.Base k E₀) {R : Set (Pl k)} (hR : R.Finite) : ∃ u, u ∉ R ∧ cP u ≠ u := by
  have h1 := HeckePolynomialLimits.dens hB hR (Gal k).one_mem
  by_contra hc
  push Not at hc
  have e : {g | ∃ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w) (φ : G), (w ∉ R ∧ UnitarySimilitudeShimura.SplitE E₀ w) ∧ IsFrob k v.P φ ∧ g = φ⁻¹} = ∅ := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨w, v, φ, ⟨a, b⟩, -, -⟩
    exact AttachedGaloisRepresentation.split_ne b (hc w a)
  rw [e, closure_empty] at h1
  exact h1

theorem conjugateSelfDual_of_attached_racsdc (hC : ConjugateSelfDualPolarisation) (hG : WeakGaloisRepresentationsOfCuspForms) {E₀ : Fld} (hB : UnitarySimilitudeShimura.Base k E₀) (ι : Ql p ≃+* ℂ) {N : ℕ} (hN : 0 < N)
    {P : Cusp k (Fin N)} (hP : P.IsRegularAlgebraicConjSelfDual) {r : Rep N (Ol p)} (hr : IsAttachedAlmostEverywhere ι P r) : UnitarySimilitudeShimura.IsConjugateSelfDual k r := by
  obtain ⟨r0, h1, h2, h3, h4⟩ := hG k p ι N P hN hP
  have hs := (hC k p ι N P r hN hP).1
  have fR := ((eventually_cofinite.1 hr.2.2).union (AttachedGaloisRepresentation.finite_placesOver₄ (k := k) (p := p))).union (eventually_cofinite.1 hs)
  have iso : Iso (Gal k) (gen r) (gen r0) := UnitarySimilitudeShimura.E.eIso k E₀ N p ι r r0 hB hr.1 h1 hr.2.1 h2
    ⟨fR.toFinset, fun w hw _ v _ => by
      simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hw
      exact ⟨_, hw.1.1 v, h4 w v hw.1.2 hw.2⟩⟩
  exact (hC k p ι N P r hN hP).2 hr.1 hr.2.1 fun w v hw hsp => HeckePolynomialLimits.frob_iso ι iso (h4 w v hw hsp)
end NonPolarizableAndCovers.AuxiliarySplitPlace
end
end
section
open scoped NumberField Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.DescentConstituent

theorem cuspFormPointExists_of_descent (I : SpectralInputs) (hD : Down) (hC : ConjugateSelfDualPolarisation) (hG : WeakGaloisRepresentationsOfCuspForms) (hI : IwahoriRefinements) : CuspFormPointExists := by
  intro k _ _ p _ ι n P a r T hF hP sP hr hT
  obtain ⟨l, D, la⟩ := AuxiliarySplitPlace.exists_weight_of_cohomological I hP
  have hP' : Coh l.a P := la ▸ hP
  obtain ⟨Y, y1, y2, y3⟩ := hD k n hF.bs l D P hP' sP
  obtain ⟨E₀, hBl⟩ := hF.bl
  have rc : P.IsRegularAlgebraicConjSelfDual := ⟨⟨_, hP.2.2⟩, hP.2.1⟩
  have conjSelfDual₂ := AuxiliarySplitPlace.conjugateSelfDual_of_attached_racsdc hC hG hBl.1 ι (Nat.succ_pos n) rc hr
  have hs := (hC k p ι (n + 1) P r (Nat.succ_pos n) rc).1
  have cc : ∀ x : Pl k, cP (cP x) = x := AutomorphyLiftingStatement.cPl_cPl
  set B : Set (Pl k) := ovP k p ∪ {w | ¬ (P.loc w).Sph} with hBd
  have fB : B.Finite := (AttachedGaloisRepresentation.finite_placesOver₄ (k := k) (p := p)).union (eventually_cofinite.1 hs)
  have fA : (B ∪ (fun x => cP x) '' B).Finite := fB.union (fB.image _)
  obtain ⟨u, uA, uc⟩ := AuxiliarySplitPlace.ex_split hBl.1 fA
  let S : Finset (Pl k) := fA.toFinset ∪ {u, cP u}
  have mS : ∀ x, x ∈ S ↔ (x ∈ B ∨ x ∈ (fun x => cP x) '' B) ∨ x = u ∨ x = cP u := fun x => by
    simp only [S, Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_union, Finset.mem_insert, Finset.mem_singleton]
  have uo : u ∉ ovP k p := fun h => uA (.inl (.inl h))
  have cuo : cP u ∉ ovP k p := fun h => uo (cc u ▸ AttachedGaloisRepresentation.conjPlace_mem_placesOver₆ h)
  have offS : ∀ w, w ∉ S → (P.loc w).Sph := fun w h => not_not.1 fun h' => h ((mS w).2 (.inl (.inl (.inr h'))))
  have pl : IwahoriPlaceSets p S T := {
    ov := fun w hw => ⟨hF.spl w hw, (mS w).2 (.inl (.inl (.inl hw)))⟩
    cl := fun w hw => by
      rcases (mS w).1 hw with (h | ⟨y, h, rfl⟩) | rfl | rfl
      · exact (mS _).2 (.inl (.inr ⟨w, h, rfl⟩))
      · exact (mS _).2 (.inl (.inl (by simp only [cc]; exact h)))
      · exact (mS _).2 (.inr (.inr rfl))
      · exact (mS _).2 (.inr (.inl (cc u)))
    iw := fun w hw => ⟨(hT w hw).1, (hT w hw).2.1⟩
    aux := ⟨u, (mS u).2 (.inr (.inl rfl)), uc, fun h => uo (hT u h).1, fun h => cuo (hT _ h).1⟩ }
  have ex : ∀ w ∈ T, ∃ α, HasIwahoriEigenvector (P.loc w) α := fun w hw =>
    (hI k w (n + 1) (P.loc w) (Nat.succ_pos n) (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good P w)).1 (hT w hw).2.2
  let α : Pl k → Fin (n + 1) → ℂ := fun w => if h : w ∈ T then (ex w h).choose else fun _ => 1
  have hα : ∀ w ∈ T, HasIwahoriEigenvector (P.loc w) (α w) := fun w hw => by
    simp only [α, dif_pos hw]
    exact (ex w hw).choose_spec
  refine ⟨l, D, S, Y, α, la, pl, y3, hα, ⟨⟨y1, y2, fun w hw hc => ⟨P.loc w, y3.2.2 w hc, offS w hw, rfl⟩,
    fun w hw => ⟨P.loc w, y3.2.2 w (hF.spl w (hT w hw).1), hα w hw⟩⟩,
    ⟨hr.1, hr.2.1, hr.2.2.mono fun w h _ => h⟩, conjSelfDual₂, hr.2.2.mono fun w h v => (h v).1⟩⟩
end NonPolarizableAndCovers.DescentConstituent
end
end
section
namespace NonPolarizableAndCovers

theorem conjugateSelfDualDescent_holds : NonPolarizableAndCovers.DWN := fun I hD hC hG hI => DescentConstituent.cuspFormPointExists_of_descent I hD hC hG hI

theorem geoBox_holds : NonPolarizableAndCovers.GeometricBoxImplication := fun hL hGl hT hD hG => GeometricWeightBox.geo_box hL hGl hT hD hG

end NonPolarizableAndCovers
end
