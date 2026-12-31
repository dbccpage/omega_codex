import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.Defs
import Gln.Functoriality.SmallRank.Assembly.CuspForms.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.Main
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Automorphy.PatchingRepresentations
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.RamifiedCharacter
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.PoleCounts
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.TransposeSemisimple
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.UnramifiedCMExtension
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.TensorProductBaseCase
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.ArchimedeanFactor
import Gln.Functoriality.SmallRank.AutomorphicForms.TowerBaseChange.NonunitaryBaseChange
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.UnitaryTwists
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.QuadraticDescent
section
noncomputable section
namespace RegularReciprocity
theorem uniq (B : Basic) : World.Uniq :=
  ⟨AutomorphicUniqueness.uniqG B RamanujanSelberg.dnF, AutomorphicUniqueness.uniqA B RamanujanSelberg.dnF CyclicBaseChange.Top.inn CyclicBaseChange.Top.inn.exp⟩
end RegularReciprocity
end
end
section
open scoped NumberField Classical
open NumberField
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
namespace RegularAlgebraicPatching
theorem twAbsL : TwAbsF := fun k _ N Pi v y hN s => ⟨AutomorphicTensorProduct.Sl.sph_abs y s, AutomorphicTensorProduct.sat_twAbs CyclicBaseChange.Top.inn hN y s (AutomorphicTensorProduct.Sl.sph_abs y s)⟩
theorem underCc : UnderCc := fun k _ _ c hc P w e => UnitarySimilitudeShimura.SemisimpleMatrixFamilies.under_c hc e
theorem twistRegularAlgebraic_holds : TwistRegularAlgebraic := by
  intro k _ N Pi e hN h
  have W : AutomorphicRepresentationsGL.T.WtOps := AutomorphicRepresentationsGL.GaloisRepresentationBasics.wtOps (TotallyRealFunctoriality.CentralCharacterParameters.bas LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal)
  rw [(W k N (Pi.twAbs ((e : ℂ) / 2))).2.2.2.1]
  intro τ
  have ie : (Pi.twAbs ((e : ℂ) / 2)).inf τ = (Pi.inf τ).map (· + (e : ℂ) / 2) := by
    rw [((W k N (Pi.twAbs _)).1 τ).1, ((W k N Pi).1 τ).2.2.2.2.1, ((W k N Pi).1 τ).1, AutomorphicRepresentationsGL.pz, AutomorphicRepresentationsGL.pz, Multiset.map_map,
      Multiset.map_map]
    refine Multiset.map_congr rfl fun a _ => ?_
    simp only [Function.comp_apply]
    ring
  obtain ⟨hnd, hz⟩ := h τ
  let g : ℂ → ℤ := fun z => if hh : ∃ m : ℤ, z + (e : ℂ) / 2 = m + ((N : ℂ) - 1) / 2 then hh.choose else 0
  have hg : ∀ z ∈ Pi.inf τ, z + (e : ℂ) / 2 = (g z : ℂ) + ((N : ℂ) - 1) / 2 := fun z hz' => by
    simp only [g, dif_pos (hz z hz')]
    exact (hz z hz').choose_spec
  refine ⟨(Pi.inf τ).map g, hnd.map_on fun x hx y hy hxy => ?_, ?_⟩
  · have := (hg x hx).trans ((congrArg (fun m : ℤ => (m : ℂ) + ((N : ℂ) - 1) / 2) hxy).trans (hg y hy).symm)
    exact add_right_cancel this
  · rw [ie, Multiset.map_map]
    exact Multiset.map_congr rfl fun z hz' => hg z hz'
theorem conj_comm {k k' : DworkFamily.St.Fld} [NumberField k] [NumberField k'] [IsCMField k] [IsCMField k'] (h : k ≤ k') (x : k) :
    IsCMField.complexConj k' (AutomorphicRepresentationsGL.incl h x) = AutomorphicRepresentationsGL.incl h (IsCMField.complexConj k x) := by
  let φ : k' →+* ℂ := (Classical.arbitrary (NumberField.InfinitePlace k')).embedding
  apply φ.injective
  rw [IsCMField.complexEmbedding_complexConj]
  exact (IsCMField.complexEmbedding_complexConj k (φ.comp (AutomorphicRepresentationsGL.incl h)) x).symm
theorem conj_place_under_CM : ConjPlaceUnderCM := by
  intro k k' _ _ _ _ h w
  change AutomorphicTensorProduct.und h (AutomorphyLiftingStatement.conjPlace _ w) = AutomorphyLiftingStatement.conjPlace _ (AutomorphicTensorProduct.und h w)
  rw [← UnitarySimilitudeShimura.ImaginaryQuadraticFields₂.cv_eq_cPl_apply, ← UnitarySimilitudeShimura.ImaginaryQuadraticFields₂.cv_eq_cPl_apply]
  show AutomorphicTensorProduct.below (AutomorphicRepresentationsGL.incl h) (AutomorphicTensorProduct.below _ w) = AutomorphicTensorProduct.below _ (AutomorphicTensorProduct.below (AutomorphicRepresentationsGL.incl h) w)
  rw [← AutomorphicTensorProduct.below_comp, ← AutomorphicTensorProduct.below_comp]
  congr 1
  exact RingHom.ext fun x => conj_comm h x
theorem conjPlaceUnderTotallyReal_holds : ConjPlaceUnderTotallyReal := by
  intro k k' _ _ _ _ h w
  change AutomorphicTensorProduct.und h (AutomorphyLiftingStatement.conjPlace _ w) = AutomorphicTensorProduct.und h w
  rw [← UnitarySimilitudeShimura.ImaginaryQuadraticFields₂.cv_eq_cPl_apply]
  exact SolubleTowers.Tc.placeBelow_conjPlace₂ h inferInstance w
theorem regularAlgebraic_twAbs_of_inf_eq {k k' : DworkFamily.St.Fld} [NumberField k] [NumberField k'] (h : k ≤ k') {N : ℕ} {U : AutomorphicRepresentationsGL.Cusp k (Fin N)}
    {τ : AutomorphicRepresentationsGL.Cusp k' (Fin N)} (y : ℂ) (hi : ∀ φ : k' →+* ℂ, τ.inf φ = U.inf (φ.comp (AutomorphicRepresentationsGL.incl h))) (hra : (U.twAbs y).IsRegularAlgebraic) :
    (τ.twAbs y).IsRegularAlgebraic := by
  have W : AutomorphicRepresentationsGL.T.WtOps := AutomorphicRepresentationsGL.GaloisRepresentationBasics.wtOps (TotallyRealFunctoriality.CentralCharacterParameters.bas LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal)
  have ie : ∀ {K : Type} [Field K] [NumberField K] (X : AutomorphicRepresentationsGL.Cusp K (Fin N)) (φ : K →+* ℂ),
      (X.twAbs y).inf φ = (X.inf φ).map (· + y) := fun {K} _ _ X φ => by
    rw [((W K N (X.twAbs _)).1 φ).1, ((W K N X).1 φ).2.2.2.2.1, ((W K N X).1 φ).1, AutomorphicRepresentationsGL.pz, AutomorphicRepresentationsGL.pz, Multiset.map_map,
      Multiset.map_map]
    refine Multiset.map_congr rfl fun a _ => ?_
    simp only [Function.comp_apply]
    ring
  rw [(W k N _).2.2.2.1] at hra
  rw [(W k' N _).2.2.2.1]
  intro φ
  obtain ⟨M, hM, e⟩ := hra (φ.comp (AutomorphicRepresentationsGL.incl h))
  exact ⟨M, hM, by rw [ie, hi, ← ie, e]⟩
theorem sph_of_sph_twAbs {k : DworkFamily.St.Fld} [NumberField k] {N : ℕ} {U : AutomorphicRepresentationsGL.Cusp k (Fin N)} (y : ℂ) {v : AdelicSymplecticBasics.Pl k}
    (h : ((U.twAbs y).loc v).Sph) : (U.loc v).Sph := by
  have := AutomorphicTensorProduct.Sl.sph_abs (-y) h
  rwa [AutomorphicRepresentationsGL.twAbs_add, add_neg_cancel, AutomorphicRepresentationsGL.twAbs_zero] at this
theorem sat_end {k k' : DworkFamily.St.Fld} [NumberField k] [NumberField k'] {N : ℕ} (hN : 0 < N) {U : AutomorphicRepresentationsGL.Cusp k (Fin N)}
    {τ : AutomorphicRepresentationsGL.Cusp k' (Fin N)} (y : ℂ) {w : AdelicSymplecticBasics.Pl k'} {u : AdelicSymplecticBasics.Pl k} {f : ℕ} (hτ : (τ.loc w).Sph) (hU : (U.loc u).Sph)
    (hs : AutomorphicTensorProduct.sat (τ.loc w) = (AutomorphicTensorProduct.sat (U.loc u)).map (· ^ f)) (hf : f = 1) (hq : SymplecticTransfer.qv w = SymplecticTransfer.qv u) :
    AutomorphicTensorProduct.sat ((τ.twAbs y).loc w) = AutomorphicTensorProduct.sat ((U.twAbs y).loc u) := by
  rw [AutomorphicTensorProduct.sat_twAbs CyclicBaseChange.Top.inn hN y hτ (AutomorphicTensorProduct.Sl.sph_abs y hτ), AutomorphicTensorProduct.sat_twAbs CyclicBaseChange.Top.inn hN y hU (AutomorphicTensorProduct.Sl.sph_abs y hU), hs, hf, hq]
  simp
theorem quadratic_baseChange_regular : RegularAlgebraicRamifiedBaseChange := by
  intro k k' _ _ tk ck s σ η C N P hN hRA ⟨v, hs, x, hx, hne⟩
  obtain ⟨y, U, un, rfl⟩ := BaseChangeAndInduction.CuspFormLocalComponents₂.exists_unitary_twAbs P hN
  have hsU := sph_of_sph_twAbs (y : ℂ) hs
  have I : AutomorphicTensorProduct.In := CyclicBaseChange.Top.inn
  have O : TotallyRealFunctoriality.Open := CyclicBaseChange.T.op
  have uA : AutomorphicTensorProduct.Unit {AutomorphicTensorProduct.cf U hN} := UnitarySimilitudeShimura.SupercuspidalBaseChange.unit_one hN un
  obtain ⟨A', uA', W⟩ := O.bcW k k' C.le (Or.inr tk) (Or.inr ck) {AutomorphicTensorProduct.cf U hN} uA
  have hip := (((I.p1 k k' 2 s σ η C Nat.prime_two {AutomorphicTensorProduct.cf U hN} {AutomorphicTensorProduct.cf U hN} A' A' uA uA uA' uA').1 W).2.2.1 W)
  rw [UnitaryTraceFormula.RamifiedTwistIsobaric.multiplicityPairing_orb (UnitaryTraceFormula.RamifiedTwistIsobaric.tw_ne I.glob hN hsU (UnitaryTraceFormula.RamifiedTwistIsobaric.localCharacter_ne_unramified hx hne)) η (Multiset.map_singleton _ _)] at hip
  obtain ⟨a, rfl⟩ := UnitaryTraceFormula.RamifiedTwistIsobaric.exists_eq_singleton_of_innerProduct_eq_one hip
  have hr : a.rk = N := (UnitaryTraceFormula.RamifiedTwistIsobaric.rank_sing a).symm.trans
    ((((I.wops k k' C.le {AutomorphicTensorProduct.cf U hN} {AutomorphicTensorProduct.cf U hN} {a} {a}).2 W).2.1).trans (UnitarySimilitudeShimura.SupercuspidalBaseChange.rank_one U hN))
  obtain ⟨⟨m, τ⟩, p⟩ := a
  obtain rfl : m = N := hr
  have un' : τ.Unitary := uA' _ (Multiset.mem_singleton_self _)
  have W' : AutomorphicTensorProduct.WBC C.le {AutomorphicTensorProduct.cf U hN} {AutomorphicTensorProduct.cf τ hN} := W
  have hi : ∀ φ : k' →+* ℂ, τ.inf φ = U.inf (φ.comp (AutomorphicRepresentationsGL.incl C.le)) := fun φ => by
    have e := I.arch.2 k k' 2 s σ η C Nat.prime_two inferInstance _ _ (UnitarySimilitudeShimura.SupercuspidalBaseChange.unit_one hN un) (UnitarySimilitudeShimura.SupercuspidalBaseChange.unit_one hN un') W' φ
    simp only [BaseChangeAndInduction.pE, Multiset.singleton_bind] at e
    rw [(I.arch.1 k' _ τ τ hN un' un').2.2 φ, e, ← (I.arch.1 k _ U U hN un un).2.2]
  refine ⟨τ.twAbs y, regularAlgebraic_twAbs_of_inf_eq C.le (y : ℂ) hi hRA, fun w sw => ?_⟩
  have sU := sph_of_sph_twAbs (y : ℂ) sw
  have X := ((O.op4.op3.X2' k k' C.le (Or.inr tk) (Or.inr ck) {AutomorphicTensorProduct.cf U hN} {AutomorphicTensorProduct.cf τ hN} uA
    (UnitarySimilitudeShimura.SupercuspidalBaseChange.unit_one hN un')).1 W')
  have hy : LocalLanglandsCorrespondence.CharacterInduction.Hy := ⟨O.op4.op3.supercuspidalCorrespondenceExists_holds, I, LocalLanglandsCorrespondence.galA, CMBaseChange.galB_holds⟩
  have B := CMBaseChange.baseChange_spherical_satake_pow hy uA (AutomorphicTensorProduct.mem_placesOver₅.2 rfl)
    (TotallyRealModularity.QuadraticExtensionCharacter.bcw O.op4.op3.supercuspidalCorrespondenceExists_holds O.op4.op3.recT X (AutomorphicTensorProduct.mem_placesOver₅.2 rfl)) (fun π m => by
      rw [Multiset.mem_singleton.1 m]; exact sU)
  have hτ : (τ.loc w).Sph := B.1 _ (Multiset.mem_singleton_self _)
  have hsat : AutomorphicTensorProduct.sat (τ.loc w) = (AutomorphicTensorProduct.sat (U.loc (AutomorphicTensorProduct.und C.le w))).map (· ^ AutomorphicTensorProduct.fd C.le w) := by simpa [AutomorphicTensorProduct.satI] using B.2
  exact ⟨AutomorphicTensorProduct.Sl.sph_abs _ hτ, fun hf hq => sat_end hN (y : ℂ) hτ sU hsat hf hq⟩
theorem totallyReal_baseChange_regular : RegularAlgebraicBaseChangeToCM := by
  intro k k' _ _ tk ck s σ η C N P hN hRA ⟨v, hs, x, hx, hne⟩
  obtain ⟨y, U, un, rfl⟩ := BaseChangeAndInduction.CuspFormLocalComponents₂.exists_unitary_twAbs P hN
  have hsU := sph_of_sph_twAbs (y : ℂ) hs
  have I : AutomorphicTensorProduct.In := CyclicBaseChange.Top.inn
  have O : TotallyRealFunctoriality.Open := CyclicBaseChange.T.op
  have uA : AutomorphicTensorProduct.Unit {AutomorphicTensorProduct.cf U hN} := UnitarySimilitudeShimura.SupercuspidalBaseChange.unit_one hN un
  obtain ⟨A', uA', W⟩ := O.bcW k k' C.le (Or.inl tk) (Or.inr ck) {AutomorphicTensorProduct.cf U hN} uA
  have hip := (((I.p1 k k' 2 s σ η C Nat.prime_two {AutomorphicTensorProduct.cf U hN} {AutomorphicTensorProduct.cf U hN} A' A' uA uA uA' uA').1 W).2.2.1 W)
  rw [UnitaryTraceFormula.RamifiedTwistIsobaric.multiplicityPairing_orb (UnitaryTraceFormula.RamifiedTwistIsobaric.tw_ne I.glob hN hsU (UnitaryTraceFormula.RamifiedTwistIsobaric.localCharacter_ne_unramified hx hne)) η (Multiset.map_singleton _ _)] at hip
  obtain ⟨a, rfl⟩ := UnitaryTraceFormula.RamifiedTwistIsobaric.exists_eq_singleton_of_innerProduct_eq_one hip
  have hr : a.rk = N := (UnitaryTraceFormula.RamifiedTwistIsobaric.rank_sing a).symm.trans
    ((((I.wops k k' C.le {AutomorphicTensorProduct.cf U hN} {AutomorphicTensorProduct.cf U hN} {a} {a}).2 W).2.1).trans (UnitarySimilitudeShimura.SupercuspidalBaseChange.rank_one U hN))
  obtain ⟨⟨m, τ⟩, p⟩ := a
  obtain rfl : m = N := hr
  have un' : τ.Unitary := uA' _ (Multiset.mem_singleton_self _)
  have W' : AutomorphicTensorProduct.WBC C.le {AutomorphicTensorProduct.cf U hN} {AutomorphicTensorProduct.cf τ hN} := W
  have hi : ∀ φ : k' →+* ℂ, τ.inf φ = U.inf (φ.comp (AutomorphicRepresentationsGL.incl C.le)) := fun φ => by
    have rv := IsTotallyReal.isReal (K := k) (InfinitePlace.mk (φ.comp (AutomorphicRepresentationsGL.incl C.le)))
    have cw : (InfinitePlace.mk φ).IsComplex := IsTotallyComplex.isComplex _
    have nr : ¬ (InfinitePlace.mk φ).IsReal := InfinitePlace.not_isReal_iff_isComplex.2 cw
    have e := (CyclicBaseChange.T.reRes k k' C.le {AutomorphicTensorProduct.cf U hN} {AutomorphicTensorProduct.cf τ hN} (.inr inferInstance) (UnitarySimilitudeShimura.SupercuspidalBaseChange.unit_one hN un)
      (UnitarySimilitudeShimura.SupercuspidalBaseChange.unit_one hN un') W').2 ⟨_, rv⟩ ⟨_, cw⟩ (InfinitePlace.comap_mk _ _)
    simp only [TotallyRealFunctoriality.coI, TotallyRealFunctoriality.realParameterOfSum, Multiset.singleton_bind] at e
    have e' : τ.parC ⟨_, cw⟩ = AutomorphicRepresentationsGL.restrictRealParameterToComplex (U.parR ⟨_, rv⟩) := e
    rw [AutomorphicRepresentationsGL.Cusp.inf, dif_neg nr, AutomorphicRepresentationsGL.Cusp.inf, dif_pos rv]
    split_ifs
    · rw [e']
    · rw [e', AutomorphicRepresentationsGL.ArchimedeanBaseChange.antiholomorphicExponents_restrict]
  refine ⟨τ.twAbs y, regularAlgebraic_twAbs_of_inf_eq C.le (y : ℂ) hi hRA, fun w sw => ?_⟩
  have sU := sph_of_sph_twAbs (y : ℂ) sw
  have X := ((O.op4.op3.X2' k k' C.le (Or.inl tk) (Or.inr ck) {AutomorphicTensorProduct.cf U hN} {AutomorphicTensorProduct.cf τ hN} uA
    (UnitarySimilitudeShimura.SupercuspidalBaseChange.unit_one hN un')).1 W')
  have hy : LocalLanglandsCorrespondence.CharacterInduction.Hy := ⟨O.op4.op3.supercuspidalCorrespondenceExists_holds, I, LocalLanglandsCorrespondence.galA, CMBaseChange.galB_holds⟩
  have B := CMBaseChange.baseChange_spherical_satake_pow hy uA (AutomorphicTensorProduct.mem_placesOver₅.2 rfl)
    (TotallyRealModularity.QuadraticExtensionCharacter.bcw O.op4.op3.supercuspidalCorrespondenceExists_holds O.op4.op3.recT X (AutomorphicTensorProduct.mem_placesOver₅.2 rfl)) (fun π m => by
      rw [Multiset.mem_singleton.1 m]; exact sU)
  have hτ : (τ.loc w).Sph := B.1 _ (Multiset.mem_singleton_self _)
  have hsat : AutomorphicTensorProduct.sat (τ.loc w) = (AutomorphicTensorProduct.sat (U.loc (AutomorphicTensorProduct.und C.le w))).map (· ^ AutomorphicTensorProduct.fd C.le w) := by simpa [AutomorphicTensorProduct.satI] using B.2
  exact ⟨AutomorphicTensorProduct.Sl.sph_abs _ hτ, fun hf hq => sat_end hN (y : ℂ) hτ sU hsat hf hq⟩
end RegularAlgebraicPatching
theorem galUp (B : Basic) : GalUp := fun hC => by
  obtain ⟨c, hc⟩ := RegularAlgebraicPatching.coreC hC
  have gW := RegularAlgebraicPatching.galoisMatchingCMSpherical_of_galGr UnitaryTraceFormula.patching_holds UnitaryTraceFormula.qF RegularAlgebraicPatching.quadratic_baseChange_regular UnitaryTraceFormula.pLC CyclicBaseChange.Top.inn.glob RegularAlgebraicPatching.conj_place_under_CM
    (RegularAlgebraicPatching.galGr_of_galoisRepExistsWithBound UnitaryTraceFormula.patching_holds UnitaryTraceFormula.qF RegularAlgebraicPatching.quadratic_baseChange_regular UnitaryTraceFormula.pLC CyclicBaseChange.Top.inn.glob RegularAlgebraicPatching.conj_place_under_CM hc)
  exact RegularAlgebraicPatching.galoisRepExistsConjUnramified_of_cm_totallyReal B w0_down RegularAlgebraicPatching.twAbsL RegularAlgebraicPatching.twistRegularAlgebraic_holds RegularAlgebraicPatching.underCc gW
    (RegularAlgebraicPatching.galWTr_of_galoisMatchingCMSpherical UnitaryTraceFormula.patching_holds UnitaryTraceFormula.qFT RegularAlgebraicPatching.totallyReal_baseChange_regular UnitaryTraceFormula.pLC CyclicBaseChange.Top.inn.glob RegularAlgebraicPatching.conjPlaceUnderTotallyReal_holds gW)
end RegularReciprocity
end
end
