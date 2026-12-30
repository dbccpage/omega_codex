import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobalAtP.WeilRecurrence
import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriCompatibility.Statement
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.GenericElementForTuples
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
import Gln.Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.EmbeddingsKrasner
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.CharacterSums
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobalAtP.RegularGeometric
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobalAtP.CyclotomicRamification
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.SemisimpleCompatibility
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.ParameterCentre
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamClasses.OpenSubgroupCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UnramifiedQuotient
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.IsobaricMembers
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Automorphy.PatchingRepresentations
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.NegativeDegreeTraces
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.Comparison.Definitions
import Gln.Reciprocity.RegularWeight.Statements.EndStatements.GaloisDefinitions
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Automorphy.AttachedRepresentations
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.SatakeParameters
import Gln.Reciprocity.RegularWeight.Assembly.Reciprocity.TotallyRealCharacters
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.NewtonHodge.OneFactor
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CongruenceRelation.CentralCharacters
import Gln.Reciprocity.RegularWeight.AutomorphicForms.AutomorphyLifting.HodgeTateWeightComparison
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CharacterPeriods.GaloisFrobeniusEquation
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.PrescribedInfinityComponent
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.RankOneForms
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.Basic
import Gln.Functoriality.SmallRank.Assembly.TensorProduct.CoreHypotheses
import Gln.Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.FiniteOrderTwist
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.UnramifiedCharacters
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.Parameters
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobalAtP.Main02
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableFamilies.PeriodMatrixLaws
section
open scoped NumberField Classical
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.SemisimpleCompatibilityAtP

theorem localGlobalSemisimpleAtP_of_weilDeligneLaws (hW : ∀ (p : ℕ) [Fact p.Prime], SemistableCompatibility.T.WeilDeligneLaws p) (iw : NonPolarizableAndCovers.X.SemistableRefinementFlag) (pf : PotentiallySemistableAtP) (fp : ExistsCMFieldInverseFrobenius) (bp : BcP)
    (r1 : RankOneMemberCase) : RegularReciprocity.LocalGlobal₂.LocalGlobalSemisimpleAtP₂ :=
  localGlobalSemisimpleAtP₂_parts (fun p _ => PadicHodge.trans p) hW RegularReciprocity.WeilDeligneComparison₂.frobeniusDegreeResidue_holds WeilDeligneTheory.weil (fun _ _ _ _ h => LarsenPink.Ind.mem h)
    (fun k _ P _ => DworkFamily.G.BaseFieldRootsOfUnity.fin_res k P) (fun _ _ _ _ _ _ X h _ _ hw => SemistableCompatibility.WeilDeligneConjugationInvariance.isWeilDeligne_conj₂ X h hw) iw pf fp bp r1

end RegularReciprocity.SemisimpleCompatibilityAtP

end
end
section
open scoped NumberField Classical Pointwise
open NumberField
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
noncomputable section
namespace RegularReciprocity.RamifiedCyclicExtension
open RegularReciprocity.RestrictedParameterSupport (plK ptK)

theorem galOver_cyc (k : Fld) (n : ℕ) : GalOver k (k ⊔ AutomorphyLiftingStatement.cyc n) :=
  ⟨le_sup_left, fun g hg h hh => by
    obtain ⟨h1, h2⟩ := mem_Gal_sup.1 hh
    exact mem_Gal_sup.2 ⟨mul_mem (mul_mem hg h1) (inv_mem hg), cyc_norm g h2⟩⟩

theorem two_le {l : ℕ} (hl : l.Prime) (m : ℕ) : 2 * m ≤ l ^ (2 * m) * (l - 1) := by
  have h1 : 2 * m < l ^ (2 * m) := Nat.lt_pow_self hl.one_lt
  have h2 : 1 ≤ l - 1 := by have := hl.two_le; omega
  nlinarith

theorem mem_smul_l {l : ℕ} {P : Ideal Zb} (hl : (l : Zb) ∈ P) (h : G) : (l : Zb) ∈ h • P := by
  have := Ideal.smul_mem_pointwise_smul h (l : Zb) P hl
  have e : h • (l : Zb) = (l : Zb) := map_natCast (MulSemiringAction.toRingHom G Zb h) l
  rw [e] at this
  exact this

theorem fldP_of (fu : RestrictedParameterSupport.FrobUp) (fc : AutomorphyLifting.TrivialMonodromyCompatibility.ExistsCMFieldWithFrobenius) (fa : TotallyRealModularity.TotallyRealFieldWithFrobeniusPower) (qf : UnitaryTraceFormula.QuadraticStepExistence) (cs : RestrictedParameterSupport.CmSup)
    (hL : UnitaryTraceFormula.PlaceSplittingProperties) (uf : AutomorphyLifting.TrivialMonodromyCompatibility.TrivialMonodromyPotentiallyUnramified) (uc : RestrictedParameterSupport.UnramifiedSupportConjugate) (dr : DegRel) (rc : RamCyc) : SemisimpleCompatibilityAtP.ExistsCMFieldInverseFrobenius := by
  intro l m _ π P hP j hm hk hj g hg hd
  obtain ⟨_, tk⟩ := hk
  have hl : (l : Zb) ∈ P := ind_mem hj
  have hgi : g⁻¹ ∈ (π.pt P hP).W := inv_mem hg
  have hdeg : deg π.k P g⁻¹ = -deg π.k P g := deg_inv hg
  set d : ℕ := (deg π.k P g⁻¹).toNat with hd0
  have hdi : deg (π.pt P hP).k (π.pt P hP).P g⁻¹ = (d : ℤ) := by
    show deg π.k P g⁻¹ = _
    omega
  have dpos : 0 < d := by omega
  obtain ⟨gk, gc, -⟩ := TotallyRealModularity.TateModuleCompatibility.pos_deg hgi hdi
  obtain ⟨N1, f1, g1, h1⟩ := uf (π.pt P hP) (SymmetricPowerDeduction.Loc.sup (π.normalizedTwistParameter P hP)) (RestrictedParameterSupport.noMonodromy_cuspidalSupport _)
  obtain ⟨c0, hc0⟩ := ComplexConjugationOnCM.exists_isComplexConjugation
  have hm0 : (c0 • P).IsMaximal := AutomorphicRepresentationsGL.max_smul c0 hP
  obtain ⟨N2, f2, g2, h2⟩ := uf (π.pt (c0 • P) hm0) (SymmetricPowerDeduction.Loc.sup (π.normalizedTwistParameter (c0 • P) hm0)) (RestrictedParameterSupport.noMonodromy_cuspidalSupport _)
  obtain ⟨N2', f2', g2', e2'⟩ := ComplexConjugationOnCM.conjFld tk hc0 f2 g2
  have : NeZero (l ^ (2 * m + 1)) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  have := π.fd
  have gN : GalOver π.k ((N1 ⊔ N2' ⊔ (π.k ⊔ AutomorphyLiftingStatement.cyc (l ^ (2 * m + 1))) : Fld)) :=
    EllipticTateModule.SolubleExtensionBadPlaces.galOver_sup (EllipticTateModule.SolubleExtensionBadPlaces.galOver_sup g1 g2') (galOver_cyc _ _)
  have fN : FiniteDimensional ℚ ((N1 ⊔ N2' ⊔ (π.k ⊔ AutomorphyLiftingStatement.cyc (l ^ (2 * m + 1))) : Fld)) := by infer_instance
  have st : ExistsCMFieldFrobeniusStep π.k P g⁻¹ ((N1 ⊔ N2' ⊔ (π.k ⊔ AutomorphyLiftingStatement.cyc (l ^ (2 * m + 1))) : Fld)) := by
    rcases tk with tr | cm
    · exact step_tr fu fa qf cs Fact.out π.k hP hl gk gc fN gN dpos
    · exact step_cm fu fc qf Fact.out π.k hP hl gk gc fN gN dpos
  obtain ⟨K, nK, cK, E, hkK, frK, iK, iq, hEK, hD⟩ := st
  have trK : St.IsTotallyRealOrCM K := Or.inr cK
  have iC : Ine P ⊓ Gal K ≤ Gal (AutomorphyLiftingStatement.cyc (l ^ (2 * m + 1))) := fun s hs =>
    (ComplexConjugationOnCM.mem_sup' (ComplexConjugationOnCM.mem_sup' (iK hs)).2).2
  have i12 : ∀ {s : G}, s ∈ Ine P ⊓ Gal K → s ∈ Gal (N1 ⊔ N2') := fun hs => (ComplexConjugationOnCM.mem_sup' (iK hs)).1
  have u1 : SymmetricPowerDeduction.Loc.Unr (SymmetricPowerDeduction.Loc.sup (AutomorphicRepresentationsGL.resP (π.pt P hP) (ptK K P hP) 1 (π.normalizedTwistParameter P hP))) := by
    rw [RestrictedParameterSupport.cuspidalSupport_resP]
    exact h1 (ptK K P hP) rfl hkK fun s hs => (ComplexConjugationOnCM.mem_sup' (i12 hs)).1
  have u0 : SymmetricPowerDeduction.Loc.Unr (SymmetricPowerDeduction.Loc.sup (AutomorphicRepresentationsGL.resP (π.pt (c0 • P) hm0) (ptK K (c0 • P) hm0) 1 (π.normalizedTwistParameter (c0 • P) hm0))) := by
    rw [RestrictedParameterSupport.cuspidalSupport_resP]
    refine h2 (ptK K (c0 • P) hm0) rfl hkK ?_
    rintro s ⟨hs1, hs2⟩
    have a1 : c0⁻¹ * s * c0 ∈ Ine P := DworkFamily.R.Z.conj_mem_inertia_of_mem_smul hs1
    have a2 : c0⁻¹ * s * c0 ∈ Gal K := (ComplexConjugationOnCM.conj_gal (ComplexConjugationOnCM.cc_stab trK hc0) hs2).1
    have a3 := (ComplexConjugationOnCM.mem_sup' (i12 ⟨a1, a2⟩)).2
    have a4 := (e2' _).1 a3
    simpa [mul_assoc] using a4
  refine ⟨K, nK, cK, hkK, frK, ?_, ?_, ?_, u1, fun c hc hmc => ?_⟩
  · show algebraMap (𝓞 K) Zb (l : 𝓞 K) ∈ P
    rw [map_natCast]
    exact hl
  · exact (hL.2.1 K E (plK K P hP) ⟨P, hP, rfl⟩ iq hEK).2 ((hL.2.1 K E (plK K P hP) ⟨P, hP, rfl⟩ iq hEK).1 hD)
  · rintro Q hQ ⟨h, hh, rfl⟩
    exact (two_le Fact.out m).trans (deg_big dr rc (2 * m) hQ (mem_smul_l hl h) (inertia_smul_le_cyclotomic hh iC))
  · have hh : c * c0⁻¹ ∈ Gal K := mem_Gal.2 fun x hx => by
      set y : K := IsCMField.complexConj K ⟨x, hx⟩
      have e0 : c0 (y : Qb) = x := by
        rw [ComplexConjugationOnCM.cc_cm hc0, NumberField.IsCMField.complexConj_apply_apply]
      have e1 : c (y : Qb) = x := by
        rw [ComplexConjugationOnCM.cc_cm hc, NumberField.IsCMField.complexConj_apply_apply]
      have e2 : c0⁻¹ x = (y : Qb) := by
        rw [← e0]; simp
      simp only [AlgEquiv.mul_apply, e2, e1]
    have hm' : ((c * c0⁻¹) • (c0 • P)).IsMaximal := AutomorphicRepresentationsGL.max_smul _ hm0
    have key := uc m π (c0 • P) hm0 K hkK (c * c0⁻¹) hh hm' u0
    have e : (c * c0⁻¹) • (c0 • P) = c • P := by
      rw [mul_smul, inv_smul_smul]
    have tr : ∀ (Q : Ideal Zb) (hQ : Q.IsMaximal), Q = c • P →
        SymmetricPowerDeduction.Loc.Unr (SymmetricPowerDeduction.Loc.sup (AutomorphicRepresentationsGL.resP (π.pt Q hQ) (ptK K Q hQ) 1 (π.normalizedTwistParameter Q hQ))) →
        SymmetricPowerDeduction.Loc.Unr (SymmetricPowerDeduction.Loc.sup (AutomorphicRepresentationsGL.resP (π.pt (c • P) hmc) (ptK K (c • P) hmc) 1 (π.normalizedTwistParameter (c • P) hmc))) := by
      rintro Q hQ rfl h
      exact h
    exact tr _ hm' e key

end RegularReciprocity.RamifiedCyclicExtension
end
end
section
open scoped NumberField Classical
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
noncomputable section
namespace RegularReciprocity.RamifiedCyclicExtension

theorem degRel : DegRel := degRel_of fun _ _ _ hQ hl => LocalLiftingRing.B.exists_j hQ hl

theorem fldP : SemisimpleCompatibilityAtP.ExistsCMFieldInverseFrobenius :=
  fldP_of (fun _ _ _ _ _ _ le hP h hφ => TotallyRealAndCMFunctoriality.CharacterBounds.frob_up WeilDeligneTheory.weil le hP h hφ) AutomorphyLifting.TrivialMonodromyCompatibility.existsCMFieldWithFrobenius_holds TotallyRealModularity.totallyRealFieldWithFrobeniusPower_holds UnitaryTraceFormula.qF
    (fun _ _ hF hE => AutomorphyLiftingStatement.isCMField_sup_of_totallyReal_imaginaryQuadratic hF hE) UnitaryTraceFormula.pLC AutomorphyLifting.TrivialMonodromyCompatibility.trivialMonodromyPotentiallyUnramified_holds
    (RegularReciprocity.RestrictedParameterSupport.unramifiedSupportConjugate_of WeilDeligneTheory.weil (RegularReciprocity.RestrictedParameterSupport.parSmul_of (LocalCoefficients.recs LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal)
      fun _ π v z => AutomorphicRepresentationsGL.Lc.good_tw (x := WeilDeligneTheory.ptV π.k v) (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good π.π v) z) (RegularReciprocity.RestrictedParameterSupport.resComp_of WeilDeligneTheory.weil))
    degRel (ramCyc_of (fun k _ P _ => PhiModuleTheory.X.LocalInertiaSubgroup.ram_idx k P) degRel)

theorem potentiallySemistableAtP_of_potSemistable (ps : St.GaloisRepPotSemistable) : SemisimpleCompatibilityAtP.PotentiallySemistableAtP :=
  potentiallySemistableAtP_of_galoisRepPotSemistable RegularReciprocity.BaseChangeMemberGaloisRep.exUnit RegularReciprocity.BaseChangeMemberGaloisRep.infTw RegularReciprocity.BaseChangeMemberGaloisRep.unitaryTwistExponentHalfIntegral_holds RegularReciprocity.w0Laws.bas RegularReciprocity.w0Laws.up
    (fun _ _ _ _ h => PadicHodge.Ind.max h) ps

end RegularReciprocity.RamifiedCyclicExtension

end
end
section
open scoped NumberField Classical Pointwise
open NumberField CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.IwahoriTwistBaseChange
open RegularReciprocity.RestrictedParameterSupport (plK ptK)
open RegularReciprocity.SemisimpleCompatibilityAtP (IwahoriMemberHypotheses AlgebraicCharacterHypotheses)

def IwahoriEigenvalueDetTwist : Prop := ∀ (K : Fld) [NumberField K] (N : ℕ) (U : AutomorphicRepresentationsGL.Cusp K (Fin N)) (x : ℝ) (u : Pl K) (α : Fin N → ℂ), 0 < N →
  NonPolarizableAndCovers.HasIwahoriEigenvector ((U.twAbs (x : ℂ)).loc u) α → NonPolarizableAndCovers.HasIwahoriEigenvector (U.loc u) (fun k => (SymplecticTransfer.qv u : ℂ) ^ (x : ℂ) * α k)

def BlkIso : Prop := ∀ (l : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (m : ℕ) (r : Rep m (Ol l)) (I : Type) [Fintype I]
  (N : I → ℕ) (ρ : ∀ i, DworkFamily.St.Rep l (N i)), IsRep (Gal K) r → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen r) →
  (∀ i, DworkFamily.St.IsRep K (ρ i) ∧ St.IsSemisimpleOver K (ρ i)) → (∀ g ∈ Gal K, (gen r g).val.charpoly = ∏ i, (ρ i g).val.charpoly) →
  ∃ (e : Fin m ≃ Σ i, Fin (N i)) (X : GL (Fin m) (Ql l)), ∀ h ∈ Gal K,
    X.val * (gen r h).val * X⁻¹.val = Matrix.reindex e.symm e.symm (Matrix.blockDiagonal' fun i => (ρ i h).val)

theorem residue_card_pos {K : Fld} [NumberField K] (u : Pl K) : 0 < SymplecticTransfer.qv u := by
  unfold SymplecticTransfer.qv
  exact Nat.cast_pos.2 (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 u.ne_bot))

theorem pw {q : ℝ} (hq : 0 < q) (N : ℕ) (x : ℝ) (m : ℤ) (hx : (x : ℂ) = (m : ℂ) / 2) (a : ℂ) :
    ((Real.sqrt q : ℝ) : ℂ) ^ ((N : ℤ) - 1 - m) * ((q : ℂ) ^ (x : ℂ) * a) = (q : ℂ) ^ (((N : ℂ) - 1) / 2) * a := by
  have h1 : (q : ℂ) ^ (((N : ℂ) - 1) / 2) = ((Real.sqrt q : ℝ) : ℂ) ^ ((N : ℤ) - 1) := by
    rw [← RegularAlgebraicPatching.cpow_half_int_eq_sqrt_zpow hq]; push_cast; ring_nf
  have h0 : ((Real.sqrt q : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hq).ne'
  rw [hx, RegularAlgebraicPatching.cpow_half_int_eq_sqrt_zpow hq, h1, ← mul_assoc, ← zpow_add₀ h0]
  ring_nf

theorem mem_or {l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {K : Fld} [NumberField K] [IsCMField K] {u : Pl K}
    {v : UnitarySimilitudeShimura.Over K u} {n : ℕ} {ρ : DworkFamily.St.Rep l n} {β : Fin n → Ql l}
    (h : ∃ (f : AutomorphicRepresentationsGL.Cusp K (Fin n)) (hn : 0 < n) (hu : f.Unitary) (w : ℤ) (a a' : Fin n → ℂ),
      World.Alg (W := W0) {RegularReciprocity.ofUnitaryCuspForm f hn hu} w ∧ World.Reg (W := W0) {RegularReciprocity.ofUnitaryCuspForm f hn hu} ∧ DworkFamily.St.IsRep K ρ ∧ St.IsSemisimpleOver K ρ ∧
      St.IsUnramifiedAlmostEverywhere K ρ ∧ World.FrobeniusSatakeMatch (W := W0) ι {RegularReciprocity.ofUnitaryCuspForm f hn hu} w ρ ∧ u ∈ UnitaryTraceFormula.ovP K l ∧ cP u ≠ u ∧ NonPolarizableAndCovers.HasIwahoriEigenvector (f.loc u) a ∧
      NonPolarizableAndCovers.HasIwahoriEigenvector (f.loc (cP u)) a' ∧ (∀ Q : Ideal Zb, Q.IsMaximal → (∃ g ∈ RegularReciprocity.GalP K, Q = g • v.P) → 2 * n ≤ PerfectRingCohomology.deg l K Q) ∧
      β = fun i => ι.symm ((Real.sqrt (SymplecticTransfer.qv u) : ℂ) ^ w * a i)) :
    IwahoriMemberHypotheses ι K u v n ρ β ∨ ∃ h1 : n = 1, AlgebraicCharacterHypotheses ι K u v (h1 ▸ ρ) (h1 ▸ β) := by
  obtain ⟨f, hn, hu, w, a, a', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  by_cases h2n : 2 ≤ n
  · exact Or.inl ⟨f, hn, hu, w, a, a', h2n, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  · right
    have e : n = 1 := by omega
    refine ⟨e, ?_⟩
    subst e
    exact ⟨f, hu, w, a, h1, h3, h5, h6, h7, h9, h12⟩

end RegularReciprocity.IwahoriTwistBaseChange
end
end
section
open scoped NumberField Classical Pointwise
open NumberField CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.IwahoriTwistBaseChange
open RegularReciprocity.RestrictedParameterSupport (plK ptK)

theorem bcP_of (bm : SatakeBaseChange.BaseChangeMembers) (cc : RegularReciprocity.RestrictedParameterSupport.ConjugationOnPlaceUnder) (ifx : RegularReciprocity.RestrictedParameterSupport.IwahoriFixedOfUnramified) (ef : RegularReciprocity.RestrictedParameterSupport.EvFix)
    (fa : RegularReciprocity.RestrictedParameterSupport.FrobAE) (cl : AutomorphicRepresentationsGL.T.Cliff) (hc : CharactersWithLocalConditions.Chebotarev) (ci : RegularReciprocity.RestrictedParameterSupport.IwahoriSphericalCharacter) (GM : W0.GaloisRepOfForms False)
    (hB : W0.CuspFormBasicLaws) (LA : DworkFamily.T.StableLatticeExists₅) (hE : BaseChangeMemberGaloisRep.ExUnit) (hI : BaseChangeMemberGaloisRep.InfTw) (hH : BaseChangeMemberGaloisRep.UnitaryTwistExponentHalfIntegral) (hT : RegularAlgebraicPatching.TwAbsF)
    (iw : IwahoriEigenvalueDetTwist) (bi : BlkIso) : RegularReciprocity.SemisimpleCompatibilityAtP.BcP := by
  intro l m _ ι π r P hP j K _ _ hkK g h hg hF hov hcu hdeg hu1 hu2
  obtain ⟨hm, hn, hra, a, hj⟩ := h
  have hK : St.IsTotallyRealOrCM K := Or.inr inferInstance
  obtain ⟨t, d, τ, hdm, hmem, hpar, hfr⟩ := bm l m ι π r K hK hm hn hra a hkK
  have hpar' : ∀ (Q : Ideal Zb) (hQ : Q.IsMaximal), ∑ i ∈ t, SymmetricPowerDeduction.Loc.shift ((1 - (d i : ℝ)) / 2)
      (AutomorphicRepresentationsGL.Cusp.par (ptK K Q hQ) (τ i)) = AutomorphicRepresentationsGL.resP (π.pt Q hQ) (ptK K Q hQ) 1 (π.normalizedTwistParameter Q hQ) := fun Q hQ => by
    rw [← hpar Q hQ]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [RegularReciprocity.RestrictedParameterSupport.hf_eq (hmem i hi).1]
  obtain ⟨c, hcc, hcm, hcP⟩ := cc K P hP
  have hu2' := hu2 c hcc hcm
  have hle : ∀ i ∈ t, d i ≤ m := fun i hi => hdm ▸ Finset.single_le_sum (fun j _ => Nat.zero_le (d j)) hi
  have hfix : ∀ i ∈ t, AutomorphicRepresentationsGL.Fixes ((τ i).loc (plK K P hP)) (AutomorphicRepresentationsGL.Iw (plK K P hP) (d i)) := fun i hi =>
    ifx K P hP (d i) (τ i) (hmem i hi).1 (RegularReciprocity.RestrictedParameterSupport.unr_sup_mem (by rw [hpar' P hP]; exact hu1) hi)
  have hfixc : ∀ i ∈ t, AutomorphicRepresentationsGL.Fixes ((τ i).loc (cP (plK K P hP))) (AutomorphicRepresentationsGL.Iw (cP (plK K P hP)) (d i)) := fun i hi => by
    rw [hcP]
    exact ifx K (c • P) hcm (d i) (τ i) (hmem i hi).1 (RegularReciprocity.RestrictedParameterSupport.unr_sup_mem (by rw [hpar' (c • P) hcm]; exact hu2') hi)
  have hev : ∀ i ∈ t, ∃ α, NonPolarizableAndCovers.HasIwahoriEigenvector ((τ i).loc (plK K P hP)) α := fun i hi =>
    ef K _ (d i) (τ i) (hmem i hi).1 (hfix i hi)
  have hevc : ∀ i ∈ t, ∃ α, NonPolarizableAndCovers.HasIwahoriEigenvector ((τ i).loc (cP (plK K P hP))) α := fun i hi =>
    ef K _ (d i) (τ i) (hmem i hi).1 (hfixc i hi)
  choose α hα using hev
  choose α' hα' using hevc
  have hfr' := fa l ι K m r t d τ (fun i hi => (hmem i hi).1) hfr
  have repK : IsRep (Gal K) r := a.1.1.mono (Gal_anti hkK)
  have ssK : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen r) := cl m l π.k K (gen r) inferInstance hkK (AutomorphicRepresentationsGL.isRep_genericFibre a.1.1).1 a.2
  have hmg := fun i : t => exists_twist_algebraic_galoisRep GM hB LA hE hI hH hT K l ι (d i) (τ i) (hmem i i.2).1 (hmem i i.2).2
  choose U hU x mm ρ σ hQ hx hA hR hIR hSS hUA hMt hσr hσs hσf hcpi using hmg
  have hcp := RegularReciprocity.RestrictedParameterSupport.charpoly_eq_prod_of_chebotarev hc ι r σ (fun i u => UnitaryTraceFormula.NormalizedHeckePolynomial (d i) u (AutomorphicTensorProduct.sat ((τ i).loc u))) repK hσr hfr' hσf
  have hcp' : ∀ g ∈ Gal K, (gen r g).val.charpoly = ∏ i : t, (ρ i g).val.charpoly := fun g hg => by
    rw [hcp g hg]; exact Finset.prod_congr rfl fun i _ => hcpi i g hg
  obtain ⟨e, X, hX⟩ := bi l K m r t (fun i => d i) ρ repK ssK (fun i => ⟨hIR i, hSS i⟩) hcp'
  have haa : ∀ i : t, NonPolarizableAndCovers.HasIwahoriEigenvector ((U i).loc (plK K P hP)) (fun k => (SymplecticTransfer.qv (plK K P hP) : ℂ) ^ (x i : ℂ) * α i i.2 k) :=
    fun i => iw K (d i) (U i) (x i) _ (α i i.2) (hmem i i.2).1 (by rw [← hQ i]; exact hα i i.2)
  have haa' : ∀ i : t, NonPolarizableAndCovers.HasIwahoriEigenvector ((U i).loc (cP (plK K P hP)))
      (fun k => (SymplecticTransfer.qv (cP (plK K P hP)) : ℂ) ^ (x i : ℂ) * α' i i.2 k) :=
    fun i => iw K (d i) (U i) (x i) _ (α' i i.2) (hmem i i.2).1 (by rw [← hQ i]; exact hα' i i.2)
  let v : UnitarySimilitudeShimura.Over K (plK K P hP) := ⟨P, hP, (ptK K P hP).ov⟩
  refine ⟨v, t, inferInstance, fun i => d i, ρ, fun i k => ι.symm ((Real.sqrt (SymplecticTransfer.qv (plK K P hP)) : ℂ) ^
    ((d i : ℤ) - 1 - mm i) * ((SymplecticTransfer.qv (plK K P hP) : ℂ) ^ (x i : ℂ) * α i i.2 k)), e, X, rfl, fun i => ?_, hX, ?_⟩
  · exact mem_or ⟨U i, (hmem i i.2).1, hU i, _, _, _, hA i, hR i, hIR i, hSS i, hUA i, hMt i, hov, hcu,
      haa i, haa' i, fun Q hQ hQg => le_trans (Nat.mul_le_mul_left 2 (hle i i.2)) (hdeg Q hQ hQg), rfl⟩
  · have hgy : g ∈ (ptK K P hP).W := by
      have h1 : g⁻¹ ∈ (ptK K P hP).W := Subgroup.subset_closure hF
      simpa using inv_mem h1
    have ov : WeilDeligneTheory.Ov (π.pt P hP) (ptK K P hP) 1 := ⟨hkK, one_mem _, by simp [ptP, AutomorphicRepresentationsGL.FC.pt]⟩
    rw [← RegularReciprocity.ComplexConjugationOnCM.chP_resP_one ov _ hgy, ← hpar' P hP, RegularReciprocity.ComplexConjugationOnCM.chP_sum, Finset.sum_apply, ← Finset.sum_coe_sort t]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ci K P hP (d i) (τ i) (α i i.2) g (hmem i i.2).1 hF (hα i i.2)]
    simp only [RingEquiv.apply_symm_apply, pw (residue_card_pos _) _ _ _ (hx i)]
    rw [Multiset.map_map]
    rfl

end RegularReciprocity.IwahoriTwistBaseChange
end
end
section
open scoped NumberField Classical Pointwise Matrix
open NumberField CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl)
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.IwahoriTwistBaseChange

theorem blkIso_of (B : Basic) : BlkIso := by
  intro l _ K _ m r I _ N ρ hr hs hρ hcp
  have hm : m = ∑ i, N i := by
    have h1 := congrArg Polynomial.natDegree (hcp 1 (Gal K).one_mem)
    rw [Matrix.charpoly_natDegree_eq_dim, Polynomial.natDegree_prod_of_monic _ _
      (fun i _ => Matrix.charpoly_monic _)] at h1
    simpa [Matrix.charpoly_natDegree_eq_dim] using h1
  have e : Fin m ≃ Σ i, Fin (N i) := Fintype.equivOfCardEq (by simp [hm])
  let D : DworkFamily.St.Rep l m := fun g => RegularReciprocity.BlockDiagonalGeometric.bdU e fun i => ρ i g
  have hDv : ∀ g, (D g).val = RegularReciprocity.BlockDiagonalGeometric.bd e fun i => (ρ i g).val := fun g => rfl
  have hDrep : DworkFamily.St.IsRep K D :=
    RegularReciprocity.BlockDiagonalGeometric.rep_bd e (fun g _ => hDv g) (fun i => (hρ i).1.1) (fun i => (hρ i).1.2)
  let e' : (Fin m → Ql l) ≃ₗ[Ql l] ∀ i, Fin (N i) → Ql l :=
    { toFun := fun v i k => v (e.symm ⟨i, k⟩)
      invFun := fun w j => w (e j).1 (e j).2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun v => by funext j; simp
      right_inv := fun w => by
        funext i k
        show w (e (e.symm ⟨i, k⟩)).1 (e (e.symm ⟨i, k⟩)).2 = w i k
        have h := e.apply_symm_apply ⟨i, k⟩
        generalize e (e.symm ⟨i, k⟩) = s at h ⊢
        subst h
        rfl }
  have hsum : IsSum (Gal K) D ρ := ⟨e', fun g hg v i => by
    funext k
    show ((D g).val *ᵥ v) (e.symm ⟨i, k⟩) = _
    rw [hDv]
    exact RegularReciprocity.BlockDiagonalGeometric.bd_mulVec e _ v i k⟩
  obtain ⟨-, -, -, -, hb5⟩ := B.bn l m K D inferInstance hDrep
  obtain ⟨-, -, htrD, hssD, -⟩ := hb5 I N ρ hsum
  have hDss : St.IsSemisimpleOver K D := hssD fun i => (hρ i).2
  have hrep : DworkFamily.St.IsRep K (gen r) := RegularAlgebraicPatching.rep_gen' hr
  have hss : St.IsSemisimpleOver K (gen r) := fun V hV => by
    obtain ⟨W, h1, h2⟩ := hs V hV
    exact ⟨W, h1, h2⟩
  have htr : ∀ g ∈ Gal K, trc (gen r) g = trc D g := fun g hg => by
    rw [(htrD g hg).1]
    have h2 : ∀ i, (ρ i g).val.trace = -((ρ i g).val.charpoly.nextCoeff) := fun i =>
      Matrix.trace_eq_neg_charpoly_nextCoeff _
    show (gen r g).val.trace = ∑ i, (ρ i g).val.trace
    rw [Matrix.trace_eq_neg_charpoly_nextCoeff, hcp g hg,
      Polynomial.Monic.nextCoeff_prod _ _ (fun i _ => Matrix.charpoly_monic _), Finset.sum_congr rfl (fun i _ => h2 i),
      Finset.sum_neg_distrib]
  obtain ⟨X, hX⟩ := (B.bn l m K (gen r) inferInstance hrep).1 D hDrep hss hDss htr
  refine ⟨e, X, fun h hh => ?_⟩
  have h1 := congrArg Units.val (hX h hh)
  rw [Units.val_mul, Units.val_mul] at h1
  rw [← h1, hDv]
  rfl

end RegularReciprocity.IwahoriTwistBaseChange
end
end
section
open scoped NumberField Classical Pointwise
open NumberField CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl)
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.IwahoriTwistBaseChange

theorem iwahoriEigenvalueTwist_holds : IwahoriEigenvalueDetTwist := by
  intro K _ N U x u α hN h
  have h2 := SemistableCompatibility.IwahoriEigenvalueTwist.hasIwahoriEigenvector_abs h (-(x : ℂ))
  rw [AutomorphicRepresentationsGL.twAbs_add, add_neg_cancel, AutomorphicRepresentationsGL.twAbs_zero] at h2
  simpa only [neg_neg] using h2

theorem bcP (l3 : St.GaloisRepExistsAlmostEverywhere) : SemisimpleCompatibilityAtP.BcP :=
  bcP_of (SatakeBaseChange.baseChangeMembers_of AutomorphicRepresentationsGL.GaloisRepresentationBasics.frOps SatakeBaseChange.bcSat) RestrictedParameterSupport.conjugationOnPlaceUnder_holds (RestrictedParameterSupport.iwahoriFixedOfUnramified_of LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal CyclicBaseChange.Top.inn.glob)
    (RestrictedParameterSupport.evFix_of NonPolarizableAndCovers.iwLoc) RestrictedParameterSupport.frobAE AutomorphicRepresentationsGL.GaloisRepresentationBasics.cliff (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂) (RestrictedParameterSupport.iwahoriSphericalCharacter_of IwahoriCuspidalSupport.supIw)
    (w0Skel.galoisRepOfForms_false_of_exists l3) w0Laws.bas DworkFamily.T.lat BaseChangeMemberGaloisRep.exUnit BaseChangeMemberGaloisRep.infTw BaseChangeMemberGaloisRep.unitaryTwistExponentHalfIntegral_holds RegularAlgebraicPatching.twAbsL iwahoriEigenvalueTwist_holds (blkIso_of basic)

end RegularReciprocity.IwahoriTwistBaseChange

end
end
section
open scoped NumberField Classical
open NumberField CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
namespace RankOneCompatibilityAtP

theorem sph_of (gl : BaseChangeAndInduction.Glob) {K : Fld} [NumberField K] (κ : AutomorphicRepresentationsGL.Hecke K) (v : Pl K) (hs : (κ.cusp.loc v).Sph) :
    (∀ x : (Fv K v)ˣ, ‖x.val‖ = 1 → κ.loc v x = 1) ∧ AutomorphicTensorProduct.sat (κ.cusp.loc v) = {(κ.loc v (SymplecticTransfer.unif v) : ℂ)} := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hz, -, -, -⟩ := gl K 1 κ.cusp v one_pos
  obtain ⟨-, Z, h1, h2⟩ := hz hs
  rw [DworkFamily.FiniteOrderTwist.localComponentClass_heckeChar, (BaseChangeAndInduction.cuspidal_charClass (κ.loc_cont v)).supp] at h2
  obtain ⟨z, rfl⟩ := Multiset.card_eq_one.1 (by simpa using (congrArg Multiset.card h2).symm)
  have e : BaseChangeAndInduction.lch κ v = BaseChangeAndInduction.nu _ z := BaseChangeAndInduction.charClass_injective (by simpa using h2)
  refine ⟨fun x hx => ?_, ?_⟩
  · have e2 : κ.loc v x = BaseChangeAndInduction.nu (ptV K v) z x := by rw [← e]; rfl
    rw [e2]
    apply Units.ext
    have n1 : ‖x.val‖ = SymplecticTransfer.qv (ptV K v).v ^ (-WeilDeligneTheory.E.F.od x) := SymplecticTransfer.norm_of_val _ (WeilDeligneTheory.E.F.valued_eq_exp_neg_ord₂ x)
    have o : WeilDeligneTheory.E.F.od x = 0 := by
      have n2 : SymplecticTransfer.qv v ^ (-WeilDeligneTheory.E.F.od x) = SymplecticTransfer.qv v ^ (0 : ℤ) := by rw [zpow_zero, ← hx]; exact n1.symm
      have := zpow_right_injective₀ (SymplecticTransfer.residueCard_pos₃ v) (SymplecticTransfer.one_lt_residueCard₇ v).ne' n2
      omega
    have om : (BaseChangeAndInduction.nu (ptV K v) z x : ℂ) = ((SymplecticTransfer.qv (ptV K v).v : ℝ) : ℂ) ^ (-(WeilDeligneTheory.E.F.od x : ℂ) * z) :=
      PolarisedDeformation.kb.normPowerChar_apply_eq_cpow (ptV K v) z x
    rw [om, o]
    simp
  · have hx : ‖((SymplecticTransfer.unif v : (ptV K v).Kˣ)).val‖ = (SymplecticTransfer.qv v)⁻¹ := SymplecticTransfer.norm_unif v
    have e2 : (κ.loc v (SymplecticTransfer.unif v) : ℂ) = (BaseChangeAndInduction.nu (ptV K v) z (SymplecticTransfer.unif v) : ℂ) := by rw [← e]; rfl
    rw [h1, e2, DworkFamily.FiniteOrderTwist.nu_val z _ hx]
    simp

theorem deep : Deep where
  hk f := AutomorphicRepresentationsGL.exists_hecke f
  rc χ a ι h := LocalCoefficients.rChar χ a h ι
  wt := @LocalCoefficients.alg_of_wt
  inf := @TotallyRealModularity.PrescribedInfinityComponent.inf_abs
  sph κ v hs := sph_of AutomorphicTensorProduct.CoreHypothesesAssembly.globalization_holds₂ κ v hs
  sphAE π := BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae π
  iwahoriRefinements₂ := NonPolarizableAndCovers.iwLoc
  core ι χ a ν P hP j hν hl hj := by
    have n : TensorProductLifting.IsCh (AutomorphicRepresentationsGL.ptk _ P hP).D ν := ⟨fun s hs t ht => hν.ch.1 s hs.2 t ht.2, hν.ch.2.mono fun _ h => h.2⟩
    exact (LocalCoefficients.Gal.core (x := AutomorphicRepresentationsGL.ptk _ P hP) hl hj (LocalCoefficients.Gal.hasLocalBlocksAboveEll_all ι _ a P hP j hl hj) ι (χ.loc_cont _) n
      (hν.loc P hP)).1
  frob χ P hP w e hu g hg := EichlerShimuraIwahori.RankOneFrobeniusValue.val_frob' χ P hP w e hu g hg
  dense := RegularReciprocity.basic.dense
  card π τ := TotallyRealModularity.BaseChangeInfinitesimalCharacter.card_inf π τ
  good π v := BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good π v
  maximalIdealProperty P hP := NormFunctor.SemisimpleLiftConjugate.residueCard_eq_natCast P hP

theorem rk1 : SemisimpleCompatibilityAtP.RankOneMemberCase := rankOne_of_deep deep

end RankOneCompatibilityAtP
end RegularReciprocity
end
end
section
namespace RegularReciprocity
theorem LocalGlobal₂.localGlobalSemisimpleAtP₂_of (l3 : St.GaloisRepExistsAlmostEverywhere) (ps : St.GaloisRepPotSemistable) (iw : NonPolarizableAndCovers.X.SemistableRefinementFlag) : LocalGlobal₂.LocalGlobalSemisimpleAtP₂ :=
  SemisimpleCompatibilityAtP.localGlobalSemisimpleAtP_of_weilDeligneLaws (fun p _ => SemistableCompatibility.A.weilDeligneLaws_holds p) iw (RamifiedCyclicExtension.potentiallySemistableAtP_of_potSemistable ps) RamifiedCyclicExtension.fldP (IwahoriTwistBaseChange.bcP l3) RankOneCompatibilityAtP.rk1
theorem ReciprocityAssembly₂.semisimple_local_global_at_p_of_potSemistable (l3 : St.GaloisRepExistsAlmostEverywhere) (ps : St.GaloisRepPotSemistable) (iw : NonPolarizableAndCovers.X.SemistableRefinementFlag) : St.LocalGlobalSemisimpleAtP := LocalGlobal₂.localGlobalAtPImplication_holds l3 (LocalGlobal₂.localGlobalSemisimpleAtP₂_of l3 ps iw)
end RegularReciprocity
end
