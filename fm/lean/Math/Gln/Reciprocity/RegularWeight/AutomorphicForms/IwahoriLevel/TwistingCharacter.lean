import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryFaces.InductionCases
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriFaces.CellFiltration
import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriLevel.GaloisStatements
import Gln.Reciprocity.RegularWeight.Statements.LocalGlobalCompatibility.HeckeRingsGaloisPoints
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeMaps.ElementarySymmetric
import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriLevel.ConjugateIwahori
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.DimensionShiftingFiltration
import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriLevel.LowAndHighDegrees
import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriLevel.LeviRestriction
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriFaces.UnipotentConjugates
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.IntegralDuality.LevelChangeMap
import Gln.Functoriality.SmallRank.TraceFormula.SpectralComparison.BaseFieldSide
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.Topology
import Gln.Functoriality.SmallRank.Schemes.Correspondences.Compactification
import Gln.Functoriality.SmallRank.LFunctions.Asai.FlickerIntegral
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Eigensystems.FixedVectors
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.DoubleCosetComposition
import Gln.Functoriality.SmallRank.HeckeAlgebras.SphericalOperators.SphericalUniqueness
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.UnipotentFiltration
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.IntegralDuality.PerfectPairingCharacterModule
import Gln.Reciprocity.RegularWeight.Assembly.LocalGlobalCompatibility.GaloisPointsFromVanishing
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.UnipotentStrongApproximation
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeMaps.GaloisDoubledMultiset
import Gln.Reciprocity.RegularWeight.GroupTheory.Characters.Division
import Gln.Reciprocity.RegularWeight.AutomorphicForms.TaylorWilesLevel.DeepLevelOperators
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.IwahoriEigenvectors
import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriLevel.ShuffledRefinement
import Gln.Reciprocity.RegularWeight.NumberFields.CMFields.PlacesUnderEmbeddings
import Gln.Reciprocity.RegularWeight.RepresentationTheory.Semisimple.BlockSums
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeMaps.ScaledMultisetPolynomials
import Gln.Reciprocity.RegularWeight.Algebra.CommutativeRings.UniversalResultant
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Eigensystems.DoubleCosetPushforward
import Gln.Reciprocity.RegularWeight.AutomorphicForms.CharacteristicZeroLift.IntegralEigenvalues
import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriLevel.IwahoriDimension
import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriLevel.SupercuspidalTypeLevel
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.NewtonHodge.OneFactor
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Eigensystems.SplitPlaces
import Gln.Reciprocity.RegularWeight.EtaleCohomology.MiddleDegreeVanishing.Main
section
open NumberField IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
open UnitaryLift (cP)
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace IwahoriTwistingCharacter
open AdelicOrderCharacter
variable {F : Fld} [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime]
theorem iwahori_le_integralGL₈ (w : Pl F) (n : ℕ) : AutomorphicRepresentationsGL.Iw w n ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin n) :=
  Subgroup.closure_le _ |>.2 fun _ hg => hg.1
theorem twistingCharacter_eq_one_of_mem_iwahori_level {n : ℕ} {S : Finset (Pl F)} {v : Pl F} {j : ℤ} (u : GLa F n)
    (hu : u ∈ (UnitaryCusps.Face.iwahoriPairLevel p n S v).K) : nu p n S j u = 1 := by
  apply NormCharacterValues.nu_eq_one_of
  intro w hw
  unfold UnitaryCusps.Face.iwahoriPairLevel AutomorphicCohomology.levelTopAtS ArithmeticGroupCohomology.Level.triv ArithmeticGroupCohomology.prodGL at hu
  have := (Subgroup.mem_iInf.1 hu) w
  simp only [Subgroup.mem_comap, if_neg hw] at this
  simp only [dW, MonoidHom.comp_apply]
  apply LocalDeterminantOrder.unitsValuationHom_det_eq_one
  unfold UnitaryCusps.Face.iwahoriAtConjugatePair at this
  split_ifs at this
  · exact iwahori_le_integralGL₈ w n this
  · exact this
theorem twistingCharacter_locGL_tk {n : ℕ} {S : Finset (Pl F)} {v : Pl F} {j : ℤ} (hv : v ∉ S) (k : Fin (n + 1)) :
    nu p n S j (localToAdelicGL v (UnitaryTraceFormula.tk v n k)) = (qu p v) ^ (-(j * (k : ℕ))) := by
  have hi : (k : ℕ) ≤ n := Nat.lt_succ_iff.1 k.2
  show ∏ᶠ w', qu p w' ^ expo S j n w' _ = _
  rw [finprod_eq_single _ v (fun w' hne => by
    unfold expo; split_ifs <;> simp [LocalDeterminantOrder.dW_locGL_of_ne hne])]
  simp only [expo, if_neg hv, LocalDeterminantOrder.dW_locGL_tk hi]
  congr 1; simp
theorem twistingCharacter_tk_or_inv {n : ℕ} {S : Finset (Pl F)} {v : Pl F} {j : ℤ} (x : IxG n (UnitaryCusps.Face.sPlus S v)) :
    nu p n S j (localToAdelicGL x.1.1 (if x.2.2 then UnitaryTraceFormula.tk x.1.1 n x.2.1 else (UnitaryTraceFormula.tk x.1.1 n x.2.1)⁻¹)) =
      (qu p x.1.1) ^ (-(if x.2.2 then j * (x.2.1 : ℕ) else -(j * (x.2.1 : ℕ)))) := by
  have hS : x.1.1 ∉ S := fun h => x.1.2.1 (by unfold UnitaryCusps.Face.sPlus; simp [h])
  exact NormCharacterValues.nu_heckeElement_eq_zpow p (⟨⟨x.1.1, hS, x.1.2.2⟩, x.2⟩ : IxG n S)
end IwahoriTwistingCharacter
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL dbl)
open UnitaryCusps.Face (iwahoriPairLevel TIw IsIwahoriOperatorAction HIw sPlus IxI)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace IwahoriTwistKilling
theorem iwahoriTwistAnnihilation_of (hnt : NormCharacterStatements.NormTr) (hdl : NormCharacterStatements.DetLoc) : IwahoriTwistAnnihilation := by
  intro F _ _ p _ n S v m Γ a k q j I hS hv hm hΓ hop0 hkill
  set ν := AdelicOrderCharacter.nu p n S j with hν
  have hK : ∀ u ∈ (iwahoriPairLevel p n S v).K, ν u = 1 := fun u hu => IwahoriTwistingCharacter.twistingCharacter_eq_one_of_mem_iwahori_level p u hu
  have hcong : ∀ γ ∈ cong n S m, ∀ x : Ok p k, ((ν (rationalToAdelicGL₅ F n γ) : (Ol p)ˣ) : Ol p) • x = x := fun γ hγ y => by
    rw [hν, NormCharacterRational.nu_rat]
    exact NormCharacterRational.pow_act (hnt F p S m k (Matrix.GeneralLinearGroup.det γ) hS hm
      (fun w hw => hdl F n S m γ hγ w hw)) j y
  obtain ⟨a', hco, hiso⟩ := AutomorphicCohomology.twChar_holds (Ol p) (TIw p n S v) (ArithmeticGroupCohomology.GLa F n) Γ (Ok p k) (iwahoriPairLevel p n S v) a ν hK
  obtain ⟨E⟩ := hiso 1 1 ((rationalToAdelicGL₅ F n).comp Γ.subtype) (fun γ x => by
    change x = ((ν ((rationalToAdelicGL₅ F n).comp Γ.subtype γ) : (Ol p)ˣ) : Ol p) • x
    exact (hcong _ (hΓ γ.2) x).symm) q
  have hKi : ∀ u ∈ (iwahoriPairLevel p n S v).K, ν⁻¹ u = 1 := fun u hu => by simp [hK u hu]
  have hop : ∀ t, a'.op t = AutomorphicCohomology.CharacterTwistCohomology.twist ν⁻¹ (a.op t) := fun t => by
    apply MonoidAlgebra.coeff_injective
    ext g
    rw [AutomorphicCohomology.CharacterTwistCohomology.twist_coeff, hco, MonoidHom.inv_apply]
  have key : ∀ (y : IxI n S v) (c : Ol p) (w : Pl F) (Kw : Subgroup (GL (Fin n) (Fv F w))) (δ : GL (Fin n) (Fv F w)),
      a.op (X y) - dbl (Ol p) (localToAdelicGL w) Kw δ ∈ (iwahoriPairLevel p n S v).ideal → (∀ h ∈ Kw, ν⁻¹ (localToAdelicGL w h) = 1) →
      ((ν⁻¹ (localToAdelicGL w δ) : (Ol p)ˣ) : Ol p) = c → a'.op (X y) - a.op (C c * X y) ∈ (iwahoriPairLevel p n S v).ideal := by
    intro y c w Kw δ h1 hKl hc
    have h2 : AutomorphicCohomology.CharacterTwistCohomology.twist ν⁻¹ (a.op (X y)) - AutomorphicCohomology.CharacterTwistCohomology.twist ν⁻¹ (dbl (Ol p) (localToAdelicGL w) Kw δ) ∈
        (iwahoriPairLevel p n S v).ideal := by
      rw [← map_sub]; exact AutomorphicCohomology.CharacterTwistCohomology.twist_ideal _ ν⁻¹ hKi h1
    have h3 : AutomorphicCohomology.CharacterTwistCohomology.twist ν⁻¹ (dbl (Ol p) (localToAdelicGL w) Kw δ) = algebraMap (Ol p) _ c * dbl (Ol p) (localToAdelicGL w) Kw δ := by
      rw [HeckeDoubleCosetTwist.dbl_twist _ _ ν⁻¹ hKl δ, Algebra.smul_def, hc]
    have h4 := a.mul (C c) (X y)
    have h5 : (a.op (C c) - algebraMap (Ol p) _ c) * a.op (X y) ∈ (iwahoriPairLevel p n S v).ideal :=
      a.mem (X y) _ (by have := a.alg c; rwa [MvPolynomial.algebraMap_eq] at this)
    have h6 : algebraMap (Ol p) _ c * (a.op (X y) - dbl (Ol p) (localToAdelicGL w) Kw δ) ∈ (iwahoriPairLevel p n S v).ideal :=
      Ideal.mul_mem_left _ _ h1
    rw [hop]
    convert sub_mem (sub_mem (sub_mem h2 h4) h5) h6 using 1
    rw [h3]
    noncomm_ring
  have hgen : ∀ y, a'.op (X y) - a.op (twI p n S v j (X y)) ∈ (iwahoriPairLevel p n S v).ideal := by
    rintro (x | kk)
    · set c : Ol p := (((qu p x.1.1 : (Ol p)ˣ) ^ (if x.2.2 then j * (x.2.1 : ℕ) else -(j * (x.2.1 : ℕ))) : (Ol p)ˣ) : Ol p)
        with hc
      have htw : twI p n S v j (X (Sum.inl x)) = C c * X (Sum.inl x) := by simp [twI, tw, c]
      rw [htw]
      refine key _ c x.1.1 (SymplecticTransfer.IntegralGLSubgroup x.1.1 (Fin n)) _ (hop0.1 x)
        (fun h hh => by simp [hν, NormCharacterValues.nu_integralGLSubgroup p _ h hh]) ?_
      rw [MonoidHom.inv_apply, hν, IwahoriTwistingCharacter.twistingCharacter_tk_or_inv p x, hc]
      congr 1
      simp [zpow_neg]
    · set c : Ol p := ((((qu p v : (Ol p)ˣ) ^ (j * (kk : ℕ))) : (Ol p)ˣ) : Ol p) with hc
      have htw : twI p n S v j (X (Sum.inr kk)) = C c * X (Sum.inr kk) := by simp [twI, c]
      rw [htw]
      refine key _ c v (AutomorphicRepresentationsGL.Iw v n) _ (hop0.2 kk)
        (fun h hh => by simp [hν, NormCharacterValues.nu_integralGLSubgroup p _ h (IwahoriTwistingCharacter.iwahori_le_integralGL₈ v n hh)]) ?_
      rw [MonoidHom.inv_apply, hν, IwahoriTwistingCharacter.twistingCharacter_locGL_tk p hv kk, hc]
      congr 1
      simp [zpow_neg]
  have hall := TwistedSumCongruence.cong_poly a' a (twI p n S v j) hgen
  obtain ⟨e, he⟩ := AutomorphicCohomology.resAct_holds (Ol p) (TIw p n S v) (TIw p n S v) (ArithmeticGroupCohomology.GLa F n) Γ (Ok p k) (iwahoriPairLevel p n S v) a' a 1
    ((rationalToAdelicGL₅ F n).comp Γ.subtype) q
  have hk' : ∀ t ∈ I, ∀ x, t • x = (0 : AutomorphicCohomology.coefficientCohomology a' (1 : Representation (Ol p) Γ (Ok p k)) ((rationalToAdelicGL₅ F n).comp Γ.subtype) q) :=
    fun t ht x => by
      apply E.symm.injective
      rw [map_smul, map_zero]
      exact hkill t ht _
  have hle : I.map (twI p n S v j) ≤ Module.annihilator (TIw p n S v) (HIw p a Γ k q) := by
    rw [Ideal.map_le_iff_le_comap]
    intro t ht
    rw [Ideal.mem_comap, Module.mem_annihilator]
    intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [← he t _ (hall t) x, hk' t ht x, map_zero]
  intro t ht y
  exact Module.mem_annihilator.1 (hle ht) y
end IwahoriTwistKilling
end WeightedShifting
end
end
section
namespace WeightedShifting
theorem iwahoriTwistAnnihilation_holds : IwahoriTwistAnnihilation :=
  IwahoriTwistKilling.iwahoriTwistAnnihilation_of (UnitNormTrivial.normTr_of OrderProductFormula.productFormulaAwayFromS_holds NormCongruenceProof.normCg_holds) LocalDeterminantCongruence.detLoc
end WeightedShifting
end
section
namespace WeightedShifting
theorem iwahoriTorsionGaloisFamily_of_interior (hI : ∀ n, 0 < n → InteriorIwahoriGaloisFamily n) (hP : PtSumI) : ∀ n, 0 < n → IwahoriTorsionGaloisFamily n :=
  iwahoriGaloisFamilyInduction_holds hI flagStdI_holds UnitaryCusps.Face.parKillI IntegralDuality.bdK nilI_holds (famProdI_holds hP) iwahoriTwistAnnihilation_holds UnitaryCusps.Face.iwahoriOperatorsAct₂
end WeightedShifting
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryCusps.Face (iwahoriAtConjugatePair)
set_option linter.unusedVariables false
open scoped Classical
attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
noncomputable section
namespace WeightedShifting
namespace IwahoriLevelDoubleCoset
open IwahoriEigensystemShift

theorem iwahoriConjugatePairIsLevel_holds : IwahoriConjugatePairIsLevel := by
  intro F _ _ v N
  refine ⟨fun w => ?_, ?_⟩
  · unfold iwahoriAtConjugatePair
    split_ifs
    · exact ⟨(SimpleTraceFormula.SpectralComparison.coI (n := N) w).1, SimpleTraceFormula.SpectralComparison.iwahoriSubgroup_le_integralGL w⟩
    · exact ⟨SymplecticTransfer.integralGLSubgroup_open, le_rfl⟩
  · refine (Set.toFinite ({v, cP v} : Set (Pl F))).subset fun w hw => ?_
    simp only [Set.mem_ofPred_eq] at hw
    unfold iwahoriAtConjugatePair at hw
    split_ifs at hw with h
    · rcases h with h | h <;> simp [h]
    · exact absurd rfl hw

theorem dblZ_holds : IntegralOperatorsMapToIwahori := by
  intro F _ _ p _ N w K t hK
  have hO : (MulAction.orbit K (t : GL (Fin N) (Fv F w) ⧸ K)).Finite := by
    rcases hK with rfl | rfl
    · exact CyclicBaseChange.A.DistinguishedPeriods.orbit_fin SymplecticTransfer.integralGLSubgroup_compact SymplecticTransfer.integralGLSubgroup_open t
    · exact CyclicBaseChange.A.DistinguishedPeriods.orbit_fin (SimpleTraceFormula.SpectralComparison.coI w).2 (SimpleTraceFormula.SpectralComparison.coI w).1 t
  rw [MiddleDegreeVanishing.IdealConjugateAction.dbl_coef (Int.castRingHom (Ol p)) _ K t hO]
  have h := MiddleDegreeVanishing.IdealConjugateAction.dbl_map (S := Ol p) (ArithmeticGroupCohomology.localToAdelicGL w) (MonoidHom.id _) K t hO
  rw [MonoidHom.comp_id] at h
  exact h

end IwahoriLevelDoubleCoset
end WeightedShifting
end
end
section
namespace WeightedShifting
open IwahoriEigensystemShift

theorem isLevel_iwahoriAtConjugatePair : IwahoriConjugatePairIsLevel := IwahoriLevelDoubleCoset.iwahoriConjugatePairIsLevel_holds
theorem dblZ_holds : IntegralOperatorsMapToIwahori := IwahoriLevelDoubleCoset.dblZ_holds
theorem quI_holds : QuI := RefinementEigenvalueFilter.quI_holds
theorem twistedSatakeEigenvalueShift_holds : TwistedSatakeEigenvalueShift := RefinementEigenvalueFilter.twistedSatakeEigenvalueShift_holds
theorem bridge_holds : Bridge := RefinementEigenvalueFilter.bridge_holds

end WeightedShifting

end
section
open scoped NumberField Classical
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open UnitaryCusps.Face (sPlus iwahoriAtConjugatePair IxI)
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace IntegralActionAntitoneCoweight
theorem act_int {H : Type} [Group H] (ρ : AutomorphicComparison.Rp H) (K : Subgroup H) (t : H) (hf : (UnitaryTraceComparison.dc K t).Finite) (y : ρ.Y) :
    ρ.π.asAlgebraHom (MonoidAlgebra.mapRingHom H (Int.castRingHom ℂ) (ArithmeticGroupCohomology.dbl ℤ (MonoidHom.id H) K t)) y = UnitaryBaseChange.hk ρ K t y := by
  rw [← AutomorphicCohomology.DoubleCosetOrbitIsotypic.act_dbl ρ K t hf y]
  congr 2
  unfold ArithmeticGroupCohomology.dbl
  rw [AutomorphicCohomology.DoubleCosetOrbitIsotypic.orbit_quotient_eq_doubleCoset, finsum_mem_eq_finite_toFinset_sum _ hf, finsum_mem_eq_finite_toFinset_sum _ hf, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [MonoidAlgebra.mapRingHom_single, map_one]
theorem omg_antitone₂ (N k : ℕ) : Antitone (NonPolarizableAndCovers.fundamentalCoweight N k) := fun i j hij => by
  have := Fin.le_iff_val_le_val.1 hij
  simp only [NonPolarizableAndCovers.fundamentalCoweight]; split_ifs <;> omega
end IntegralActionAntitoneCoweight
open IntegralActionAntitoneCoweight
theorem locVecI_holds : IwahoriEigensystemShift.LocVecI := by
  intro F _ _ p _ ι N P S v α hN hv hcv hs hI hc
  obtain ⟨-, y₀, y0, ym, hy⟩ := hI
  have good : ∀ w, (P.loc w).Good := fun w => (LocalHarmonicAnalysis.locAll.1 F _ P w).1.1
  have ex : ∀ w, ∃ y : (P.loc w).Y, (w ∉ S → y ≠ 0 ∧ ∀ g ∈ iwahoriAtConjugatePair v N w, (P.loc w).π g y = y) ∧
      ∀ e : w = v, e ▸ y = y₀ := fun w => by
    by_cases e : w = v
    · subst e
      refine ⟨y₀, fun _ => ⟨y0, fun g hg => ?_⟩, fun _ => rfl⟩
      rw [iwahoriAtConjugatePair, if_pos (Or.inl rfl)] at hg
      exact ym ⟨g, hg⟩
    by_cases e' : w = cP v
    · subst e'
      obtain ⟨y, h0, h1⟩ := hc
      refine ⟨y, fun _ => ⟨h0, fun g hg => ?_⟩, fun h => absurd h e⟩
      rw [iwahoriAtConjugatePair, if_pos (Or.inr rfl)] at hg
      exact h1 g hg
    by_cases hw : w ∈ S
    · exact ⟨0, fun h => absurd hw h, fun h => absurd h e⟩
    · obtain ⟨y, h0, h1⟩ := hs w (by simp [sPlus, e, e', hw])
      refine ⟨y, fun _ => ⟨h0, fun g hg => ?_⟩, fun h => absurd h e⟩
      rw [iwahoriAtConjugatePair, if_neg (not_or.2 ⟨e, e'⟩)] at hg
      exact h1 g hg
  choose y h1 h2 using ex
  refine ⟨y, h1, ?_⟩
  rintro (⟨⟨w, hw⟩, i, b⟩ | k)
  · have hw' : w ≠ v ∧ w ≠ cP v ∧ w ∉ S := by simpa [sPlus, not_or] using hw.1
    have fix : ∀ u ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin N), (P.loc w).π u (y w) = y w := fun u hu =>
      (h1 w hw'.2.2).2 u (by rw [iwahoriAtConjugatePair, if_neg (not_or.2 ⟨hw'.1, hw'.2.1⟩)]; exact hu)
    simp only [IwahoriEigensystemShift.iwahoriEigensystem, aeval_X, Sum.elim_inl, RingEquiv.apply_symm_apply]
    refine (act_int (P.loc w) _ _ (UnitaryTraceFormula.LocalRepresentationTraces.finite_doubleCoset_maximalCompact _) (y w)).trans ?_
    cases b
    · exact UnitaryTraceFormula.LocalRepresentationTraces.heckeOperator_inv_eq_smul_of_spherical (good w) (hs w hw.1) (Nat.lt_succ_iff.1 i.2) fix
    · exact UnitaryTraceFormula.LocalRepresentationTraces.hk_tk_eq_ev_sat_smul (good w) (hs w hw.1) (Nat.lt_succ_iff.1 i.2) fix
  · simp only [IwahoriEigensystemShift.iwahoriEigensystem, aeval_X, Sum.elim_inr, RingEquiv.apply_symm_apply]
    refine (act_int (P.loc v) _ _ ((NonPolarizableAndCovers.iwahoriOperatorsMultiply_holds F v N).1 _) (y v)).trans ?_
    have e : y v = y₀ := h2 v rfl
    show UnitaryBaseChange.hk (P.loc v) (AutomorphicRepresentationsGL.Iw v N) (SymplecticTransfer.tμ N v (NonPolarizableAndCovers.fundamentalCoweight N k)) (y v) = _ • y v
    rw [e]
    exact hy _ (omg_antitone₂ N k)
end WeightedShifting
end
end
section
open scoped NumberField Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ prodGL)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
open AutomorphicCohomology.CongruenceLevelIdempotent WeightedShifting.CongruenceLevelNeat WeightedShifting.IntermediateLevelNeat WeightedShifting.IwahoriLevelIntersection
theorem geoGI_holds (n : ℕ) : WeightedShifting.IwahoriInteriorStatements.GeometricDatumIwahoriLevel n := by
  intro F _ _ p _ S v d k m m' Γ hn hk hd hS hov hm hΓ hΓ'
  obtain ⟨e, he, hidem, hcomm, -⟩ := IntegralDuality.partGL F n S
  have spm := spart (n := n) m (Ol p) he hidem hcomm
  have spM := spart (n := n) (m ⊔ m') (Ol p) he hidem hcomm
  have hΓe : ∀ γ ∈ Γ, e (rationalToAdelicGL₅ F n γ) ∈ prodGL (principalLevelAtPlaces n S m) := fun γ h => (spm.memG γ).1 (hΓ h)
  have hc : WeightedShifting.cong n S (m ⊔ m') ≤ WeightedShifting.cong n S m' := fun γ h => by
    simp only [WeightedShifting.cong, Subgroup.mem_iInf, Subgroup.mem_comap] at h ⊢
    exact fun w hw => principalCongruence_antitone₅ w ((le_sup_right : m' ≤ m ⊔ m') w) (h w hw)
  have hM : ∀ γ, e (rationalToAdelicGL₅ F n γ) ∈ prodGL (principalLevelAtPlaces n S (m ⊔ m')) → γ ∈ Γ := fun γ h => hΓ' (hc ((spM.memG γ).2 h))
  have sp := sPart_levelInfIwahori p (v := v) he (sPart_levK_of_prodGL (hΓ := hΓe) (M := m ⊔ m') spm hM)
  have hN := neat_prodGL_congruenceLevel (n := n) IntegralDuality.congruenceTorsionFree_holds₂ (Fact.out : p.Prime) hov (fun w hw => (hS w (hov hw)).1)
    (fun w hw => le_trans (Nat.le_mul_of_pos_left _ hk) (hm w hw))
  have g0 := IntegralDuality.generalLinear_geometricData F n _ hn (levGL_levelInfIwahori p (v := v) (hΓ := hΓe) le_sup_left fun k hk => spM.eK k hk) (neat_levelInfIwahori p hN)
  have g1 := IntegralDuality.pullS (GLq F n) (GLa F n) (IntegralDuality.RepresentationLines (IntegralDuality.stdRep F (Fin n))) (IntegralDuality.RepresentationLines ((IntegralDuality.stdRep F (Fin n)).comp Γ.subtype))
    (rationalToAdelicGL₅ F n) _ _ Γ e (IntegralDuality.InvariantSubspaceFamily.prop (IntegralDuality.stdRep F (Fin n))).spanDownwardFamily (IntegralDuality.InvariantSubspaceFamily.prop ((IntegralDuality.stdRep F (Fin n)).comp Γ.subtype)).spanDownwardFamily
    _ id sp Function.bijective_id (fun _ _ => rfl) (fun A => by erw [Set.image_id]; exact Iff.rfl) g0
  rw [← hd, mul_comm]
  exact g1
end WeightedShifting
end
end
section
namespace WeightedShifting
theorem iwahoriCuspGaloisRepresentation_of (hV : ∀ [IwahoriModel.Rank], UnitaryVanishing.Van) (hS : UnitaryIwahoriStatements.IwahoriSiegelSatakeCompatibility) (hL : ∀ [IwahoriModel.Rank], IwahoriLevelLifting) (hP : PtSumI) (hM : IwahoriRefinementLimits) :
    IwahoriCuspGaloisRepresentation :=
  iwahoriCuspGaloisOfInputs_holds SplitPrimeSatakeParameter.existsEll_holds SplitPrimeSatakeParameter.satPar_holds satEv_holds (GenericElementNonzero₂.genericElementNonzero_holds satEv_holds) locVecI_holds
    isLevel_iwahoriAtConjugatePair dblZ_holds quI_holds twistedSatakeEigenvalueShift_holds bridge_holds
    (iwahoriTorsionGaloisFamily_of_interior (interiorIwahoriGaloisFamily_of IntegralDuality.finTop_holds (fun n _ => geoGI_holds n)
      (iwahoriLowDegreeReduction_holds (intLoG_van hV) hS hL unitaryIwahoriActionExists_holds siegelProjectionExists_holds deepAtPLevelNeat_holds interiorAnnihilationCongruence_holds₂)) hP)
    iwahoriTwistAnnihilation_holds (AutomorphicCohomology.eigPiJ_of IntegralDuality.baseCh_holds IntegralDuality.finTop_holds) AutomorphicCohomology.pureSat_holds UnitaryCusps.Face.iwahoriOperatorsAct₂ hM divGalI_holds div_holds multisetEqOfPowerSumsEq_holds
end WeightedShifting
end
section
open scoped NumberField Matrix
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa prodGL localComponentGL)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa siegel unitaryLocalComponent unitaryProductLevel₂ reindexGL₃ ix4)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace IwahoriReindexLevi
variable [Rank] {F : Fld} [NumberField F] [IsCMField F]
theorem star_lt (w : Pl F) (x : AutomorphicRepresentationsGL.FiniteAdeles₄ F) : ‖AutomorphicRepresentationsGL.ev w (star x)‖ < 1 ↔ ‖AutomorphicRepresentationsGL.ev (UnitaryLift.cP w) x‖ < 1 := by
  rw [AutomorphicCohomology.UnipotentTorusConjugation.nlt, AutomorphicCohomology.UnipotentTorusConjugation.nlt]
  have h := (UnitaryLift.cA F).val x (UnitaryLift.cP w)
  rw [AutomorphyLiftingStatement.cPl_cPl] at h
  exact Iff.of_eq (congrArg (· < 1) h)
theorem mem_iwahori_iff_reindex (u : Pl F) (x : GL (Fin (2 * Rank.r)) (Fv F u)) :
    x ∈ AutomorphicRepresentationsGL.Iw u (2 * Rank.r) ↔ reFin x ∈ AutomorphicRepresentationsGL.Iw u (Rank.r + Rank.r) := by
  rw [← IwahoriReindexGenerator.reindex_iwahori_eq]
  show _ ↔ reFin.symm (reFin x) ∈ AutomorphicRepresentationsGL.Iw u (2 * Rank.r)
  rw [MulEquiv.symm_apply_apply]
theorem siegelProjection_mem_iwahori₂ {pr : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) →* GLa F Rank.r} (hpr : IsSiegelProjection pr) (u : Pl F) (g : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F))
    (h : unitaryLocalComponent u g.1 ∈ AutomorphicRepresentationsGL.Iw u (2 * Rank.r)) : localComponentGL u (pr g) ∈ AutomorphicRepresentationsGL.Iw u Rank.r := by
  obtain ⟨h1, h2⟩ := AutomorphicCohomology.UnipotentTorusConjugation.memI.1 ((mem_iwahori_iff_reindex u _).1 h)
  rw [AutomorphicCohomology.UnipotentTorusConjugation.memI]
  refine ⟨fun i j => ⟨?_, ?_⟩, fun i j hij => ?_⟩
  · rw [BlockDiagonalLevel.cmp_ent, hpr, ← KOneLeviProjection.reindex_component_castAdd_castAdd]; exact (h1 _ _).1
  · rw [← map_inv, ← map_inv, BlockDiagonalLevel.cmp_ent, hpr, ← KOneLeviProjection.reindex_component_castAdd_castAdd]
    have := (h1 (Fin.castAdd Rank.r i) (Fin.castAdd Rank.r j)).2
    rwa [← map_inv, ← map_inv] at this
  · rw [BlockDiagonalLevel.cmp_ent, hpr, ← KOneLeviProjection.reindex_component_castAdd_castAdd]
    exact h2 _ _ (by rw [Fin.lt_def] at hij ⊢; simpa using hij)
theorem norm_cmpUU_mH_le_one (u : Pl F) (k : GLa F Rank.r) (h1 : ∀ a b, ‖(localComponentGL u k).val a b‖ ≤ 1)
    (h2 : ∀ a b, ‖((localComponentGL (UnitaryLift.cP u) k)⁻¹).val a b‖ ≤ 1) (i j : Fin (Rank.r + Rank.r)) :
    ‖(reFin (unitaryLocalComponent u (UnitaryLift.mH k))).val i j‖ ≤ 1 := by
  cases i using Fin.addCases with
  | left a =>
    cases j using Fin.addCases with
    | left b =>
      rw [ReindexTransfer.reFin_val, KOneLeviProjection.cast_castAdd_eq_index_inl, KOneLeviProjection.cast_castAdd_eq_index_inl, UnitaryLevelLeviImage.cmpUU_val_ix4]
      show ‖AutomorphicRepresentationsGL.ev u (fromBlocks k.val 0 0 (k⁻¹).valᴴ (Sum.inl a) (Sum.inl b))‖ ≤ 1
      rw [fromBlocks_apply₁₁, ← BlockDiagonalLevel.cmp_ent]; exact h1 a b
    | right b =>
      rw [ReindexTransfer.reFin_val, KOneLeviProjection.cast_castAdd_eq_index_inl, KOneLeviProjection.cast_natAdd_eq_index_inr_rev, UnitaryLevelLeviImage.cmpUU_val_ix4]
      show ‖AutomorphicRepresentationsGL.ev u (fromBlocks k.val 0 0 (k⁻¹).valᴴ (Sum.inl a) (Sum.inr (Fin.rev b)))‖ ≤ 1
      rw [fromBlocks_apply₁₂]; simp
  | right a =>
    cases j using Fin.addCases with
    | left b =>
      rw [ReindexTransfer.reFin_val, KOneLeviProjection.cast_natAdd_eq_index_inr_rev, KOneLeviProjection.cast_castAdd_eq_index_inl, UnitaryLevelLeviImage.cmpUU_val_ix4]
      show ‖AutomorphicRepresentationsGL.ev u (fromBlocks k.val 0 0 (k⁻¹).valᴴ (Sum.inr (Fin.rev a)) (Sum.inl b))‖ ≤ 1
      rw [fromBlocks_apply₂₁]; simp
    | right b =>
      rw [ReindexTransfer.reFin_val, KOneLeviProjection.cast_natAdd_eq_index_inr_rev, KOneLeviProjection.cast_natAdd_eq_index_inr_rev, UnitaryLevelLeviImage.cmpUU_val_ix4]
      show ‖AutomorphicRepresentationsGL.ev u (fromBlocks k.val 0 0 (k⁻¹).valᴴ (Sum.inr (Fin.rev a)) (Sum.inr (Fin.rev b)))‖ ≤ 1
      rw [fromBlocks_apply₂₂, conjTranspose_apply, UnitaryLevelLeviImage.star_norm]
      have := h2 (Fin.rev b) (Fin.rev a)
      rwa [← map_inv, BlockDiagonalLevel.cmp_ent] at this
theorem norm_cmpUU_mH_lt_one (u : Pl F) (k : GLa F Rank.r) (h1 : ∀ a b, b < a → ‖(localComponentGL u k).val a b‖ < 1)
    (h2 : ∀ a b, b < a → ‖((localComponentGL (UnitaryLift.cP u) k)⁻¹).val a b‖ < 1) (i j : Fin (Rank.r + Rank.r)) (hij : j < i) :
    ‖(reFin (unitaryLocalComponent u (UnitaryLift.mH k))).val i j‖ < 1 := by
  cases i using Fin.addCases with
  | left a =>
    cases j using Fin.addCases with
    | left b =>
      rw [ReindexTransfer.reFin_val, KOneLeviProjection.cast_castAdd_eq_index_inl, KOneLeviProjection.cast_castAdd_eq_index_inl, UnitaryLevelLeviImage.cmpUU_val_ix4]
      show ‖AutomorphicRepresentationsGL.ev u (fromBlocks k.val 0 0 (k⁻¹).valᴴ (Sum.inl a) (Sum.inl b))‖ < 1
      rw [fromBlocks_apply₁₁, ← BlockDiagonalLevel.cmp_ent]
      exact h1 a b (by rw [Fin.lt_def] at hij ⊢; simpa using hij)
    | right b =>
      rw [ReindexTransfer.reFin_val, KOneLeviProjection.cast_castAdd_eq_index_inl, KOneLeviProjection.cast_natAdd_eq_index_inr_rev, UnitaryLevelLeviImage.cmpUU_val_ix4]
      show ‖AutomorphicRepresentationsGL.ev u (fromBlocks k.val 0 0 (k⁻¹).valᴴ (Sum.inl a) (Sum.inr (Fin.rev b)))‖ < 1
      rw [fromBlocks_apply₁₂]; simp
  | right a =>
    cases j using Fin.addCases with
    | left b =>
      rw [ReindexTransfer.reFin_val, KOneLeviProjection.cast_natAdd_eq_index_inr_rev, KOneLeviProjection.cast_castAdd_eq_index_inl, UnitaryLevelLeviImage.cmpUU_val_ix4]
      show ‖AutomorphicRepresentationsGL.ev u (fromBlocks k.val 0 0 (k⁻¹).valᴴ (Sum.inr (Fin.rev a)) (Sum.inl b))‖ < 1
      rw [fromBlocks_apply₂₁]; simp
    | right b =>
      rw [ReindexTransfer.reFin_val, KOneLeviProjection.cast_natAdd_eq_index_inr_rev, KOneLeviProjection.cast_natAdd_eq_index_inr_rev, UnitaryLevelLeviImage.cmpUU_val_ix4]
      show ‖AutomorphicRepresentationsGL.ev u (fromBlocks k.val 0 0 (k⁻¹).valᴴ (Sum.inr (Fin.rev a)) (Sum.inr (Fin.rev b)))‖ < 1
      rw [fromBlocks_apply₂₂, conjTranspose_apply, star_lt]
      have hba : b < a := by rw [Fin.lt_def] at hij ⊢; simpa using hij
      have := h2 (Fin.rev b) (Fin.rev a) (Fin.rev_lt_rev.2 hba)
      rwa [← map_inv, BlockDiagonalLevel.cmp_ent] at this
theorem levi_mem_iwahori (u : Pl F) (k : GLa F Rank.r) (h1 : localComponentGL u k ∈ AutomorphicRepresentationsGL.Iw u Rank.r)
    (h2 : localComponentGL (UnitaryLift.cP u) k ∈ AutomorphicRepresentationsGL.Iw (UnitaryLift.cP u) Rank.r) : unitaryLocalComponent u (UnitaryLift.mH k) ∈ AutomorphicRepresentationsGL.Iw u (2 * Rank.r) := by
  rw [mem_iwahori_iff_reindex, AutomorphicCohomology.UnipotentTorusConjugation.memI]
  obtain ⟨a1, a2⟩ := AutomorphicCohomology.UnipotentTorusConjugation.memI.1 h1
  obtain ⟨c1, -⟩ := AutomorphicCohomology.UnipotentTorusConjugation.memI.1 h2
  obtain ⟨-, b2⟩ := AutomorphicCohomology.UnipotentTorusConjugation.memI.1 (inv_mem h2)
  refine ⟨fun i j => ⟨norm_cmpUU_mH_le_one u k (fun a b => (a1 a b).1) (fun a b => (c1 a b).2) i j, ?_⟩,
    fun i j hij => norm_cmpUU_mH_lt_one u k a2 b2 i j hij⟩
  rw [← map_inv, ← map_inv, ← map_inv]
  refine norm_cmpUU_mH_le_one u k⁻¹ (fun a b => ?_) (fun a b => ?_) i j
  · rw [map_inv]; exact (a1 a b).2
  · rw [map_inv, inv_inv]; exact (c1 a b).1
end IwahoriReindexLevi
namespace IwahoriReindexLevi
theorem kI : IwahoriGeneratorStatements.IwahoriLevelLeviImage := by
  intro _ F _ _ p _ S v pr hU hS hvS hvc hpr
  have cc : ∀ w : Pl F, UnitaryLift.cP (UnitaryLift.cP w) = w := fun w => AutomorphyLiftingStatement.cPl_cPl w
  have hSc : ∀ w, w ∉ S → UnitaryLift.cP w ∉ S := fun w hw hc => hw (by
    have := (hS _ hc).2
    rwa [cc] at this)
  apply le_antisymm
  · rintro _ ⟨g, hg, rfl⟩
    rw [IwahoriLevelDuality.mem_levI]
    intro u hu
    have hgv := (GluedUnitaryLevel.mem_unitaryLevel_iff (Λ := Ol p)).1 hg u hu
    by_cases h1 : u = v
    · subst h1; rw [IwahoriLevelDuality.unitaryIwahoriLevel_v] at hgv; rw [IwahoriLevelDuality.jIw_v]; exact siegelProjection_mem_iwahori₂ hpr _ g hgv
    by_cases h2 : u = UnitaryLift.cP v
    · subst h2; rw [IwahoriLevelDuality.unitaryIwahoriLevel_c] at hgv; rw [IwahoriLevelDuality.jIw_c]; exact siegelProjection_mem_iwahori₂ hpr _ g hgv
    rw [IwahoriLevelDuality.unitaryIwahoriLevel_off h1 h2] at hgv; rw [IwahoriLevelDuality.jIw_off h1 h2]; exact KOneLeviProjection.prK hpr u g hgv
  · intro k hk
    have hk' := IwahoriLevelDuality.mem_levI.1 hk
    have hmem : UnitaryLift.mH k ∈ siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := by
      show (UnitaryLift.mat (UnitaryLift.mH k)).toBlocks₂₁ = 0
      refine Matrix.ext fun i j => ?_
      show fromBlocks k.val 0 0 (k⁻¹).valᴴ (Sum.inr i) (Sum.inl j) = 0
      rw [fromBlocks_apply₂₁]; rfl
    refine ⟨⟨UnitaryLift.mH k, hmem⟩, ?_, ?_⟩
    · show UnitaryLift.mH k ∈ (AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S (UnitaryIwahoriStatements.unitaryIwahoriLevel v)).K
      rw [GluedUnitaryLevel.mem_unitaryLevel_iff]
      intro u hu
      by_cases h1 : u = v
      · subst h1; rw [IwahoriLevelDuality.unitaryIwahoriLevel_v]
        have a := hk' u hu; rw [IwahoriLevelDuality.jIw_v] at a
        have b := hk' (UnitaryLift.cP u) (hSc u hu); rw [IwahoriLevelDuality.jIw_c] at b
        exact levi_mem_iwahori u k a b
      by_cases h2 : u = UnitaryLift.cP v
      · subst h2; rw [IwahoriLevelDuality.unitaryIwahoriLevel_c]
        have a := hk' _ hu; rw [IwahoriLevelDuality.jIw_c] at a
        have b := hk' v hvS; rw [IwahoriLevelDuality.jIw_v] at b
        exact levi_mem_iwahori _ k a (by rw [cc]; exact b)
      have h1' : UnitaryLift.cP u ≠ v := fun e => h2 (by rw [← e, cc])
      have h2' : UnitaryLift.cP u ≠ UnitaryLift.cP v := fun e => h1 (by rw [← cc u, e, cc])
      rw [IwahoriLevelDuality.unitaryIwahoriLevel_off h1 h2]
      have a := hk' u hu; rw [IwahoriLevelDuality.jIw_off h1 h2] at a
      have b := hk' _ (hSc u hu); rw [IwahoriLevelDuality.jIw_off h1' h2'] at b
      have hkw := SymplecticTransfer.mem_integralGLSubgroup.1 a
      have hkc := SymplecticTransfer.mem_integralGLSubgroup.1 b
      rw [UnitaryLevelLeviImage.unitaryComponent_mem_integralGL_iff_norm_entries_le_one, ← map_inv]
      exact ⟨UnitaryLevelLeviImage.norm_ev_mat_mH_le_one u k hkw.1 hkc.2,
        UnitaryLevelLeviImage.norm_ev_mat_mH_le_one u k⁻¹ (by rw [map_inv]; exact hkw.2) (by rw [map_inv, inv_inv]; exact hkc.1)⟩
    · refine Units.ext (Matrix.ext fun i j => ?_)
      rw [hpr]
      show fromBlocks k.val 0 0 (k⁻¹).valᴴ (Sum.inl i) (Sum.inl j) = _
      rw [fromBlocks_apply₁₁]
end IwahoriReindexLevi
end WeightedShifting
end
end
section
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace IwahoriGeneratorSatakeRelation
theorem genI : IwahoriGeneratorStatements.SatakeRelationOnGenerator := by
  intro _ F _ _ p _ S v A B pr hU hS hovP hvS hvc hvp hA hB hpr x
  rcases x with x | k
  · exact SphericalGeneratorSatakeRelation.genS F p S v A B pr hU hS hovP hA hB hpr x
  · exact IwahoriReindexGenerator.genV F p S v A B pr hU hS hvS hvc hvp hA hB hpr k
end IwahoriGeneratorSatakeRelation
theorem iwahoriSiegelSatakeCompatibility_holds : UnitaryIwahoriStatements.IwahoriSiegelSatakeCompatibility := IwahoriSiegelSatakeAssembly.iwahoriSiegelSatakeCompatibility_of IwahoriReindexLevi.kI IwahoriGeneratorSatakeRelation.genI
end WeightedShifting
end
end
section
noncomputable section
namespace WeightedShifting
namespace EigenvalueExponentSums
open ShuffledRefinement

theorem rng_sum (N : ℂ) (k : ℕ) :
    ∑ i ∈ Finset.range k, ((N - 1) / 2 - (i : ℂ)) = k * (N - 1) / 2 - k * ((k : ℂ) - 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem rho_sum (N k : ℕ) (hk : k ≤ N) :
    ∑ i : Fin N, AutomorphicRepresentationsGL.rhoB N i * (((if (i : ℕ) < k then (1 : ℤ) else 0 : ℤ)) : ℂ) =
      k * ((N : ℂ) - 1) / 2 - k * ((k : ℂ) - 1) / 2 := by
  rw [← rng_sum]
  calc ∑ i : Fin N, AutomorphicRepresentationsGL.rhoB N i * (((if (i : ℕ) < k then (1 : ℤ) else 0 : ℤ)) : ℂ)
      = ∑ i : Fin N, (fun j : ℕ => if j < k then ((N : ℂ) - 1) / 2 - (j : ℂ) else 0) (i : ℕ) :=
        Finset.sum_congr rfl fun i _ => by simp only [AutomorphicRepresentationsGL.rhoB]; split_ifs <;> simp
    _ = ∑ j ∈ Finset.range N, (fun j : ℕ => if j < k then ((N : ℂ) - 1) / 2 - (j : ℂ) else 0) j :=
        Fin.sum_univ_eq_sum_range (fun j : ℕ => if j < k then ((N : ℂ) - 1) / 2 - (j : ℂ) else 0) N
    _ = _ := by
        rw [← Finset.sum_filter]
        congr 1
        ext j
        simp only [Finset.mem_filter, Finset.mem_range]
        omega

theorem uev_alp_eq_mul {E : Type} [Field E] [NumberField E] (w : AdelicSymplecticBasics.Pl E) (hq : (SymplecticTransfer.qv w : ℂ) ≠ 0) {a b : ℕ}
    (c : Finset (Fin (a + b))) (hc : c.card = a) (α₁ : Fin (2 * a) → ℂ) (α₂ : Fin (2 * b) → ℂ) (k : ℕ)
    (hk : k ≤ a + b) :
    NonPolarizableAndCovers.refinementEigenvalue w (shuffledRefinement₂ c hc α₁ α₂) (NonPolarizableAndCovers.fundamentalCoweight (2 * (a + b)) k) =
      (SymplecticTransfer.qv w : ℂ) ^ (((b * (c.filter fun x : Fin (a + b) => (x : ℕ) < k).card +
          a * (k - (c.filter fun x : Fin (a + b) => (x : ℕ) < k).card) : ℕ) : ℤ) -
        (((c.filter fun x : Fin (a + b) => (x : ℕ) < k).card *
          (k - (c.filter fun x : Fin (a + b) => (x : ℕ) < k).card) : ℕ) : ℤ)) *
      NonPolarizableAndCovers.refinementEigenvalue w α₁ (NonPolarizableAndCovers.fundamentalCoweight (2 * a) (c.filter fun x : Fin (a + b) => (x : ℕ) < k).card) *
      NonPolarizableAndCovers.refinementEigenvalue w α₂ (NonPolarizableAndCovers.fundamentalCoweight (2 * b) (k - (c.filter fun x : Fin (a + b) => (x : ℕ) < k).card)) := by
  have hk1 : (c.filter fun x : Fin (a + b) => (x : ℕ) < k).card ≤ k := by
    exact (Finset.card_le_card (Finset.filter_subset_filter (fun x : Fin (a + b) => (x : ℕ) < k)
      (Finset.subset_univ c))).trans (card_lt k hk).le
  have ha : (c.filter fun x : Fin (a + b) => (x : ℕ) < k).card ≤ a :=
    (Finset.card_le_card (Finset.filter_subset _ c)).trans hc.le
  have hb : k - (c.filter fun x : Fin (a + b) => (x : ℕ) < k).card ≤ b := by
    rw [← card_compl_lt c k hk]
    exact (Finset.card_le_card (Finset.filter_subset _ cᶜ)).trans (card_cc c hc).le
  simp only [NonPolarizableAndCovers.refinementEigenvalue, NonPolarizableAndCovers.fundamentalCoweight]
  rw [RefinementOmegaProduct.prod_shuffledRefinement_pow c hc α₁ α₂ k hk, rho_sum _ _ (by omega), rho_sum _ _ (by omega), rho_sum _ _ (by omega)]
  generalize (c.filter fun x : Fin (a + b) => (x : ℕ) < k).card = m at *
  have hA : (k : ℂ) * (((2 * (a + b) : ℕ) : ℂ) - 1) / 2 - k * ((k : ℂ) - 1) / 2 =
      (((((b * m + a * (k - m) : ℕ) : ℤ) - ((m * (k - m) : ℕ) : ℤ)) : ℤ) : ℂ) +
      ((m : ℂ) * (((2 * a : ℕ) : ℂ) - 1) / 2 - m * ((m : ℂ) - 1) / 2) +
      (((k - m : ℕ) : ℂ) * (((2 * b : ℕ) : ℂ) - 1) / 2 - ((k - m : ℕ) : ℂ) * (((k - m : ℕ) : ℂ) - 1) / 2) := by
    push_cast [Nat.cast_sub hk1]
    ring
  rw [hA, Complex.cpow_add _ _ hq, Complex.cpow_add _ _ hq, Complex.cpow_intCast]
  ring
end EigenvalueExponentSums
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryCusps.Face (sPlus)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace UOperatorEvaluation
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime]

theorem ev_inl (a b : ℕ) (S : Finset (Pl F)) (v : Pl F) (c : Finset (Fin (a + b)))
    (b₁ : UnitaryTraceFormula.Ix (2 * a) (sPlus S v) → Ol p) (u₁ : Fin (a + 1) → Ol p)
    (b₂ : UnitaryTraceFormula.Ix (2 * b) (sPlus S v) → Ol p) (u₂ : Fin (b + 1) → Ol p) (i : UnitaryTraceFormula.Ix (2 * (a + b)) (sPlus S v)) :
    MvPolynomial.eval (Sum.elim (Sum.elim b₁ u₁) (Sum.elim b₂ u₂)) (IwahoriLeviStatements.iwahoriLeviRestriction p a b S v c (X (Sum.inl i))) =
      MvPolynomial.eval (Sum.elim b₁ b₂) (ProductHeckeRing.dlt p a b (sPlus S v) (X i)) := by
  simp only [IwahoriLeviStatements.iwahoriLeviRestriction, aeval_X, Sum.elim_inl, eval_rename]
  have e : (Sum.elim (Sum.elim b₁ u₁) (Sum.elim b₂ u₂) ∘ Sum.map Sum.inl Sum.inl) = Sum.elim b₁ b₂ := by
    funext z
    rcases z with z | z <;> rfl
  rw [e]

theorem eval_uU_eq (n : ℕ) (S : Finset (Pl F)) (v : Pl F) (bb : UnitaryTraceFormula.Ix (2 * n) (sPlus S v) → Ol p)
    (u : Fin (n + 1) → Ol p) (k : ℕ) (hk : k < n + 1) :
    MvPolynomial.eval (Sum.elim bb u) (IwahoriLeviStatements.uU p n S v k) = u ⟨k, hk⟩ := by
  simp [IwahoriLeviStatements.uU, hk]

theorem kOne_le (a b : ℕ) (c : Finset (Fin (a + b))) (hc : c.card = a) (k : ℕ) : IwahoriLeviStatements.kOne c k ≤ a :=
  (Finset.card_le_card (Finset.filter_subset _ c)).trans hc.le

theorem kTwo_le (a b : ℕ) (c : Finset (Fin (a + b))) (hc : c.card = a) (k : ℕ) (hk : k ≤ a + b) :
    k - IwahoriLeviStatements.kOne c k ≤ b := by
  unfold IwahoriLeviStatements.kOne
  rw [← ShuffledRefinement.card_compl_lt c k hk]
  exact (Finset.card_le_card (Finset.filter_subset _ cᶜ)).trans (ShuffledRefinement.card_cc c hc).le

theorem kOne_lt (a b : ℕ) (c : Finset (Fin (a + b))) (hc : c.card = a) (k : Fin (a + b + 1)) :
    IwahoriLeviStatements.kOne c k < a + 1 := Nat.lt_succ_of_le (kOne_le a b c hc k)

theorem kTwo_lt (a b : ℕ) (c : Finset (Fin (a + b))) (hc : c.card = a) (k : Fin (a + b + 1)) :
    (k : ℕ) - IwahoriLeviStatements.kOne c k < b + 1 := Nat.lt_succ_of_le (kTwo_le a b c hc k (Nat.lt_succ_iff.1 k.isLt))

theorem ev_inr (a b : ℕ) (S : Finset (Pl F)) (v : Pl F) (c : Finset (Fin (a + b))) (hc : c.card = a)
    (b₁ : UnitaryTraceFormula.Ix (2 * a) (sPlus S v) → Ol p) (u₁ : Fin (a + 1) → Ol p)
    (b₂ : UnitaryTraceFormula.Ix (2 * b) (sPlus S v) → Ol p) (u₂ : Fin (b + 1) → Ol p) (k : Fin (a + b + 1)) :
    MvPolynomial.eval (Sum.elim (Sum.elim b₁ u₁) (Sum.elim b₂ u₂)) (IwahoriLeviStatements.iwahoriLeviRestriction p a b S v c (X (Sum.inr k))) =
      (((qu p v : (Ol p)ˣ) ^ (((b * IwahoriLeviStatements.kOne c k + a * (k - IwahoriLeviStatements.kOne c k) : ℕ) : ℤ) -
        ((IwahoriLeviStatements.kOne c k * (k - IwahoriLeviStatements.kOne c k) : ℕ) : ℤ)) : (Ol p)ˣ) : Ol p) *
      u₁ ⟨IwahoriLeviStatements.kOne c k, kOne_lt a b c hc k⟩ * u₂ ⟨k - IwahoriLeviStatements.kOne c k, kTwo_lt a b c hc k⟩ := by
  simp only [IwahoriLeviStatements.iwahoriLeviRestriction, aeval_X, Sum.elim_inr, map_mul, eval_C, eval_rename, Sum.elim_comp_inl,
    Sum.elim_comp_inr]
  rw [eval_uU_eq, eval_uU_eq]
end UOperatorEvaluation
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryCusps.Face (sPlus)
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace NilpotentBlockSum

theorem blk_sub_one {m n : ℕ} {A : Type} [CommRing A] (M : Matrix (Fin m) (Fin m) A)
    (U : Matrix (Fin n) (Fin n) A) : BlockSumRepresentations.finBlockDiag M U - 1 = BlockSumRepresentations.finBlockDiag (M - 1) (U - 1) := by
  rw [show (1 : Matrix (Fin (m + n)) (Fin (m + n)) A) = BlockSumRepresentations.finBlockDiag 1 1 from BlockSumRepresentations.finBlockDiag_one.symm]
  simp only [BlockSumRepresentations.finBlockDiag, Matrix.reindex_apply]
  ext i j
  simp only [Matrix.sub_apply, Matrix.submatrix_apply]
  generalize finSumFinEquiv.symm i = x
  generalize finSumFinEquiv.symm j = y
  rcases x with x | x <;> rcases y with y | y <;> simp

theorem blk_pow {m n : ℕ} {A : Type} [CommRing A] (M : Matrix (Fin m) (Fin m) A)
    (U : Matrix (Fin n) (Fin n) A) (k : ℕ) : BlockSumRepresentations.finBlockDiag M U ^ k = BlockSumRepresentations.finBlockDiag (M ^ k) (U ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; exact BlockSumRepresentations.finBlockDiag_one.symm
  | succ k ih => rw [pow_succ, ih, BlockSumRepresentations.finBlockDiag_mul, pow_succ, pow_succ]

theorem nil_blk {m n : ℕ} {A : Type} [CommRing A] {M : Matrix (Fin m) (Fin m) A}
    {U : Matrix (Fin n) (Fin n) A} (h1 : IsNilpotent (M - 1)) (h2 : IsNilpotent (U - 1)) :
    IsNilpotent (BlockSumRepresentations.finBlockDiag M U - 1) := by
  obtain ⟨k₁, e1⟩ := h1
  obtain ⟨k₂, e2⟩ := h2
  refine ⟨k₁ + k₂, ?_⟩
  rw [blk_sub_one, blk_pow, pow_add, e1, zero_mul, pow_add, e2, mul_zero]
  simp [BlockSumRepresentations.finBlockDiag]

variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ)

theorem rep_sum (hcyc : CyclotomicTwistStatements.Cyc) (E₀ : Fld) (a b N : ℕ) (hN : 2 * a + 2 * b = N) (S : Finset (Pl F))
    (v : Pl F) (hp : UnitaryTraceFormula.ovP F p ⊆ S) (hv : v ∉ S) (x₁ : IwahoriRefinedGaloisPoint p ι E₀ a S v) (x₂ : IwahoriRefinedGaloisPoint p ι E₀ b S v)
    (L : Pl F → Multiset ℂ)
    (hL : ∀ w, UnitaryTraceFormula.NormalizedHeckePolynomial N w (L w) = UnitaryTraceFormula.NormalizedHeckePolynomial (2 * a) w ((x₁.lam w).map (· * (SymplecticTransfer.qv w : ℂ) ^ (b : ℤ))) *
      UnitaryTraceFormula.NormalizedHeckePolynomial (2 * b) w ((x₂.lam w).map (· * (SymplecticTransfer.qv w : ℂ) ^ (a : ℤ))))
    (M : Multiset ℂ)
    (hM : UnitaryTraceFormula.NormalizedHeckePolynomial N v M = UnitaryTraceFormula.NormalizedHeckePolynomial (2 * a) v ((Finset.univ.val.map x₁.α).map (· * (SymplecticTransfer.qv v : ℂ) ^ (b : ℤ))) *
      UnitaryTraceFormula.NormalizedHeckePolynomial (2 * b) v ((Finset.univ.val.map x₂.α).map (· * (SymplecticTransfer.qv v : ℂ) ^ (a : ℤ)))) :
    ∃ r : Rep N (Ol p), UnitaryTraceFormula.AtS ι E₀ (sPlus S v : Set (Pl F)) L r ∧
      (∀ (o : UnitarySimilitudeShimura.Over F v) φ, IsFrob F o.P φ → (AutomorphyLiftingStatement.gen r φ⁻¹).val.charpoly.map ι.toRingHom = UnitaryTraceFormula.NormalizedHeckePolynomial N v M) ∧
      ∀ (o : UnitarySimilitudeShimura.Over F v), ∀ s ∈ Ine o.P ⊓ Gal F, IsNilpotent ((AutomorphyLiftingStatement.gen r s).val - 1) := by
  subst hN
  obtain ⟨c₁, hc₁, fc₁⟩ := hcyc F p ι (b : ℤ)
  obtain ⟨c₂, hc₂, fc₂⟩ := hcyc F p ι (a : ℤ)
  have hvp : v ∉ UnitaryTraceFormula.ovP F p := fun h => hv (hp h)
  have hsp : ∀ w, w ∉ (sPlus S v : Set (Pl F)) → w ∉ UnitaryTraceFormula.ovP F p := fun w hw h =>
    hw (Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hp h))))
  have t₁ := TwistedUnipotentInertia.tw_at ι x₁.at' hc₁ (fun w o hw _ => fc₁ w o (hsp w hw))
  have t₂ := TwistedUnipotentInertia.tw_at ι x₂.at' hc₂ (fun w o hw _ => fc₂ w o (hsp w hw))
  refine ⟨BlockSumRepresentations.repBlockSum₂ (TensorProductLifting.tw x₁.r (TwistedUnipotentInertia.th c₁)) (TensorProductLifting.tw x₂.r (TwistedUnipotentInertia.th c₂)),
    BlockSumRepresentations.atS_blockSum t₁ t₂ hL, fun o φ hφ => ?_, fun o s hs => ?_⟩
  · rw [BlockSumRepresentations.genericFibre_repBlockSum, BlockSumRepresentations.charpoly_finBlockDiag, Polynomial.map_mul, hM]
    have e1 : (AutomorphyLiftingStatement.gen x₁.r φ⁻¹).val.charpoly.map ι.toRingHom = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol ((Finset.univ.val.map x₁.α).map
        ((SymplecticTransfer.qv v : ℂ) ^ ((((2 * a : ℕ) : ℂ) - 1) / 2) * ·)) := by
      rw [x₁.frob o φ hφ]; exact UnitaryTraceFormula.HeckePolynomialLimits.HP_map _ _ _
    have e2 : (AutomorphyLiftingStatement.gen x₂.r φ⁻¹).val.charpoly.map ι.toRingHom = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol ((Finset.univ.val.map x₂.α).map
        ((SymplecticTransfer.qv v : ℂ) ^ ((((2 * b : ℕ) : ℂ) - 1) / 2) * ·)) := by
      rw [x₂.frob o φ hφ]; exact UnitaryTraceFormula.HeckePolynomialLimits.HP_map _ _ _
    rw [TwistedUnipotentInertia.tw_frob ι (fc₁ v o hvp) hφ e1, TwistedUnipotentInertia.tw_frob ι (fc₂ v o hvp) hφ e2, UnitaryTraceFormula.HeckePolynomialLimits.HP_map,
      UnitaryTraceFormula.HeckePolynomialLimits.HP_map]
    change AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol _ * AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol _ = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol _ * AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol _
    congr 2 <;> simp only [Multiset.map_map, Function.comp_def] <;>
      exact Multiset.map_congr rfl fun z _ => by ring
  · rw [BlockSumRepresentations.genericFibre_repBlockSum]
    exact nil_blk (TwistedUnipotentInertia.tw_nil ι (fc₁ v o hvp) hs (x₁.uni o s hs))
      (TwistedUnipotentInertia.tw_nil ι (fc₂ v o hvp) hs (x₂.uni o s hs))
end NilpotentBlockSum
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryCusps.Face (sPlus)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace IwahoriPointSum

theorem map_univ_eq_sum_singleton {n : ℕ} (f : Fin n → ℂ) : Finset.univ.val.map f = ∑ i, ({f i} : Multiset ℂ) := by
  conv_lhs => rw [← Multiset.sum_map_singleton (Finset.univ.val.map f)]
  rw [Multiset.map_map]
  rfl

theorem multiset_map_alp {a b : ℕ} (c : Finset (Fin (a + b))) (hc : c.card = a) (α₁ : Fin (2 * a) → ℂ)
    (α₂ : Fin (2 * b) → ℂ) : Finset.univ.val.map (ShuffledRefinement.shuffledRefinement₂ c hc α₁ α₂) =
      Finset.univ.val.map α₁ + Finset.univ.val.map α₂ := by
  have h := ShuffledRefinement.prod_comp_alp c hc α₁ α₂ (M := Multiplicative (Multiset ℂ))
    (fun z => Multiplicative.ofAdd ({z} : Multiset ℂ))
  rw [← ofAdd_sum, ← ofAdd_sum, ← ofAdd_sum, ← ofAdd_add] at h
  rw [map_univ_eq_sum_singleton, map_univ_eq_sum_singleton, map_univ_eq_sum_singleton]
  exact Multiplicative.ofAdd.injective h

theorem ptSumI_of (hcyc : CyclotomicTwistStatements.Cyc) : PtSumI := by
  intro F _ _ p _ ι E₀ a b S v ha hb hS hp hv hcv c hcard x₁ x₂
  have hvp : v ∉ UnitaryTraceFormula.ovP F p := fun h => hv (hp h)
  have hp' : UnitaryTraceFormula.ovP F p ⊆ sPlus S v := fun w hw =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hp hw))
  have hq : (SymplecticTransfer.qv v : ℂ) ≠ 0 := by exact_mod_cast SymplecticTransfer.residueCard_ne_zero₄ v
  obtain ⟨r, hr, hfr, hun⟩ := NilpotentBlockSum.rep_sum ι hcyc E₀ a b (2 * (a + b)) (by ring) S v hp hv x₁ x₂
    (fun w => x₁.lam w + x₂.lam w) (fun w => ElementarySymmetricSum.hp_sum w a b _ _)
    (Finset.univ.val.map (ShuffledRefinement.shuffledRefinement₂ c hcard x₁.α x₂.α))
    (by rw [multiset_map_alp]; exact ElementarySymmetricSum.hp_sum v a b _ _)
  refine ⟨⟨⟨fun i => MvPolynomial.eval (Sum.elim x₁.b x₂.b) (ProductHeckeRing.dlt p a b (sPlus S v) (X i)),
    fun w => x₁.lam w + x₂.lam w, r,
    fun x => ⟨?_, HeckePolynomialSumEvaluation.toC_eval_dlt_eq_ev_add ι a b (sPlus S v) hp' x₁.b x₂.b x₁.lam x₂.lam x₁.ev x₂.ev x⟩, hr⟩,
    fun k => MvPolynomial.eval (Sum.elim (Sum.elim x₁.b x₁.u) (Sum.elim x₂.b x₂.u))
      (IwahoriLeviStatements.iwahoriLeviRestriction p a b S v c (X (Sum.inr k))),
    ShuffledRefinement.shuffledRefinement₂ c hcard x₁.α x₂.α, ShuffledRefinement.alp_ne_zero c hcard x₁.ne x₂.ne, ?_, hfr, hun⟩, ?_⟩
  · rw [Multiset.card_add, HeckePolynomialSumEvaluation.card_eq ι x₁.ev x.1.1 x.1.2, HeckePolynomialSumEvaluation.card_eq ι x₂.ev x.1.1 x.1.2]
    ring
  · intro k
    rw [UOperatorEvaluation.ev_inr a b S v c hcard]
    rw [← HeckePolynomialSumEvaluation.toComplex_apply₂ ι, map_mul, map_mul, HeckePolynomialSumEvaluation.toC_qu_zpow ι v hvp, HeckePolynomialSumEvaluation.toComplex_apply₂,
      HeckePolynomialSumEvaluation.toComplex_apply₂, x₁.refinementEigenvalue, x₂.refinementEigenvalue,
      EigenvalueExponentSums.uev_alp_eq_mul v hq c hcard x₁.α x₂.α k (Nat.lt_succ_iff.1 k.isLt)]
    rfl
  · intro i
    rcases i with i | k
    · rw [UOperatorEvaluation.ev_inl a b S v c]
      simp only [eval_X, Sum.elim_inl]
    · simp only [eval_X, Sum.elim_inr]
end IwahoriPointSum
theorem ptSumI_holds : PtSumI := IwahoriPointSum.ptSumI_of InverseCyclotomicCharacter.cyc
end WeightedShifting
end
end
section
open NumberField Matrix MeasureTheory
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AutomorphicRepresentationsGL SimpleTraceFormula SimpleTraceFormula.Iw
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace IwahoriEigenvalueRefinement
theorem exists_iwahori_refinement (E : CharactersWithLocalConditions.Fld) [NumberField E] (w : Pl E) (N K : ℕ) (ρ : Rp (GLv (Fin N) w)) (hN : 0 < N) (g : ρ.Good)
    (y : ρ.Y) (hy : y ∈ UnitaryBaseChange.fx ρ (AutomorphicRepresentationsGL.Iw w N)) (y0 : y ≠ 0) (c : ℕ → ℂ)
    (hc : ∀ k ≤ K, UnitaryBaseChange.hk ρ (AutomorphicRepresentationsGL.Iw w N) (SymplecticTransfer.tμ N w (NonPolarizableAndCovers.fundamentalCoweight N k)) y = c k • y) :
    ∃ α, NonPolarizableAndCovers.HasIwahoriEigenvector ρ α ∧ ∀ k ≤ K, k ≤ N → c k = NonPolarizableAndCovers.refinementEigenvalue w α (NonPolarizableAndCovers.fundamentalCoweight N k) := by
  let m : MeasurableSpace (GLv (Fin N) w) := borel _
  have : BorelSpace (GLv (Fin N) w) := ⟨rfl⟩
  have : LG (GLv (Fin N) w) := SimpleTraceFormula.locallyCompactGroup_generalLinear
  obtain ⟨μ, uμ⟩ := SimpleTraceFormula.exists_isTwoSidedHaarMeasure_generalLinear (v := w) (n := N)
  have O := SimpleTraceFormula.operatorDatum
  have hs := g.1
  have := fd_adm (LocalHarmonicAnalysis.admissible_of_smooth_irreducible_GL w ρ.π g.1 g.2) (I_open (v := w) (n := N))
  let y' : fx ρ.π (AutomorphicRepresentationsGL.Iw w N) := ⟨y, fun k hk => hy ⟨k, hk⟩⟩
  let W : Submodule ℂ (fx ρ.π (AutomorphicRepresentationsGL.Iw w N)) := ⨅ (k : ℕ) (_ : k ≤ K ∧ k ≤ N),
    Module.End.eigenspace (IwahoriHeckeOperator₃ hs (NonPolarizableAndCovers.fundamentalCoweight N k)) (((qv w : ℂ) ^ SS' 0 (mu N) (mu N) (NonPolarizableAndCovers.fundamentalCoweight N k))⁻¹ * c k)
  have mW : ∀ x, x ∈ W ↔ ∀ k, k ≤ K ∧ k ≤ N → IwahoriHeckeOperator₃ hs (NonPolarizableAndCovers.fundamentalCoweight N k) x =
      (((qv w : ℂ) ^ SS' 0 (mu N) (mu N) (NonPolarizableAndCovers.fundamentalCoweight N k))⁻¹ * c k) • x := fun x => by
    simp only [W, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]
  have yW : y' ∈ W := (mW y').2 fun k hk => Subtype.ext (by
    have := NonPolarizableAndCovers.IwahoriCharacterEigenvector.hecke_eq_smul_iwahoriOperator μ O hs (NonPolarizableAndCovers.IwahoriFundamentalCoweightAntitone.fundamentalCoweight_antitone₂ N k) y'
    rw [hc k hk.1] at this
    rw [Submodule.coe_smul, mul_smul, show y'.1 = y from rfl, this, inv_smul_smul₀ (zpow_ne_zero _ q0)])
  obtain ⟨χ, x, xW, x0, hx⟩ := NonPolarizableAndCovers.CommutingJointCharacters.eig_sub (fun a : {a : Fin N → ℤ // Antitone a} => IwahoriHeckeOperator₃ hs a.1)
    (NonPolarizableAndCovers.IwahoriCharacterEigenvector.commute_iwahoriOperators hs) W (fun a x hx => (mW _).2 fun k hk => by
      show IwahoriHeckeOperator₃ hs (NonPolarizableAndCovers.fundamentalCoweight N k) (IwahoriHeckeOperator₃ hs a.1 x) = _ • IwahoriHeckeOperator₃ hs a.1 x
      rw [← Module.End.mul_apply, (NonPolarizableAndCovers.IwahoriCharacterEigenvector.commute_iwahoriOperators hs ⟨NonPolarizableAndCovers.fundamentalCoweight N k, NonPolarizableAndCovers.IwahoriFundamentalCoweightAntitone.fundamentalCoweight_antitone₂ N k⟩ a).eq,
        Module.End.mul_apply, (mW x).1 hx k hk, map_smul])
    y' yW (fun e => y0 (congrArg Subtype.val e))
  obtain ⟨α, hα, he⟩ := NonPolarizableAndCovers.IwahoriCharacterEigenvector.ev_of_char μ O hs x x0 χ hx
  refine ⟨α, hα, fun k hk hkN => ?_⟩
  have e2 : χ ⟨NonPolarizableAndCovers.fundamentalCoweight N k, NonPolarizableAndCovers.IwahoriFundamentalCoweightAntitone.fundamentalCoweight_antitone₂ N k⟩ = ((qv w : ℂ) ^ SS' 0 (mu N) (mu N) (NonPolarizableAndCovers.fundamentalCoweight N k))⁻¹ * c k :=
    smul_left_injective ℂ x0 ((hx ⟨NonPolarizableAndCovers.fundamentalCoweight N k, NonPolarizableAndCovers.IwahoriFundamentalCoweightAntitone.fundamentalCoweight_antitone₂ N k⟩).symm.trans ((mW x).1 xW k ⟨hk, hkN⟩))
  rw [← he ⟨NonPolarizableAndCovers.fundamentalCoweight N k, NonPolarizableAndCovers.IwahoriFundamentalCoweightAntitone.fundamentalCoweight_antitone₂ N k⟩, e2, mul_inv_cancel_left₀ (zpow_ne_zero _ q0)]
end IwahoriEigenvalueRefinement
theorem iwahoriEigenvectorGivesRefinement_holds [IwahoriModel.Rank] : IwahoriLiftingStatements.IwahoriEigenvectorGivesRefinement := fun _ _ E _ w N K ρ hN g y hy y0 c hc =>
  IwahoriEigenvalueRefinement.exists_iwahori_refinement E w N K ρ hN g y hy y0 c hc
end WeightedShifting
end
end
section
open scoped NumberField Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open IwahoriModel (Rank)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace WeightZeroCuspGaloisPointProof
theorem pol_gen (hP : EichlerShimuraIwahori.CharpolyFrobeniusIwahori) (k : Fld) [NumberField k] [IsCMField k] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ)
    (N : ℕ) (hN : 0 < N) (P : Cusp k (Fin N)) (r : Rep N (Ol p)) (h0 : P.IsRegularAlgebraicConjSelfDual) (h1 : IsRep (Gal k) r)
    (h2 : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (AutomorphyLiftingStatement.gen r))
    (h3 : ∀ᶠ w in cofinite, ∀ v : UnitarySimilitudeShimura.Over k w, UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r (UnitaryTraceFormula.NormalizedHeckePolynomial N w (AutomorphicTensorProduct.sat (P.loc w)))) :
    ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w) α, w ∉ UnitaryTraceFormula.ovP k p → cP w ≠ w → NonPolarizableAndCovers.HasIwahoriEigenvector (P.loc w) α →
      (∀ φ, IsFrob k v.P φ → (AutomorphyLiftingStatement.gen r φ⁻¹).val.charpoly.map ι.toRingHom = UnitaryTraceFormula.NormalizedHeckePolynomial N w (Finset.univ.val.map α)) ∧
      ∀ s ∈ Ine v.P ⊓ Gal k, IsNilpotent ((AutomorphyLiftingStatement.gen r s).val - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  exact hP k p ι n P r h0 h1 h2 h3
theorem pt_main [Rank] : IwahoriLiftingStatements.WeightZeroCuspGaloisPoint := by
  intro hG hP E _ _ p _ ι E₀ S Pi hp hc hs hsph
  have hN : 0 < 2 * Rank.r := by have := Rank.pos; omega
  have rc : Pi.IsRegularAlgebraicConjSelfDual := ⟨⟨_, hc.2.2⟩, hc.2.1⟩
  obtain ⟨r, h1, h2, -, h4⟩ := hG E p ι (2 * Rank.r) Pi hN rc
  have Lc := fun w (sph : (Pi.loc w).Sph) =>
    (UnitaryTraceFormula.localTraceProperties_holds UnitaryTraceFormula.os0 UnitaryTraceFormula.hL0 E (2 * Rank.r) w hN (Pi.loc w) (LocalHarmonicAnalysis.locAll.1 E _ Pi w).1.1).2.2.2.2.2.2.2 sph
  have nov : ∀ w, w ∉ S → w ∉ UnitaryTraceFormula.ovP E p := fun w hw q => hw (hp q)
  have key : ∀ i : UnitaryTraceFormula.Ix (2 * Rank.r) S, ∃ b : Ol p,
      ι (b : Ql p) = UnitaryTraceFormula.ev i.1.1 (2 * Rank.r) i.2 (AutomorphicTensorProduct.sat (Pi.loc i.1.1)) :=
    fun i => AutomorphicCohomology.HeckeEigenvalueIntegrality.ldpInt E p ι _ r i.1.1 _ (nov _ i.1.2.1) (Lc _ (hsph _ i.1.2.1)).1
      (fun v => h4 i.1.1 v (nov _ i.1.2.1) (hsph _ i.1.2.1)) i.2 (Nat.lt_succ_iff.1 i.2.2)
  choose b hb using key
  have hcof : ∀ᶠ w in cofinite, ∀ v : UnitarySimilitudeShimura.Over E w,
      UnitarySimilitudeShimura.HasFrobeniusCharpoly ι E v.P r (UnitaryTraceFormula.NormalizedHeckePolynomial (2 * Rank.r) w (AutomorphicTensorProduct.sat (Pi.loc w))) :=
    Filter.eventually_cofinite.2 (S.finite_toSet.subset fun w hw => by
      by_contra h
      exact hw fun v => h4 w v (nov w h) (hsph w h))
  refine ⟨⟨b, fun w => AutomorphicTensorProduct.sat (Pi.loc w), r, fun x => ⟨(Lc _ (hsph _ x.1.2.1)).1, hb x⟩,
    ⟨h1, h2, fun w v hw _ => h4 w v (nov w hw) (hsph w hw)⟩⟩, fun i y hy => ?_,
    fun w o α hw hcw hα => pol_gen hP E p ι _ hN Pi r rc h1 h2 hcof w o α hw hcw hα⟩
  have hf : (UnitaryTraceComparison.dc (SymplecticTransfer.IntegralGLSubgroup i.1.1 (Fin (2 * Rank.r))) (UnitaryTraceFormula.tk i.1.1 (2 * Rank.r) i.2)).Finite :=
    (UnitaryTraceFormula.hL0 UnitaryTraceFormula.os0 E i.1.1 _ (UnitaryTraceFormula.tk i.1.1 _ i.2)).1
  rw [AutomorphicCohomology.TypeVectorHeckePoint.complexify_eq_mapRingHom, AutomorphicCohomology.TypeVectorHeckePoint.map_dbl ι _ _ hf, AutomorphicCohomology.DoubleCosetOrbitIsotypic.act_dbl _ _ _ hf,
    (Lc _ (hsph _ i.1.2.1)).2.2.2.2.1 y ((Representation.mem_invariants _ _).2 fun u => hy u u.2) i.2
      (Nat.lt_succ_iff.1 i.2.2)]
  show _ = ι (b i : Ql p) • y
  rw [hb i]
end WeightZeroCuspGaloisPointProof
theorem weightZeroCuspGaloisPoint_holds [IwahoriModel.Rank] : IwahoriLiftingStatements.WeightZeroCuspGaloisPoint := WeightZeroCuspGaloisPointProof.pt_main
end WeightedShifting
end
end
section
namespace WeightedShifting
section
variable [IwahoriModel.Rank]
example : IwahoriLiftingStatements.IwahoriDoubleCosetOperatorEq := iwahoriDoubleCosetOperatorEq_holds
example : IwahoriLiftingStatements.NatEqUnitMulPrimePow := crSat_holds
example : IwahoriLiftingStatements.FinitelyManyRefinements := finitelyManyRefinements_holds
example : IwahoriLiftingStatements.IwahoriMapsToConjugateIwahori := iwahoriMapsToConjugateIwahori_holds
example : IwahoriLiftingStatements.PlaceOverAndFrobeniusExist := placeOverAndFrobeniusExist_holds
example : IwahoriLiftingStatements.WeightZeroCuspGaloisPoint := weightZeroCuspGaloisPoint_holds
example : IwahoriLiftingStatements.RefinementEigenvaluesIntegral := refinementEigenvaluesIntegral_holds
example : IwahoriLiftingStatements.SphericalVectorsAtMostLine := sphericalVectorsAtMostLine_holds
example : IwahoriLiftingStatements.IwahoriEigenvectorGivesRefinement := iwahoriEigenvectorGivesRefinement_holds
end
end WeightedShifting
end
section
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
theorem iwahoriLevelLiftingOfInputs_of (hGen : ∀ [IwahoriModel.Rank], IwahoriLiftingStatements.GenericElementAndOperatorSupport) (hDec : ∀ [IwahoriModel.Rank], IwahoriLiftingStatements.DecompositionForSubsetOfPlaces)
    (hIso : ∀ [IwahoriModel.Rank], IwahoriLiftingStatements.IsotypicVectorsLevelFixed) (hIwC : ∀ [IwahoriModel.Rank], IwahoriLiftingStatements.IwahoriMapsToConjugateIwahori) (hProjectiveLineFourPlaces : ∀ [IwahoriModel.Rank], IwahoriLiftingStatements.SphericalVectorsAtMostLine)
    (hPt : ∀ [IwahoriModel.Rank], IwahoriLiftingStatements.WeightZeroCuspGaloisPoint) (hOv : ∀ [IwahoriModel.Rank], IwahoriLiftingStatements.PlaceOverAndFrobeniusExist) (hFin : ∀ [IwahoriModel.Rank], IwahoriLiftingStatements.FinitelyManyRefinements)
    (hInt : ∀ [IwahoriModel.Rank], IwahoriLiftingStatements.RefinementEigenvaluesIntegral) (hRef : ∀ [IwahoriModel.Rank], IwahoriLiftingStatements.IwahoriEigenvectorGivesRefinement) (hHk : ∀ [IwahoriModel.Rank], IwahoriLiftingStatements.IwahoriDoubleCosetOperatorEq)
    (hSat : ∀ [IwahoriModel.Rank], IwahoriLiftingStatements.NatEqUnitMulPrimePow) : IwahoriLevelLiftingOfInputs := by
  intro hIwD hPZ hPol hIwL hGal hPart _ hLoc hLN
  exact EigenformLift.lift_of hIwD hPZ hPol hIwL hGal hPart hLoc hLN hGen hDec hIso hIwC hProjectiveLineFourPlaces hPt hOv hFin hInt hRef hHk hSat
theorem iwahoriLevelLiftingOfInputs_holds : IwahoriLevelLiftingOfInputs :=
  iwahoriLevelLiftingOfInputs_of GenericElementSupport.crGen PlaceSubsetDecomposition.crDec IsotypicFixedVectors₂.crIso iwahoriMapsToConjugateIwahori_holds sphericalVectorsAtMostLine_holds weightZeroCuspGaloisPoint_holds placeOverAndFrobeniusExist_holds finitelyManyRefinements_holds
    refinementEigenvaluesIntegral_holds iwahoriEigenvectorGivesRefinement_holds iwahoriDoubleCosetOperatorEq_holds crSat_holds
end WeightedShifting
end
end
section
namespace WeightedShifting
theorem iwahoriLevelLifting_of (hP : EichlerShimuraIwahori.CharpolyFrobeniusIwahori) [IwahoriModel.Rank] : IwahoriLevelLifting :=
  iwahoriLevelLiftingOfInputs_holds iwDim_holds polZ_holds hP NonPolarizableAndCovers.iwLoc UnitaryTraceFormula.Top.galW IntegralDuality.unitarySPartExists_holds IwahoriModel.VC.localUnitaryEmbedding_exists
    (AutomorphicCohomology.liftN'_of IwahoriModel.VC.localUnitaryEmbedding_exists
      (AutomorphicCohomology.lifts_of NearbyCycles.vanishing IntegralDuality.finTop_holds IntegralDuality.finPres_holds IntegralDuality.baseCh_holds UnitaryTraceFormula.Top.galW).2.1)
theorem iwahoriCuspGaloisRepresentation_main (hP : EichlerShimuraIwahori.CharpolyFrobeniusIwahori) : IwahoriCuspGaloisRepresentation :=
  iwahoriCuspGaloisRepresentation_of (fun [IwahoriModel.Rank] => NearbyCycles.vanishing) iwahoriSiegelSatakeCompatibility_holds (fun [IwahoriModel.Rank] => iwahoriLevelLifting_of hP) ptSumI_holds iwahoriRefinementLimits_holds
end WeightedShifting
end
