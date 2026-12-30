import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.Defs
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.ArtinCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.HeckeCharacter
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrimeDegreePlaces
import Gln.Functoriality.SmallRank.EllipticCurves.RealJInvariant.QuadraticCharacter
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.GaloisRepresentations.Polarisable.Main
import Gln.Functoriality.SmallRank.TraceFormula.TwistedSpectralSide.DeterminantTwists
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.PoleCounts
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.TransposeSemisimple
section
open scoped NumberField Classical
open NumberField
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
namespace RegularAlgebraicWeight
open DworkFamily.St
open World St
def chG {F : Fld} (η : AbsGaloisRat → ℂˣ) (hm : ∀ a ∈ CharactersWithLocalConditions.Gal F, ∀ b ∈ CharactersWithLocalConditions.Gal F, η (a * b) = η a * η b) : CharactersWithLocalConditions.Gal F →* ℂˣ where
  toFun g := η g
  map_one' := by
    have := hm 1 (one_mem _) 1 (one_mem _)
    rw [mul_one] at this
    exact (mul_eq_left.1 this.symm)
  map_mul' a b := hm a a.2 b b.2
theorem artin_exists_hecke_unitary_constant_sign (B : Basic) {F : Fld} [NumberField F] (η : AbsGaloisRat → ℂˣ)
    (hm : ∀ a ∈ CharactersWithLocalConditions.Gal F, ∀ b ∈ CharactersWithLocalConditions.Gal F, η (a * b) = η a * η b) (N : Fld) (fN : IsFiniteOverRat N)
    (hN : ∀ g ∈ CharactersWithLocalConditions.Gal N, η g = 1) (hcc : ∀ c c', IsComplexConjugationElement c → IsComplexConjugationElement c' → η c = η c') :
    ∃ ω : AutomorphicRepresentationsGL.Hecke F, Continuous (chG η hm) ∧ AutomorphicRepresentationsGL.IsArt (chG η hm) ω ∧ (∀ x, ‖(ω.χ x : ℂ)‖ = 1) ∧
      ∃ s : ℂ, ∀ v, ((ω.re v (-1) : ℂˣ) : ℂ) = s := by
  have hc : Continuous (chG η hm) := AutomorphicRepresentationsGL.cont_fin fN fun g hg => hN g hg
  obtain ⟨ω, a⟩ := AutomorphicRepresentationsGL.exists_artin_heckeCharacter ClassFieldsTheory.classFieldTheory_of_reciprocity hc
  obtain ⟨r, r0, hr⟩ := AutomorphicRepresentationsGL.finOrd (χ := chG η hm) fN fun g hg => hN g hg
  have e := AutomorphicRepresentationsGL.IsArt.pow hc a r hr
  obtain ⟨c₀, hc₀⟩ := B.cm.1
  refine ⟨ω, hc, a, fun x => Complex.norm_eq_one_of_pow_eq_one
    (by rw [← Units.val_pow_eq_pow_val, e x, Units.val_one]) r0.ne', (η c₀ : ℂ), fun v => ?_⟩
  obtain ⟨c, hcv⟩ := AutomorphicRepresentationsGL.exists_conjAt F v.1
  have cm := AutomorphicRepresentationsGL.conjAt_mem v.2 hcv
  rw [(AutomorphicRepresentationsGL.IsArt.re ClassFieldsTheory.classFieldTheory_of_reciprocity hc a v).1 ⟨c, cm⟩ hcv]
  show ((η c : ℂˣ) : ℂ) = η c₀
  obtain ⟨φ, -, hφ⟩ := hcv
  rw [hcc c c₀ ⟨φ, hφ⟩ hc₀]
theorem frob_data (B : Basic) {E : Fld} [NumberField E] {χ : CharactersWithLocalConditions.Gal E →* ℂˣ} {ω : AutomorphicRepresentationsGL.Hecke E} (hc : Continuous χ)
    (a : AutomorphicRepresentationsGL.IsArt χ ω) (N : Fld) (fN : IsFiniteOverRat N) (h : ∀ g : CharactersWithLocalConditions.Gal E, (g : AbsGaloisRat) ∈ CharactersWithLocalConditions.Gal N → χ g = 1) :
    AEv fun P => ∀ hP : P.IsMaximal, ω.Unr (WeilDeligneTheory.ptP E inferInstance P hP).v ∧ ∀ f (hf : IsFrob E P f),
      ((ω.loc (WeilDeligneTheory.ptP E inferInstance P hP).v (SymplecticTransfer.unif _) : ℂˣ) : ℂ) = χ ⟨f⁻¹, inv_mem hf.1⟩ := by
  obtain ⟨S, hS⟩ := (B.frob N fN).2.1
  refine ⟨S, fun P hP hO hP' => ?_⟩
  have hI : Ine P ≤ Gal N := (hS P hP hO).1
  have hin : ∀ g : CharactersWithLocalConditions.Gal E, (g : AbsGaloisRat) ∈ CharactersWithLocalConditions.Ine P → χ g = 1 := fun g hg => h g (hI hg)
  refine ⟨TotallyRealModularity.QuadraticExtensionCharacter.unr hc a hP' hin, fun f hf => ?_⟩
  have := UnitaryConverseTheorem.SolubleBaseChangeInduction.IsobaricSumExponents.val_unif hc a h hP' (fun g hg => hI hg.1) (φ := ⟨f, hf.1⟩) hf
  exact this
theorem heckeTR (B : Basic) : HeckeTR := by
  intro k _ _ η hη
  obtain ⟨hm0, ⟨N, fN, kN, hN⟩, hcc⟩ := hη
  have hle : Gal k ≤ GalP k := le_sup_left
  have hm : ∀ a ∈ CharactersWithLocalConditions.Gal k, ∀ b ∈ CharactersWithLocalConditions.Gal k, η (a * b) = η a * η b := fun a ha b hb => hm0 a (hle ha) b (hle hb)
  obtain ⟨ω, hc, a, u, s, hs⟩ := artin_exists_hecke_unitary_constant_sign B η hm N fN hN hcc
  refine ⟨ω, u, ⟨s, hs⟩, ?_⟩
  obtain ⟨S, hS⟩ := frob_data B hc a N fN fun g hg => hN g hg
  exact ⟨S, fun P hP hO hP' => ⟨(hS P hP hO hP').1, fun f hf => (hS P hP hO hP').2 f hf⟩⟩
theorem gal_maximalReal_le_galP (B : Basic) {k : Fld} [NumberField k] [IsCMField k] : Gal (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp k) ≤ GalP k := by
  intro g hg
  by_cases gk : g ∈ Gal k
  · exact Subgroup.mem_sup_left gk
  obtain ⟨c, hc⟩ := B.cm.1
  have cF : c ∈ Gal (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp k) :=
    ((B.cm.2.2.2.2 (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp k) inferInstance).2.1.1 ⟨inferInstance, inferInstance⟩) c hc
  have ck : c ∉ Gal k := ((B.cm.2.2.2.2 k inferInstance).2.2.1.1 ⟨inferInstance, inferInstance⟩).2 c hc
  have h2 : ((Gal k).subgroupOf (Gal (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp k))).index = 2 := AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.relIndex_gal_realSubfield_eq_two k
  have gc := (Subgroup.mul_mem_iff_of_index_two h2 (a := ⟨g, hg⟩) (b := ⟨c, cF⟩)).2
    (iff_of_false (by simpa [Subgroup.mem_subgroupOf] using gk) (by simpa [Subgroup.mem_subgroupOf] using ck))
  rw [Subgroup.mem_subgroupOf] at gc
  have e : g = (g * c) * c⁻¹ := by group
  rw [e]
  exact mul_mem (Subgroup.mem_sup_left gc) (Subgroup.mem_sup_right (inv_mem (Subgroup.subset_closure hc)))
theorem heckeCM (B : Basic) : HeckeCM := by
  intro k _ _ η hη
  obtain ⟨hm0, ⟨N, fN, kN, hN⟩, hcc⟩ := hη
  have hm : ∀ a ∈ CharactersWithLocalConditions.Gal (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp k), ∀ b ∈ CharactersWithLocalConditions.Gal (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp k), η (a * b) = η a * η b :=
    fun a ha b hb => hm0 a (gal_maximalReal_le_galP B ha) b (gal_maximalReal_le_galP B hb)
  obtain ⟨ω, hc, a, u, s, hs⟩ := artin_exists_hecke_unitary_constant_sign B η hm N fN hN hcc
  refine ⟨ω, u, ⟨s, hs⟩, ?_⟩
  have a' := AutomorphicTensorProduct.isArt_res (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.maximalRealSubfield_le₃ k) hc a
  have hc' := hc.comp (continuous_inclusion (CharactersWithLocalConditions.Gal_anti (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.maximalRealSubfield_le₃ k)))
  obtain ⟨S, hS⟩ := frob_data B hc' a' N fN fun g hg => hN g hg
  exact ⟨S, fun P hP hO hP' => ⟨(hS P hP hO hP').1, fun f hf => (hS P hP hO hP').2 f hf⟩⟩
end RegularAlgebraicWeight
end RegularReciprocity
end
end
section
open scoped NumberField Polynomial Classical
open NumberField Polynomial
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
namespace RegularAlgebraicWeight
open DworkFamily.St (Fld Zb Qb)
theorem infCard : InfCard := fun k _ N P hN τ => TwistedTraceFormula.S.IsobaricInfinityTypes.card_inf TwistedTraceFormula.S.twInf hN P τ
theorem unitaryCuspSphericalAE_holds : UnitaryCuspSphericalAE := fun k _ N P hN hU => BaseChangeAndInduction.UnitarityOfLifts.glob_sph BaseChangeAndInduction.Main.glob (AutomorphicTensorProduct.cf P hN)
theorem sgn_of {F : Fld} [NumberField F] (ω : AutomorphicRepresentationsGL.Hecke F) (s : ℂ) (hs : ∀ v, ((ω.re v (-1) : ℂˣ) : ℂ) = s) :
    ∃ ε : ℤ, ∀ v : AutomorphicRepresentationsGL.RP F, ω.re v (-1) = (-1) ^ ε := by
  by_cases hn : Nonempty (AutomorphicRepresentationsGL.RP F)
  · obtain ⟨w₀⟩ := hn
    have sq : (ω.re w₀ (-1)) ^ 2 = 1 := by
      rw [← map_pow]
      simp
    rcases AutomorphicRepresentationsGL.sq_eq_one_iff_of_ne_zero_unit sq with e1 | e1
    · exact ⟨0, fun w => Units.ext (by rw [hs, ← hs w₀, e1]; simp)⟩
    · exact ⟨1, fun w => Units.ext (by rw [hs, ← hs w₀, e1]; simp)⟩
  · exact ⟨0, fun w => (hn ⟨w⟩).elim⟩
theorem dualTw : DualTw := by
  intro k _ N P ω hN hU u H
  have I : AutomorphicTensorProduct.In := CyclicBaseChange.Top.inn
  have u1 : (P.dual.tw ω).Unitary := by
    obtain ⟨v⟩ : Nonempty (AutomorphicTensorProduct.Pl k) := inferInstance
    exact ((I.glob k N P.dual v hN).2.2.2.2.2.2.2.1 ω).2 u hU.dual
  refine PolarisedDeformation.kb2.cusp_injective_isobaric_singleton (BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂ k _ _ (PolarisedDeformation.kb2.unitary_isobaric_singleton₂ hN u1) (PolarisedDeformation.kb2.unitary_isobaric_singleton₂ hN hU) ?_)
  filter_upwards [H] with w hw
  obtain ⟨p1, t1, s3⟩ := hw
  have sd := BaseChangeAndInduction.UnitarityOfLifts.sat_dual I.glob I.exp P hN hU w p1
  have st := UnitaryTraceFormula.PolarisableRepresentation.sph_tw I hN hU.dual sd.1 t1
  simp only [AutomorphicTensorProduct.satI, Multiset.singleton_bind]
  show AutomorphicTensorProduct.sat ((P.dual.tw ω).loc w) = AutomorphicTensorProduct.sat (P.loc w)
  rw [st.2, sd.2, Multiset.map_map]
  conv_rhs => rw [s3]
  exact Multiset.map_congr rfl fun z _ => mul_comm _ _
theorem csdTw : ConjSelfDualUpToTwist := fun k _ _ N P ψ hN hU u H => UnitaryTraceFormula.GaloisRepBaseChangeInduction.rel_tw hN hU u H
theorem underC : UnderC := fun k _ _ c hc P w e => UnitarySimilitudeShimura.SemisimpleMatrixFamilies.under_c hc e
theorem coreTR : CoreTR := by
  intro k _ _ p _ ι N P e ω hN hU u ⟨s, hs⟩ hd hreg
  obtain ⟨ε, hε⟩ := sgn_of ω s hs
  obtain ⟨R, hR, hS, hF⟩ := UnitaryTraceFormula.PolarisableRepresentation.int_tr UnitaryTraceFormula.Top.galW ι hN hU hreg u hε hd
  exact ⟨R, hR, hS, fun w v hw hw' => hF w v hw hw'⟩
theorem coreCM : CoreCM := by
  intro k _ _ p _ ι N P e ω hN hU uω ⟨s, hs⟩ rel hreg
  have hk := AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.maximalRealSubfield_le₃ k
  have hre : ∀ τ, ∀ z ∈ P.inf τ, z.im = 0 := fun τ z hz => by
    obtain ⟨m, hm⟩ := (hreg τ).2.2 z hz
    have := congrArg Complex.im hm
    simpa using this
  have hne : ∀ τ, P.inf τ ≠ 0 := fun τ h0 => by
    have := (hreg τ).1
    rw [h0] at this
    simp_all
  have hp := UnitaryTraceFormula.GaloisRepBaseChangeInduction.pos_of hk hN uω rel hre hne
  obtain ⟨ε, hε⟩ := sgn_of ω s hs
  obtain ⟨θ, θu, θc, -, θr⟩ := UnitaryTraceFormula.theta hk (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.relIndex_gal_realSubfield_eq_two k) ω uω ε hε hp e ∅ (by simp)
  have hQ : (P.tw θ).IsRegularAlgebraicConjSelfDual := ⟨UnitaryTraceFormula.GaloisRepBaseChangeInduction.regularAlgebraic_twist_of_half_integral hreg θc, UnitaryTraceFormula.GaloisRepBaseChangeInduction.conj_twist_eq_dual hk rel θr⟩
  obtain ⟨R, hR, hS, hF⟩ := UnitaryTraceFormula.GaloisRepBaseChangeInduction.core UnitaryTraceFormula.Top.galW ι hN P hU θ θu e θc hQ
  refine ⟨R, hR, hS, fun w v hw hw' => ?_⟩
  have h := hF w v hw hw'
  have eq : UnitaryTraceFormula.GaloisRepBaseChangeInduction.ShiftedHeckePolynomial e N w (AutomorphicTensorProduct.sat (P.loc w)) = WeightedCharPolyAtPlace e N w (AutomorphicTensorProduct.sat (P.loc w)) := by
    unfold UnitaryTraceFormula.GaloisRepBaseChangeInduction.ShiftedHeckePolynomial WeightedCharPolyAtPlace
    rw [UnitaryTraceFormula.GaloisRepBaseChangeInduction.cpow_half_eq_sqrt_zpow N e (by unfold SymplecticTransfer.qv; positivity)]
  rw [← eq]
  exact h
end RegularAlgebraicWeight
theorem w0_gal (B : Basic) : W0.GaloisRepOfForms True := RegularAlgebraicWeight.gal_of (RegularAlgebraicWeight.heckeCM B) (RegularAlgebraicWeight.heckeTR B) RegularAlgebraicWeight.coreCM RegularAlgebraicWeight.coreTR RegularAlgebraicWeight.infCard RegularAlgebraicWeight.unitaryCuspSphericalAE_holds RegularAlgebraicWeight.dualTw w0_bas
  RegularAlgebraicWeight.csdTw RegularAlgebraicWeight.underC B
end RegularReciprocity
end
end
