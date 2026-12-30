import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.IsobaricMembers
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Automorphy.Uniqueness
import Gln.Reciprocity.RegularWeight.Assembly.Reciprocity.TotallyRealCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.StableLattice
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.UnitaryTwists
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.ParameterOperations
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.ArchimedeanFactor
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.Statement
open scoped NumberField Classical
open NumberField
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
namespace BaseChangeMemberGaloisRep

theorem exUnit : ExUnit := fun k _ N π hN => BaseChangeAndInduction.CuspFormLocalComponents₂.exists_unitary_twAbs π hN

theorem infTw : InfTw := by
  intro k _ N X y φ
  have W : AutomorphicRepresentationsGL.T.WtOps := AutomorphicRepresentationsGL.GaloisRepresentationBasics.wtOps (TotallyRealFunctoriality.CentralCharacterParameters.bas LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal)
  rw [((W k N (X.twAbs _)).1 φ).1, ((W k N X).1 φ).2.2.2.2.1, ((W k N X).1 φ).1, AutomorphicRepresentationsGL.pz, AutomorphicRepresentationsGL.pz, Multiset.map_map,
    Multiset.map_map]
  refine Multiset.map_congr rfl fun a _ => ?_
  simp only [Function.comp_apply]
  ring

theorem twBack : TwBack := by
  intro K _ n U x v h
  have e : (U.twAbs x).twAbs (-x) = U := by rw [BaseChangeAndInduction.CuspFormLocalComponents₂.twAbs_add, add_neg_cancel, BaseChangeAndInduction.CuspFormLocalComponents₂.twAbs_zero]
  rw [← e]
  exact AutomorphicTensorProduct.Sl.sph_abs (-x) h

theorem unrSph : UnrSph := fun K _ n τ P hP u =>
  ((LocalCoefficients.Det.parOps LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal) n (WeilDeligneTheory.ptP K inferInstance P hP) τ).2.2.2.2.2.1.2 u

theorem unitaryTwistExponentHalfIntegral_holds : UnitaryTwistExponentHalfIntegral := by
  intro k _ N U x hk hN hU ⟨a, ha⟩
  let π : AutomorphicRepresentationsGL.UC k := ⟨⟨N, U⟩, hN, hU⟩
  let τ : k →+* ℂ := (Classical.arbitrary (NumberField.InfinitePlace k)).embedding
  have mem : ∀ z ∈ U.inf τ, ∃ i : Fin N, -((a τ i : ℂ) + AutomorphicRepresentationsGL.rhoB N i) = z + x := fun z hz => by
    have h2 : z + (x : ℂ) ∈ (U.twAbs x).inf τ := by rw [infTw]; exact Multiset.mem_map_of_mem _ hz
    rw [(ha τ).2] at h2
    obtain ⟨i, -, hi⟩ := Multiset.mem_map.1 h2
    exact ⟨i, hi⟩
  have cong : CyclicBaseChange.Cong 1 (CyclicBaseChange.exI τ (TotallyRealFunctoriality.ofUnitaryCusp π)) := by
    intro u hu v hv
    obtain ⟨z1, h1, rfl⟩ := Multiset.mem_map.1 hu
    obtain ⟨z2, h2, rfl⟩ := Multiset.mem_map.1 hv
    obtain ⟨i, hi⟩ := mem z1 h1
    obtain ⟨j, hj⟩ := mem z2 h2
    refine ⟨(a τ j - (j : ℕ)) - (a τ i - (i : ℕ)), ?_⟩
    have e1 := congrArg Complex.re hi
    have e2 := congrArg Complex.re hj
    simp [AutomorphicRepresentationsGL.rhoB] at e1 e2
    push_cast
    linarith
  have T := CyclicBaseChange.Top.pInf k hk π ⟨τ, cong⟩
  let i0 : Fin N := ⟨0, hN⟩
  have h0 : -((a τ i0 : ℂ) + AutomorphicRepresentationsGL.rhoB N i0) ∈ (U.twAbs x).inf τ := by
    rw [(ha τ).2]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ i0)
  rw [infTw] at h0
  obtain ⟨z, hz, hz0⟩ := Multiset.mem_map.1 h0
  have hz' : z ∈ AutomorphicRepresentationsGL.pz ((π : AutomorphicRepresentationsGL.UC k).1.2.parameterAtEmbedding τ) := by rw [← AutomorphicRepresentationsGL.GaloisRepresentationBasics.inf_eq]; exact hz
  obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hz'
  have re0 := TensorDualLaws.exps T τ b hb
  have im0 := congrArg Complex.im hz0
  simp at im0
  have re1 := congrArg Complex.re hz0
  simp [AutomorphicRepresentationsGL.rhoB, re0] at re1
  refine ⟨-2 * a τ i0 - ((N : ℤ) - 1) - b.1 + 2 * (i0 : ℕ), ?_⟩
  have i00 : ((i0 : ℕ) : ℝ) = 0 := by simp [i0]
  push_cast
  linarith

theorem cc_tr (K : DworkFamily.St.Fld) [NumberField K] [IsTotallyReal K] (d : DworkFamily.St.AbsGaloisRat) (hd : St.IsComplexConjugationElement d) (x : K) :
    d (x : DworkFamily.St.Qb) = (x : DworkFamily.St.Qb) := by
  obtain ⟨φ, hφ⟩ := hd
  let ψ : K →+* ℂ := φ.comp (algebraMap K DworkFamily.St.Qb)
  have hψ : ∀ y : K, ψ y = φ (y : DworkFamily.St.Qb) := fun y => rfl
  apply φ.injective
  rw [hφ, ← hψ]
  have h := (NumberField.InfinitePlace.isReal_mk_iff (φ := ψ)).1 (IsTotallyReal.isReal _)
  have := RingHom.congr_fun (NumberField.ComplexEmbedding.isReal_iff.1 h) x
  simpa using this

theorem cc_cm (K : DworkFamily.St.Fld) [NumberField K] [IsCMField K] (d : DworkFamily.St.AbsGaloisRat) (hd : St.IsComplexConjugationElement d) (x : K) :
    d (x : DworkFamily.St.Qb) = ((IsCMField.complexConj K x : K) : DworkFamily.St.Qb) := by
  obtain ⟨φ, hφ⟩ := hd
  let ψ : K →+* ℂ := φ.comp (algebraMap K DworkFamily.St.Qb)
  have hψ : ∀ y : K, ψ y = φ (y : DworkFamily.St.Qb) := fun y => rfl
  apply φ.injective
  rw [hφ, ← hψ, ← hψ, IsCMField.complexEmbedding_complexConj]
  rfl

theorem inv_cc (d : DworkFamily.St.AbsGaloisRat) (hd : St.IsComplexConjugationElement d) : d⁻¹ = d := by
  refine inv_eq_of_mul_eq_one_right (AlgEquiv.ext fun z => ?_)
  obtain ⟨φ, hφ⟩ := hd
  apply φ.injective
  show φ (d (d z)) = φ z
  rw [hφ, hφ, star_star]

theorem ccSame : CcSame := by
  intro K _ hK c c' hc hc' P
  ext y
  simp only [Ideal.under, Ideal.mem_comap, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  rw [inv_cc c hc, inv_cc c' hc']
  have e : c • algebraMap (𝓞 K) DworkFamily.St.Zb y = c' • algebraMap (𝓞 K) DworkFamily.St.Zb y := Subtype.ext (by
    show c ((algebraMap (𝓞 K) DworkFamily.St.Zb y : DworkFamily.St.Qb)) = c' ((algebraMap (𝓞 K) DworkFamily.St.Zb y : DworkFamily.St.Qb))
    rcases hK with htr | hcm
    · exact (cc_tr K c hc (y : K)).trans (cc_tr K c' hc' (y : K)).symm
    · exact (cc_cm K c hc (y : K)).trans (cc_cm K c' hc' (y : K)).symm)
  rw [e]

theorem galMem : St.GaloisRepExistsAlmostEverywhere → RestrictedParameterSupport.GalMem := fun _ =>
  galMem_of w0Laws.bas DworkFamily.T.lat exUnit infTw unitaryTwistExponentHalfIntegral_holds RegularAlgebraicPatching.twAbsL w0Skel.galoisRepOfForms_false_of_exists

theorem attachedConjugateForm' : AttachedConjugateFormParity :=
  attachedConjugateForm_of w0Laws.bas w0Laws.up DworkFamily.T.lat exUnit infTw unitaryTwistExponentHalfIntegral_holds RegularAlgebraicPatching.twAbsL unrSph twBack ccSame

end BaseChangeMemberGaloisRep
end RegularReciprocity
end
