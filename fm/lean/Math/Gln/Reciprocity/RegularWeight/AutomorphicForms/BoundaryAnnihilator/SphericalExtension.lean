import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryAnnihilator.Defs
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.UnitaryOperators.Transpose
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.UnitaryOperators.GenericElement
import Gln.Reciprocity.RegularWeight.NumberFields.CMFields.ConjugatePlaces
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DegreeConcentration.SplitComponents
import Gln.Reciprocity.RegularWeight.AutomorphicForms.QuasiSplitUnitary.FixedPoints
import Gln.Functoriality.SmallRank.Assembly.VanishingBelowMiddleDegree.TrivialCharacter
import Gln.Functoriality.SmallRank.Schemes.Correspondences.Compactification
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Reciprocity.RegularWeight.Statements.LocalGlobalCompatibility.HeckeRingsGaloisPoints
import Mathlib.Algebra.Module.PID
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.LinearAlgebra.DirectSum.TensorProduct
import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.RingTheory.Bezout
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Eigensystems.FunctionComparison
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DegreeConcentration.EigensystemUniqueness
import Gln.Reciprocity.RegularWeight.AutomorphicForms.CharacteristicZeroLift.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.SiegelBoundaryCohomology.EmbeddingIntegrality
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Eigensystems.GenericElement
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions (Fld)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
open ArithmeticGroupCohomology (Level)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace SphericalOperatorExtension
variable [Rank] {E : Fld} [NumberField E] [IsCMField E]
theorem one_sub_mapDomain_doubleCoset_one_mem_ideal {S 𝒢 H : Type} [CommRing S] [Group 𝒢] [Group H] (K : Subgroup 𝒢) (j : H →* 𝒢) (J : Subgroup H)
    (hj : ∀ k ∈ J, j k ∈ K) :
    (1 : MonoidAlgebra S 𝒢) - MonoidAlgebra.mapDomain j (ArithmeticGroupCohomology.dbl S (MonoidHom.id H) J 1) ∈ (Level.triv S K).ideal := by
  have e : MulAction.orbit J (((1 : H) : H ⧸ J)) = {((1 : H) : H ⧸ J)} := by
    ext x
    simp only [MulAction.mem_orbit_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨k, rfl⟩
      show (((k : H) * 1 : H) : H ⧸ J) = _
      rw [mul_one]
      exact QuotientGroup.eq.2 (by simp)
    · rintro rfl
      exact ⟨1, one_smul _ _⟩
  have h := MiddleDegreeVanishing.IdealConjugateAction.dbl_map (S := S) j (MonoidHom.id H) J 1 (by rw [e]; exact Set.finite_singleton _)
  have h' : MonoidAlgebra.mapDomain j (ArithmeticGroupCohomology.dbl S (MonoidHom.id H) J 1) = ArithmeticGroupCohomology.dbl S j J 1 := by
    rw [← MonoidHom.comp_id j]; exact h
  rw [h']
  exact ModularityOverCMFields.HeckeOperatorTermSum.dbl_one K j J hj
theorem tk0 (w : Pl E) : UnitaryTraceFormula.tk w (2 * Rank.r) 0 = 1 := by
  rw [UnitaryTraceFormula.tk]
  convert SymplecticTransfer.tμ_zero using 2
  funext c
  simp
theorem comm_off {ℓ : ℕ} {w w' : Pl E} (hw : (ℓ : 𝓞 E) ∈ w.asIdeal) (hw' : (ℓ : 𝓞 E) ∉ w'.asIdeal)
    {j : GLv (Fin (2 * Rank.r)) w →* UUa E} {j' : GLv (Fin (2 * Rank.r)) w' →* UUa E} (hj : IsLocalUnitaryEmbedding w j) (hj' : IsLocalUnitaryEmbedding w' j')
    (g h) : Commute (j g) (j' h) :=
  SplitPairComponents.loc_comm hj (hj'.other h w (fun e => hw' (e ▸ hw)) (fun e => hw' (by rw [← PlacesOverPrimeDoubleCosets.overPrime_cP, ← e]; exact hw))) g
theorem sphericalHeckeExtension_of_localEmbeddings (hL : IwahoriModel.VH.LocalUnitaryEmbeddingUnique) : VectorRepresentationStatements.HkExt := by
  intro E _ _ Q X _ J ℓ pl z hℓ hS hJ hpl hsph hz
  have hne : ∀ w : Pl E, (ℓ : 𝓞 E) ∈ w.asIdeal → cP w ≠ w := fun w hw => splitC_ne E ℓ hℓ hS w hw
  obtain ⟨a, -, ⟨t, -, ht⟩, -⟩ := sphAct_holds E ℓ hℓ hS hne Q J (Level.triv Q (unitaryProductLevel₂ J)) hJ rfl (fun k _ => rfl)
  have sph : ∀ w : Pl E, (ℓ : 𝓞 E) ∈ w.asIdeal → ∀ i ≤ 2 * Rank.r, ∀ j, IsLocalUnitaryEmbedding w j →
      ∃ s, a.op s - MonoidAlgebra.mapDomain j (VectorRepresentationStatements.dbL Q w i) ∈ (Level.triv Q (unitaryProductLevel₂ J)).ideal := by
    intro w hw i hi j hj
    rcases Nat.eq_zero_or_pos i with rfl | h1
    · refine ⟨1, ?_⟩
      have h0 := one_sub_mapDomain_doubleCoset_one_mem_ideal (S := Q) (unitaryProductLevel₂ J) j (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) fun k hk => ?_
      · have := (Level.triv Q (unitaryProductLevel₂ J)).ideal.add_mem (HeckeRingTransport.act_one _ a) h0
        rw [VectorRepresentationStatements.dbL, tk0]
        convert this using 1
        abel
      · simp only [IwahoriModel.VH.unitaryProductLevel₂, Subgroup.mem_iInf, Subgroup.mem_comap]
        intro u
        by_cases e1 : u = w
        · subst e1; rw [hj.self, hJ u hw]; exact hk
        by_cases e2 : u = cP w
        · subst e2
          rw [hJ _ ((PlacesOverPrimeDoubleCosets.overPrime_cP w).2 hw)]
          exact SplitPlaceConjugateComponent.comp_int' rfl (by rw [hj.self]; exact hk)
        · rw [hj.other k u e1 e2]; exact one_mem _
    · obtain ⟨-, j0, hj0, h⟩ := (ht w hw).2 i h1 hi
      obtain rfl := (hL E w (hne w hw)).unique hj hj0
      exact ⟨t w i, h⟩
  have sphY : ∀ y, (ℓ : 𝓞 E) ∈ (VectorRepresentationStatements.plS ℓ pl y).asIdeal → ∀ j, IsLocalUnitaryEmbedding (VectorRepresentationStatements.plS ℓ pl y) j →
      ∃ s, a.op s - MonoidAlgebra.mapDomain j (VectorRepresentationStatements.auxiliaryPlacePolynomial ℓ z y) ∈ (Level.triv Q (unitaryProductLevel₂ J)).ideal := by
    rintro (x | q) hy j hj
    · obtain ⟨i, hi, e⟩ := hsph x hy
      show ∃ s, a.op s - MonoidAlgebra.mapDomain j (z x) ∈ _
      rw [e]; exact sph _ hy i hi j hj
    · exact sph _ hy q.1.2 q.2.2.2 j hj
  have offY : ∀ y, (ℓ : 𝓞 E) ∉ (VectorRepresentationStatements.plS ℓ pl y).asIdeal → ∃ x, y = .inl x := by
    rintro (x | q) hy
    · exact ⟨x, rfl⟩
    · exact absurd q.2.1 hy
  intro y j hj
  refine ⟨?_, fun y' j' hj' => ?_⟩
  · by_cases hy : (ℓ : 𝓞 E) ∈ (VectorRepresentationStatements.plS ℓ pl y).asIdeal
    · obtain ⟨s, hs⟩ := sphY y hy j hj
      exact HeckeRingTransport.hecke_of _ (a.mem s) hs
    · obtain ⟨x, rfl⟩ := offY y hy
      exact (hz x j hj).1
  by_cases hy : (ℓ : 𝓞 E) ∈ (VectorRepresentationStatements.plS ℓ pl y).asIdeal <;> by_cases hy' : (ℓ : 𝓞 E) ∈ (VectorRepresentationStatements.plS ℓ pl y').asIdeal
  · obtain ⟨s, hs⟩ := sphY y hy j hj
    obtain ⟨s', hs'⟩ := sphY y' hy' j' hj'
    exact HeckeRingTransport.comm_of _ (a.mem s) (a.mem s') hs hs' (HeckeRingTransport.act_comm _ a s s')
  · rw [HeckeRingTransport.map_comm j j' (comm_off hy hy' hj hj'), sub_self]; exact zero_mem _
  · rw [HeckeRingTransport.map_comm j j' (fun g h => (comm_off hy' hy hj' hj h g).symm), sub_self]; exact zero_mem _
  · obtain ⟨x, rfl⟩ := offY y hy
    obtain ⟨x', rfl⟩ := offY y' hy'
    exact (hz x j hj).2 x' j' hj'
end SphericalOperatorExtension
end AutomorphicCohomology
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicCohomology
namespace HeckeExtensionDescent
variable [IwahoriModel.Rank]
theorem sphericalExtensionOfLocal_holds : VectorRepresentationStatements.SphericalExtensionOfLocal := fun hL => SphericalOperatorExtension.sphericalHeckeExtension_of_localEmbeddings hL
theorem heckeLevelChangeOfInputs_holds : VectorRepresentationStatements.HeckeLevelChangeOfInputs := fun hP hL => HeckeLevelChange.hecke_dn hP hL
end HeckeExtensionDescent
end AutomorphicCohomology
end
end
section
namespace AutomorphicCohomology
namespace AnnihilatorFormAssembly
open VectorRepresentationStatements
theorem annihilatorForm_of_substatements [IwahoriModel.Rank] (exA : ExA) (brA : AbstractComparisonOfInputs) (dblZ : KernelIsIntegralDoubleCoset) (pairG : PairGOf) (vanK : VanKOf) (kerK : KerKOf) (opZ : MatrixKernelOperatorImplication)
    (paV : PaV) (twK : TwistingImplication) (brK : LevelComparisonOfInputs) (chrK : ChrKOf) (ga0 : AnnihilatorBaseCaseOfInputs) (ga1 : AnnihilatorSecondStepOfInputs) : AnnihilatorFormOfInputs :=
  asmA exA ModelFunctoriality.modelFunctoriality₃ ModelFunctoriality.modelExactness₂ ModelFunctoriality.classZeroOfComponentsZero_holds ModelFunctoriality.indMap_holds ModelFunctoriality.liftAOf_holds brA dblZ GenericTorsionPair.genericElementCompatibility_holds pairG vanK
    kerK CoefficientKernel.torsionKernelLevelChange_holds opZ paV HeckeExtensionDescent.sphericalExtensionOfLocal_holds HeckeExtensionDescent.heckeLevelChangeOfInputs_holds CoefficientSequenceResults.decAOf_holds CoefficientSequenceResults.coefficientShortExactSequence_holds twK brK chrK ga0 UnitaryModelExistence.exU
    ga1 CoefficientSequenceResults.levFSOf_holds AnnihilatorFormFinalStep.top
end AnnihilatorFormAssembly
end AutomorphicCohomology
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
open IntegralDuality (Hcs unitaryIsotropicSubspaces powerTorsionSubmodule)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace LevelVanishingCore
variable [Rank]
set_option maxHeartbeats 400000 in
theorem core (hSh : ShK) (hP : VectorRepresentationStatements.RestrictionRespectsGenericElement) (hSe : IntegralDuality.Semi) {E : Fld} [NumberField E] [IsCMField E] {p : ℕ} [Fact p.Prime]
    {S₀ : Finset (Pl E)} {J : LocalLevelFamily E} {ℓ : ℕ} (hℓ : ℓ.Prime) (hoff0 : ∀ w ∈ S₀, (ℓ : 𝓞 E) ∉ w.asIdeal)
    (hcj : ∀ w, cP w ∈ S₀ ↔ w ∈ S₀) {e : UUa E →* UUa E} (he : ∀ g w, unitaryLocalComponent w (e g) = if w ∈ S₀ then unitaryLocalComponent w g else 1)
    (hi : ∀ g, e (e g) = e g) (hc : ∀ g h, e h = 1 → e g * h = h * e g) (hK : ∀ g, ∃ γ, e (rationalToAdelicUnitary₂ E γ * g) ∈ unitaryProductLevel₂ J)
    {T N : Type} [CommRing T] [Algebra (Ol p) T] [AddCommGroup N] [Module (Ol p) N]
    {κ : Representation (Ol p) (unitaryProductLevel₂ J) N} {𝓜 : Rep.{0} T (UUq E)} {ev : 𝓜.V →+ (UUa E → N)} {g : T}
    (hI : IsInducedFunctionModule (rationalToAdelicUnitary₂ E) (unitaryProductLevel₂ J) κ 𝓜 ev) (hT : VectorRepresentationStatements.Thru S₀ κ) (hg : VectorRepresentationStatements.IsGenericElementAction 𝓜 ev ℓ g)
    {T' : Type} [CommRing T'] [Algebra (Ol p) T'] {a : (ArithmeticGroupCohomology.Level.triv (Ol p) (unitaryProductLevel₂ fun w => if w ∈ S₀ then ⊤ else J w)).Act T'} {g' : T'} (hg' : IsGen a ℓ g') (N₁ : ℕ)
    (h2 : ∀ x ∈ powerTorsionSubmodule (algebraMap (Ol p) T' p) (coefficientCohomology a (κ.comp (CongruenceSPartProjection.eMap he)) (ιU S₀ J) (middleDegree E)), g' ^ N₁ • x = 0)
    (h3 : ∀ b, middleDegree E < b → ∀ x : Hcs (unitaryIsotropicSubspaces E (unitaryCongruenceSubgroup₂ S₀ J).subtype).spanDownwardFamily (coefficientModule a (κ.comp (CongruenceSPartProjection.eMap he)) (ιU S₀ J)) b,
      g' ^ N₁ • x = 0) :
    (∀ x ∈ powerTorsionSubmodule (algebraMap (Ol p) T p) (groupCohomology 𝓜 (middleDegree E)), g ^ N₁ • x = 0) ∧
    ∀ b, middleDegree E < b → ∀ x : Hcs (unitaryIsotropicSubspaces E (MonoidHom.id _)).spanDownwardFamily 𝓜 b, g ^ N₁ • x = 0 := by
  obtain ⟨b, hb, hcoh⟩ := hSh (Ol p) T T' (UUq E) (UUa E) N
    (IntegralDuality.RepresentationLines ((IntegralDuality.unitaryStandardRep E).comp (MonoidHom.id _))) (rationalToAdelicUnitary₂ E) (unitaryProductLevel₂ J) (unitaryProductLevel₂ fun w => if w ∈ S₀ then ⊤ else J w)
    (unitaryCongruenceSubgroup₂ S₀ J) e κ 𝓜 ev a (κ.comp (CongruenceSPartProjection.eMap he)) (unitaryIsotropicSubspaces E (MonoidHom.id _)).spanDownwardFamily (CongruenceSPartProjection.spart he hi hc)
    hK hI (fun k hk => hT k fun w hw => by
      have := he k.1 w
      rw [if_pos hw, hk, map_one] at this
      exact this.symm) (fun γ h => rfl)
  have hpair : ∀ x, b (g • x) = g' • b x :=
    hP E p S₀ J ℓ (Ol p) T T' N 𝓜 ev g a g' e b hℓ hoff0 hcj he hg hg' hb
  have hpow : ∀ (n : ℕ) x, b (g ^ n • x) = g' ^ n • b x := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih => intro x; rw [pow_succ', pow_succ', mul_smul, mul_smul, hpair, ih]
  have hsca : ∀ (c : Ol p) x, b (algebraMap (Ol p) T c • x) = algebraMap (Ol p) T' c • b x := by
    intro c x
    have hc2 : ArithmeticGroupCohomology.transl N (a.op (algebraMap (Ol p) T' c)) (b x).val = _ := ArithmeticGroupCohomology.Level.Act.congr N (a.alg c) (b x).2
    exact ArithmeticGroupCohomology.Fn.ext fun h => by
      rw [ArithmeticGroupCohomology.Fn.smul_val, hc2, hb, hI.sca, MonoidAlgebra.coe_algebraMap, Function.comp_apply, ArithmeticGroupCohomology.transl_single, mul_one,
        hb]
      rfl
  have hpp : ∀ (k : ℕ) x, b ((algebraMap (Ol p) T p) ^ k • x) = (algebraMap (Ol p) T' p) ^ k • b x := by
    intro k x; rw [← map_pow, ← map_pow, hsca]
  constructor
  · intro y hy
    obtain ⟨β, -, hβt⟩ := (hcoh (middleDegree E)).1
    obtain ⟨k, hk⟩ := hy
    apply β.injective
    rw [hβt _ _ (hpow N₁) y, map_zero]
    exact h2 _ ⟨k, by rw [← hβt _ _ (hpp k) y, hk, map_zero]⟩
  · intro n hn x
    obtain ⟨β, hβt⟩ := (hcoh n).2
    apply β.injective
    rw [hβt _ _ (hpow N₁) x, map_zero]
    letI i1 : MulAction (unitaryCongruenceSubgroup₂ S₀ J) (IntegralDuality.RepresentationLines ((IntegralDuality.unitaryStandardRep E).comp (unitaryCongruenceSubgroup₂ S₀ J).subtype)) := IntegralDuality.instMulActionLns _
    have hsp : ∀ A : Set (IntegralDuality.RepresentationLines ((IntegralDuality.unitaryStandardRep E).comp (unitaryCongruenceSubgroup₂ S₀ J).subtype)),
        IntegralDuality.spn ((id : IntegralDuality.RepresentationLines ((IntegralDuality.unitaryStandardRep E).comp (unitaryCongruenceSubgroup₂ S₀ J).subtype) → IntegralDuality.RepresentationLines ((IntegralDuality.unitaryStandardRep E).comp (MonoidHom.id _))) '' A) =
          IntegralDuality.spn A := fun A => by unfold IntegralDuality.spn; rw [iSup_image]; rfl
    have hk' := AbstractAnnihilation.kill_abs (Y₀ := IntegralDuality.RepresentationLines ((IntegralDuality.unitaryStandardRep E).comp (MonoidHom.id _)))
      (Y₁ := IntegralDuality.RepresentationLines ((IntegralDuality.unitaryStandardRep E).comp (unitaryCongruenceSubgroup₂ S₀ J).subtype)) hSe (unitaryCongruenceSubgroup₂ S₀ J) id Function.bijective_id
      (fun _ _ => rfl) (unitaryIsotropicSubspaces E (MonoidHom.id _)).spanDownwardFamily (unitaryIsotropicSubspaces E (unitaryCongruenceSubgroup₂ S₀ J).subtype).spanDownwardFamily
      (fun A h => (unitaryIsotropicSubspaces E (MonoidHom.id _)).down _ _ (le_of_eq (hsp A)) h)
      (fun A h => (unitaryIsotropicSubspaces E (unitaryCongruenceSubgroup₂ S₀ J).subtype).down _ _ (le_of_eq (hsp A).symm) h)
      (coefficientModule a (κ.comp (CongruenceSPartProjection.eMap he)) (ιU S₀ J)) n (g' ^ N₁) (h3 n hn)
    exact hk' (β x)
theorem vanK (hV : LatticeCoefficientVanishingStatement) (hSh : ShK) (hP : VectorRepresentationStatements.RestrictionRespectsGenericElement) (hPU : IntegralDuality.UnitarySPartExists) (hSe : IntegralDuality.Semi) : VectorRepresentationStatements.VanishingInModel := by
  intro d
  obtain ⟨N₁, hN⟩ := hV d
  refine ⟨N₁, fun E _ _ p _ S J₀ hd hq hbs => ?_⟩
  obtain ⟨bad, hbad⟩ := hN E p S J₀ hd hq hbs
  refine ⟨bad ∪ S.image (fun w => Nat.card (𝓞 E ⧸ w.asIdeal)), fun ℓ hℓ hnb hsp S₀ J hshp hJ => ?_⟩
  have hnb1 : ℓ ∉ bad := fun h => hnb (Finset.mem_union_left _ h)
  have hoffS : ∀ w ∈ S, (ℓ : 𝓞 E) ∉ w.asIdeal := fun w hw hl =>
    hnb (Finset.mem_union_right _ (Finset.mem_image.2 ⟨w, hw, (hsp w hl).1⟩))
  have hoff0 : ∀ w ∈ S₀, (ℓ : 𝓞 E) ∉ w.asIdeal := fun w hw => hoffS w (hshp.sub hw)
  have hV' := hbad ℓ hℓ hnb1 hsp S₀ J hshp hJ
  intro T N _ _ _ _ κ 𝓜 ev g hI hT hPA hfr hfi hg
  obtain ⟨e, he, hi, hc, hlev⟩ := hPU E S₀ hshp.cj
  have hJl : ∀ w : Pl E, (ℓ : 𝓞 E) ∈ w.asIdeal → (if w ∈ S₀ then ⊤ else J w) = SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)) := by
    intro w hw
    rw [if_neg (fun h => hoff0 w h hw)]
    exact hshp.off w (fun h => hoffS w h hw)
  obtain ⟨a, g', hg', -⟩ := sphAct_holds E ℓ hℓ hsp (fun w hw => splitC_ne E ℓ hℓ hsp w hw) (Ol p)
    (fun w => if w ∈ S₀ then ⊤ else J w) (unitaryLevelAwayFrom (Ol p) S₀ J) hJl rfl (fun k _ => rfl)
  have hLev : IntegralDuality.IsUnitaryLevel (unitaryProductLevel₂ J) := ⟨fun x hx => CongruenceSPartProjection.mem_prod.2 fun w => (hshp.lev.1 w).2 (CongruenceSPartProjection.mem_prod.1 hx w),
    J, hshp.lev, le_rfl⟩
  have hPAd : IsPadicallyContinuous p (κ.comp (CongruenceSPartProjection.eMap he)) := fun s => by
    obtain ⟨m, hm⟩ := hPA s
    exact ⟨m, fun γ hγ y => hm _ (fun w hw => by
      show unitaryLocalComponent w (e (rationalToAdelicUnitary₂ E γ.1)) ∈ _
      rw [he, if_pos (show w ∈ S₀ from hshp.ov hw)]
      exact hγ w hw) y⟩
  have hv := hV' _ N a (κ.comp (CongruenceSPartProjection.eMap he)) g' hg' hPAd hfr hfi
  exact core hSh hP hSe hℓ hoff0 hshp.cj he hi hc (hlev _ hLev) hI hT hg (a := a) hg' N₁ hv.2.1 hv.2.2
end LevelVanishingCore
end AutomorphicCohomology
end
end
section
noncomputable section
namespace AutomorphicCohomology
namespace GenericPairVanishing
variable [IwahoriModel.Rank]
theorem pairGOf_holds : VectorRepresentationStatements.PairGOf := GenericPairConstruction.restrictionRespectsGenericElement_holds
theorem vanKOf_holds : VectorRepresentationStatements.VanKOf := LevelVanishingCore.vanK
end GenericPairVanishing
end AutomorphicCohomology
end
end
section
set_option linter.unusedVariables false
namespace AutomorphicCohomology
namespace KernelAssembly
variable [IwahoriModel.Rank]
theorem asm (hA : KernelSubstatements.KerAb) (hC : KernelSubstatements.KerCoOf) (hT : KernelSubstatements.KerTr) : VectorRepresentationStatements.KerKOf :=
  fun vts shk pg pu im => hT (hC hA vts im) shk pg pu im sphAct_holds
end KernelAssembly
end AutomorphicCohomology
end
section
open AutomorphyLiftingStatement TensorProduct
noncomputable section
namespace AutomorphicCohomology
namespace BaseChangeTorsionEmbedding
variable {p : ℕ} [Fact p.Prime] {E' : LocalLiftingRing.Cf p}
theorem valuationRing_integers : ValuationRing (LocalLiftingRing.OE E') := by
  refine ValuationRing.iff_dvd_total.2 ⟨fun a b => ?_⟩
  rcases le_total ‖(b : Ql p)‖ ‖(a : Ql p)‖ with h | h
  · by_cases ha : (a : Ql p) = 0
    · right; exact ⟨0, by ext; simpa using ha⟩
    · left; exact LocalLiftingRing.dvd_of_norm ha h
  · by_cases hb : (b : Ql p) = 0
    · left; exact ⟨0, by ext; simpa using hb⟩
    · right; exact LocalLiftingRing.dvd_of_norm hb h
theorem isPrincipalIdealRing_integers (fd : FiniteDimensional ℚ_[p] E') : IsPrincipalIdealRing (LocalLiftingRing.OE E') := by
  have := valuationRing_integers (E' := E')
  have := LocalLiftingRing.noethO fd
  infer_instance
section maps
variable [Algebra (LocalLiftingRing.OE E') (Ol p)] (k : ℕ)
def smulLinearMapFamily {N : Type} [AddCommGroup N] [Module (LocalLiftingRing.OE E') N] (ψ : N →ₗ[LocalLiftingRing.OE E'] WeightedShifting.Ok p k) :
    Ol p →ₗ[Ol p] N →ₗ[LocalLiftingRing.OE E'] WeightedShifting.Ok p k where
  toFun b := b • ψ
  map_add' a b := add_smul a b ψ
  map_smul' a b := mul_smul a b ψ
def psi (a t : LocalLiftingRing.OE E') (hat : a * t = (p : LocalLiftingRing.OE E') ^ k) :
    (LocalLiftingRing.OE E' ⧸ Ideal.span {a}) →ₗ[LocalLiftingRing.OE E'] WeightedShifting.Ok p k :=
  (Ideal.span {a}).liftQ (LinearMap.toSpanSingleton (LocalLiftingRing.OE E') (WeightedShifting.Ok p k)
    (Ideal.Quotient.mk (Ideal.span {(p : Ol p) ^ k}) (algebraMap (LocalLiftingRing.OE E') (Ol p) t))) (by
    intro o ho
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ho
    change (c * a) • (Submodule.Quotient.mk (algebraMap (LocalLiftingRing.OE E') (Ol p) t) : Ol p ⧸ Ideal.span {(p : Ol p) ^ k}) = 0
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Algebra.smul_def, ← map_mul, mul_assoc, hat,
      map_mul, map_pow, map_natCast]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
def baseChangeQuotientMap (a t : LocalLiftingRing.OE E') (hat : a * t = (p : LocalLiftingRing.OE E') ^ k) :
    Ol p ⊗[LocalLiftingRing.OE E'] (LocalLiftingRing.OE E' ⧸ Ideal.span {a}) →ₗ[Ol p] WeightedShifting.Ok p k :=
  AlgebraTensorModule.lift (smulLinearMapFamily k (psi k a t hat))
def hmap (a t : LocalLiftingRing.OE E') (hat : a * t = (p : LocalLiftingRing.OE E') ^ k) :
    (Ol p ⧸ (Ideal.span {a} • (⊤ : Submodule (LocalLiftingRing.OE E') (Ol p)))) →ₗ[LocalLiftingRing.OE E'] WeightedShifting.Ok p k :=
  (Ideal.span {a} • (⊤ : Submodule (LocalLiftingRing.OE E') (Ol p))).liftQ
    (((Ideal.span {(p : Ol p) ^ k}).mkQ.restrictScalars (LocalLiftingRing.OE E')) ∘ₗ
      LinearMap.mulLeft (LocalLiftingRing.OE E') (algebraMap (LocalLiftingRing.OE E') (Ol p) t)) (by
    rw [Submodule.smul_le]
    intro o ho x _
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ho
    have h2 := congrArg (algebraMap (LocalLiftingRing.OE E') (Ol p)) hat
    rw [map_mul, map_pow, map_natCast] at h2
    have e : algebraMap (LocalLiftingRing.OE E') (Ol p) t * ((c * a) • x) = ((p : Ol p) ^ k) * (algebraMap (LocalLiftingRing.OE E') (Ol p) c * x) := by
      rw [Algebra.smul_def, ← h2, map_mul]; ring
    simp only [LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply,
      LinearMap.coe_restrictScalars, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    rw [e]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
theorem hmap_injective (a t : LocalLiftingRing.OE E') (hat : a * t = (p : LocalLiftingRing.OE E') ^ k) : Function.Injective (hmap k a t hat) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro z hz
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  have h1 : algebraMap (LocalLiftingRing.OE E') (Ol p) t * x ∈ Ideal.span {(p : Ol p) ^ k} :=
    (Submodule.Quotient.mk_eq_zero _).1 hz
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 h1
  have h2 := congrArg (algebraMap (LocalLiftingRing.OE E') (Ol p)) hat
  rw [map_mul, map_pow, map_natCast] at h2
  have hp : (p : Ol p) ^ k ≠ 0 := pow_ne_zero _ (by
    intro h
    have := congrArg (fun z : Ol p => (z : Ql p)) h
    simp only [ZeroMemClass.coe_zero] at this
    exact (Fact.out : p.Prime).ne_zero (by exact_mod_cast this))
  have ht0 : algebraMap (LocalLiftingRing.OE E') (Ol p) t ≠ 0 := fun h0 => hp (by rw [← h2, h0, mul_zero])
  have e : algebraMap (LocalLiftingRing.OE E') (Ol p) t * x = algebraMap (LocalLiftingRing.OE E') (Ol p) t * (algebraMap (LocalLiftingRing.OE E') (Ol p) a * y) := by
    rw [← hy, ← h2]; ring
  rw [mul_left_cancel₀ ht0 e, ← Algebra.smul_def]
  exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self a) Submodule.mem_top)
theorem gmap_eq_hmap (a t : LocalLiftingRing.OE E') (hat : a * t = (p : LocalLiftingRing.OE E') ^ k) (z : Ol p ⊗[LocalLiftingRing.OE E'] (LocalLiftingRing.OE E' ⧸ Ideal.span {a})) :
    baseChangeQuotientMap k a t hat z = hmap k a t hat (tensorQuotEquivQuotSMul (Ol p) (Ideal.span {a}) z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul b q =>
    obtain ⟨o, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [tensorQuotEquivQuotSMul_tmul_mk]
    change b • (o • (Submodule.Quotient.mk (algebraMap (LocalLiftingRing.OE E') (Ol p) t) : WeightedShifting.Ok p k)) =
      (Submodule.Quotient.mk (algebraMap (LocalLiftingRing.OE E') (Ol p) t * (o • b)) : WeightedShifting.Ok p k)
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, Algebra.smul_def o, Algebra.smul_def o]
    congr 1
    ring
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
theorem baseChangeQuotientMap_injective (a t : LocalLiftingRing.OE E') (hat : a * t = (p : LocalLiftingRing.OE E') ^ k) : Function.Injective (baseChangeQuotientMap k a t hat) := by
  intro x y h
  rw [gmap_eq_hmap, gmap_eq_hmap] at h
  exact (tensorQuotEquivQuotSMul (Ol p) (Ideal.span {a})).injective (hmap_injective k a t hat h)
end maps
theorem emb (fd : FiniteDimensional ℚ_[p] E') [Algebra (LocalLiftingRing.OE E') (Ol p)] (k : ℕ) (M' : Type) [AddCommGroup M']
    [Module (LocalLiftingRing.OE E') M'] [Finite M'] (hk : ∀ y : M', (p : LocalLiftingRing.OE E') ^ k • y = 0) :
    ∃ (r : ℕ) (f : Ol p ⊗[LocalLiftingRing.OE E'] M' →ₗ[Ol p] (Fin r → WeightedShifting.Ok p k)), Function.Injective f := by
  classical
  have := valuationRing_integers (E' := E')
  have := isPrincipalIdealRing_integers fd
  have : Module.Finite (LocalLiftingRing.OE E') M' := Module.Finite.of_finite
  have hp0 : ((p : LocalLiftingRing.OE E') ^ k) ≠ 0 := pow_ne_zero _ (by
    intro h
    have := congrArg (fun z : LocalLiftingRing.OE E' => (z : Ql p)) h
    simp only [ZeroMemClass.coe_zero] at this
    exact (Fact.out : p.Prime).ne_zero (by exact_mod_cast this))
  have tor : Module.IsTorsion (LocalLiftingRing.OE E') M' := fun {y} =>
    ⟨⟨(p : LocalLiftingRing.OE E') ^ k, mem_nonZeroDivisors_of_ne_zero hp0⟩, hk y⟩
  obtain ⟨ι, _, q, -, e, ⟨φ⟩⟩ := Module.equiv_directSum_of_isTorsion tor
  have ht : ∀ i, ∃ t : LocalLiftingRing.OE E', q i ^ e i * t = (p : LocalLiftingRing.OE E') ^ k := by
    intro i
    have h1 := congrArg φ (hk (φ.symm (DirectSum.lof (LocalLiftingRing.OE E') ι (fun i => LocalLiftingRing.OE E' ⧸ (LocalLiftingRing.OE E') ∙ q i ^ e i) i
      (Submodule.Quotient.mk 1))))
    rw [map_smul, LinearEquiv.apply_symm_apply, map_zero, ← map_smul] at h1
    have h2 := congrArg (DirectSum.component (LocalLiftingRing.OE E') ι (fun i => LocalLiftingRing.OE E' ⧸ (LocalLiftingRing.OE E') ∙ q i ^ e i) i) h1
    rw [DirectSum.component.lof_self, map_zero, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
      smul_eq_mul, mul_one] at h2
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h2
    exact ⟨a, by rw [← ha, smul_eq_mul, mul_comm]⟩
  choose t ht using ht
  refine ⟨Fintype.card ι, (LinearEquiv.funCongrLeft (Ol p) (WeightedShifting.Ok p k) (Fintype.equivFin ι).symm).toLinearMap ∘ₗ
    (LinearMap.pi fun i => baseChangeQuotientMap k (q i ^ e i) (t i) (ht i) ∘ₗ LinearMap.proj i) ∘ₗ
    (DirectSum.linearEquivFunOnFintype (Ol p) ι _).toLinearMap ∘ₗ
    (TensorProduct.directSumRight (LocalLiftingRing.OE E') (Ol p) (Ol p) _).toLinearMap ∘ₗ
    (AlgebraTensorModule.congr (LinearEquiv.refl (Ol p) (Ol p)) φ).toLinearMap, ?_⟩
  have hpi : Function.Injective (LinearMap.pi fun i => baseChangeQuotientMap k (q i ^ e i) (t i) (ht i) ∘ₗ LinearMap.proj i) := by
    intro x y h
    funext i
    exact baseChangeQuotientMap_injective k _ (t i) (ht i) (congrFun h i)
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe]
  exact (LinearEquiv.injective _).comp (hpi.comp ((LinearEquiv.injective _).comp
    ((LinearEquiv.injective _).comp (LinearEquiv.injective _))))
end BaseChangeTorsionEmbedding
end AutomorphicCohomology
end
end
section
open MvPolynomial (X C)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace LowDegreeVanishing
open MultiplicativeActionEigenvalues
theorem map_genericElement_comp {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (N ℓ : ℕ) (t : ℕ → R) :
    φ (WeightedShifting.heckeResultantGenericElement N ℓ t) = WeightedShifting.heckeResultantGenericElement N ℓ (φ ∘ t) := by
  simp only [WeightedShifting.heckeResultantGenericElement, map_mul, map_prod, map_sub, map_pow, map_natCast, map_one, MvPolynomial.aeval_def,
    MvPolynomial.hom_eval₂]
  congr 2
  exact RingHom.ext_int _ _
variable {Λ T₀ T₁ M₁ M₂ : Type} [CommRing Λ] [CommRing T₀] [Algebra Λ T₀] [CommRing T₁] [Algebra ℂ T₁]
  [AddCommGroup M₁] [Module T₁ M₁] [AddCommGroup M₂] [Module (MvPolynomial T₀ ℂ) M₂] {f : Λ →+* ℂ}
def pairR (h : Mult f T₀ M₂) (x : M₁) (x' : M₂) : Subring (T₀ × T₁) where
  carrier := {q | ∃ c : ℂ, (X q.1 : MvPolynomial T₀ ℂ) • x' = (C c : MvPolynomial T₀ ℂ) • x' ∧
    q.2 • x = algebraMap ℂ T₁ c • x}
  mul_mem' := fun {q r} ⟨c, a, a'⟩ ⟨d, b, b'⟩ => ⟨c * d, h.eig_mul a b, by
    rw [Prod.snd_mul, mul_smul, b', smul_comm, a', smul_smul, ← map_mul, mul_comm d c]⟩
  add_mem' := fun {q r} ⟨c, a, a'⟩ ⟨d, b, b'⟩ => ⟨c + d, h.eig_add a b, by
    rw [Prod.snd_add, add_smul, a', b', ← add_smul, ← map_add]⟩
  one_mem' := ⟨1, by simpa using h.sca 1 x', by simp⟩
  zero_mem' := ⟨0, by simpa using h.sca 0 x', by simp⟩
  neg_mem' := fun {q} ⟨c, a, a'⟩ => ⟨f (-1) * c, by simpa using h.eig_mul (h.sca (-1) x') a, by
    rw [Prod.snd_neg, neg_smul, a']; simp [neg_smul]⟩
theorem low_zero (h5 : CharZeroLiftStatements.Small) (h : Mult f T₀ M₂) {I : Type} {s : Set I} (hs : s.Finite) {N ℓ : ℕ}
    {t₀ : I → ℕ → T₀} {t₁ : I → ℕ → T₁} {x : M₁} {x' : M₂} {θ : T₁ → ℂ}
    (h0 : ∀ w ∈ s, t₀ w 0 = 1 ∧ t₁ w 0 = 1)
    (he : ∀ w ∈ s, ∀ n, 1 ≤ n → n ≤ N → t₁ w n • x = algebraMap ℂ T₁ (θ (t₁ w n)) • x ∧
      (X (t₀ w n) : MvPolynomial T₀ ℂ) • x' = (C (θ (t₁ w n)) : MvPolynomial T₀ ℂ) • x')
    (hg : (∏ᶠ w ∈ s, WeightedShifting.heckeResultantGenericElement N ℓ (t₁ w)) • x ≠ 0) (k : ℕ)
    (hk : (X ((∏ᶠ w ∈ s, WeightedShifting.heckeResultantGenericElement N ℓ (t₀ w)) ^ k) : MvPolynomial T₀ ℂ) • x' = 0) : x' = 0 := by
  have gm : ∀ w ∈ s, WeightedShifting.heckeResultantGenericElement N ℓ (fun n => (t₀ w n, t₁ w n)) ∈ pairR h x x' := fun w hw =>
    h5.2.1 (T₀ × T₁) (pairR h x x') N ℓ _ fun n hn => by
      rcases Nat.eq_zero_or_pos n with rfl | hp
      · rw [(h0 w hw).1, (h0 w hw).2]; exact one_mem _
      · exact ⟨θ (t₁ w n), (he w hw n hp hn).2, (he w hw n hp hn).1⟩
  have hP := finprod_mem_induction (· ∈ pairR h x x') (one_mem _) (fun _ _ => mul_mem) gm
  have e1 := MonoidHom.map_finprod_mem (fun w => WeightedShifting.heckeResultantGenericElement N ℓ (fun n => (t₀ w n, t₁ w n))) (MonoidHom.fst T₀ T₁) hs
  have e2 := MonoidHom.map_finprod_mem (fun w => WeightedShifting.heckeResultantGenericElement N ℓ (fun n => (t₀ w n, t₁ w n))) (MonoidHom.snd T₀ T₁) hs
  obtain ⟨c, a, a'⟩ := hP
  have f1 : ∀ w, (MonoidHom.fst T₀ T₁) (WeightedShifting.heckeResultantGenericElement N ℓ (fun n => (t₀ w n, t₁ w n))) = WeightedShifting.heckeResultantGenericElement N ℓ (t₀ w) :=
    fun w => map_genericElement_comp (RingHom.fst T₀ T₁) N ℓ _
  have f2 : ∀ w, (MonoidHom.snd T₀ T₁) (WeightedShifting.heckeResultantGenericElement N ℓ (fun n => (t₀ w n, t₁ w n))) = WeightedShifting.heckeResultantGenericElement N ℓ (t₁ w) :=
    fun w => map_genericElement_comp (RingHom.snd T₀ T₁) N ℓ _
  simp only [f1] at e1
  simp only [f2] at e2
  rw [MonoidHom.coe_fst] at e1
  rw [MonoidHom.coe_snd] at e2
  rw [e1] at a
  rw [e2] at a'
  have c0 : c ≠ 0 := by rintro rfl; exact hg (by rw [a']; simp)
  have pw : ∀ n : ℕ, (X ((∏ᶠ w ∈ s, WeightedShifting.heckeResultantGenericElement N ℓ (t₀ w)) ^ n) : MvPolynomial T₀ ℂ) • x' =
      (C (c ^ n) : MvPolynomial T₀ ℂ) • x' := fun n => by
    induction n with
    | zero => simpa using h.sca 1 x'
    | succ n ih => rw [pow_succ, pow_succ]; exact h.eig_mul ih a
  rw [pw] at hk
  have e : (C (c ^ k)⁻¹ : MvPolynomial T₀ ℂ) • (C (c ^ k) : MvPolynomial T₀ ℂ) • x' = 0 := by rw [hk, smul_zero]
  rwa [smul_smul, ← map_mul, inv_mul_cancel₀ (pow_ne_zero k c0), map_one, one_smul] at e
end LowDegreeVanishing
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical TensorProduct
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
open ArithmeticGroupCohomology (IsLev Level IsTorsionFreeLevel)
open IntegralDuality (powerTorsionSubmodule)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
open MvPolynomial (X C)
namespace AutomorphicCohomology
namespace NoLowDegreeCohomology
open CharZeroLiftStatements MultiplicativeActionEigenvalues SphericalOperatorEigenvalues CongruenceLevelGeometry
variable [Rank] {E : Fld} [NumberField E] [IsCMField E]
theorem sph_c (h4 : SphSc) {L : Level ℂ (UUa E)} {T : Type} [CommRing T] [Algebra ℂ T] {a : L.Act T} {w : Pl E} {n : ℕ} {t : T}
    (hn : n ≤ 2 * Rank.r) (h : LocOp a w (ArithmeticGroupCohomology.dbl ℂ (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) (UnitaryTraceFormula.tk w (2 * Rank.r) n)) t) :
    SphOp a w n t := by
  obtain ⟨s, j, hj, ho⟩ := h
  refine ⟨s, hn, j, hj, ?_⟩
  rw [(h4 E w n).2.1 j]
  exact ho
theorem noLowC (h1 : BrU) (h3 : ShrunkLevelAction) (h4 : SphSc) (h5 : Small) (hU : IntegralDuality.UnitarySPartExists) (hE : UnitaryLift.Unr E) {p : ℕ} [Fact p.Prime]
    {S₀ S : Finset (Pl E)} {J : LocalLevelFamily E} (ι : Ql p ≃+* ℂ) {T N : Type} [CommRing T] [Algebra (Ol p) T] [AddCommGroup N]
    [Module (Ol p) N] (a : (unitaryLevelAwayFrom (Ol p) S₀ J).Act T) (ρ : Representation (Ol p) (unitaryCongruenceSubgroup₂ S₀ J) N) {g : T} {I : Type} [Fintype I]
    {l : I → UnitaryWeight E} {L u} {ℓ n₁ : ℕ} {v : Pl E} (hS : LevelShape p S₀ S J) (hg : IsGen a ℓ g) (hp : IsPadicallyContinuous p ρ) (hf : Module.Free (Ol p) N)
    (hf' : Module.Finite (Ol p) N) (D : WeightTypeDecomposition ι ρ I l L u) (hv : v ∉ S) (hs : cP v ≠ v)
    (hℓ : ∀ w ∈ insert v (insert (cP v) S), (ℓ : 𝓞 E) ∉ w.asIdeal)
    (van : LevelShape p S₀ (insert v (insert (cP v) S)) (Function.update J v (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v (2 * Rank.r) 1)) →
      ∀ (a₁ : (unitaryLevelAwayFrom (Ol p) S₀ (Function.update J v (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v (2 * Rank.r) 1))).Act T)
        (ρ₁ : Representation (Ol p) (unitaryCongruenceSubgroup₂ S₀ (Function.update J v (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v (2 * Rank.r) 1))) N), IsGen a₁ ℓ g → IsPadicallyContinuous p ρ₁ →
        ∀ b < middleDegree E, ∀ x : coefficientCohomology a₁ ρ₁ (ιU S₀ _) b, g ^ n₁ • x = 0)
    (i : I) {T₁ : Type} [CommRing T₁] [Algebra ℂ T₁] (a' : (L i).Act T₁) {M : Type} [AddCommGroup M] [Module T₁ M] (x : M)
    {g' : T₁} (hg' : IsGen a' ℓ g') (θ : T₁ → ℂ)
    (hθ : ∀ t w n, w ∉ S → SphOp a' w n t → t • x = algebraMap ℂ T₁ (θ t) • x)
    (h0 : g' • x ≠ 0) (hfin : {w : Pl E | (ℓ : 𝓞 E) ∈ w.asIdeal}.Finite) : NoLowF a' (matRep (l i).ρ) S θ v := by
  obtain ⟨shp, hle, a₁, ha₁⟩ := h3 hU E p S₀ S J v (Ol p) T a hS hv hs
  have hc : unitaryCongruenceSubgroup₂ S₀ (Function.update J v (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v (2 * Rank.r) 1)) ≤ unitaryCongruenceSubgroup₂ S₀ J := fun γ hγ =>
    (mem_cong _).2 fun w hw => hle w ((mem_cong _).1 hγ w hw)
  have hk : ∀ i, unitaryProductLevel₂ (Function.update J v (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v (2 * Rank.r) 1)) ≤ (L i).K := fun i x hx => by
    rw [D.K]; exact (mem_prod _).2 fun w => hle w ((mem_prod _).1 hx w)
  let L₁ : I → Level ℂ (UUa E) := fun i => ⟨_, (L i).χ.comp (Subgroup.inclusion (hk i))⟩
  have D₁ : WeightTypeDecomposition ι (ρ.comp (Subgroup.inclusion hc)) I l L₁ u :=
    ⟨fun _ => rfl, fun i k h => D.off i ⟨k.1, hk i k.2⟩ h, fun i γ k h w => D.eqv i ⟨γ.1, hc γ.2⟩ ⟨k.1, hk i k.2⟩ h w, D.bc⟩
  obtain ⟨a₂, hl₂, hβ⟩ := h1 E p S₀ _ _ ι T N a₁ _ I l L₁ u hE shp hf hf' D₁
  obtain ⟨t, e, ht⟩ := hg
  obtain ⟨t', e', ht'⟩ := hg'
  have nS : ∀ w : Pl E, (ℓ : 𝓞 E) ∈ w.asIdeal → w ∉ insert v (insert (cP v) S) := fun w hw h => hℓ w h hw
  have hv₁ := van shp a₁ (ρ.comp (Subgroup.inclusion hc))
    ⟨t, e, fun w hw => ⟨(ht w hw).1, fun n h h' => ha₁ w _ _ (nS w hw) ((ht w hw).2 n h h')⟩⟩
    fun s => (hp s).imp fun m hm γ hγ => hm ⟨γ.1, hc γ.2⟩ hγ
  have key : ∀ q : {q : Pl E × ℕ // (ℓ : 𝓞 E) ∈ q.1.asIdeal ∧ 1 ≤ q.2 ∧ q.2 ≤ 2 * Rank.r},
      q.1.1 ∉ S ∧ q.1.1 ≠ v ∧ q.1.1 ≠ cP v ∧ SphOp a' q.1.1 q.1.2 (t' q.1.1 q.1.2) ∧
        SphOp (a₂ i) q.1.1 q.1.2 (X (t q.1.1 q.1.2)) := fun ⟨⟨w, n⟩, hw, h, h'⟩ => by
    have h2 := nS w hw
    have h3 := h2
    simp only [Finset.mem_insert, not_or] at h3
    have h6 : w ∉ S₀ := fun h => h3.2.2 (hS.sub h)
    exact ⟨h3.2.2, h3.1, h3.2.1, sph_c h4 h' ((ht' w hw).2 n h h'),
      sph_of h4 ι h' (hl₂ i w _ _ h6 (ha₁ w _ _ h2 ((ht w hw).2 n h h')))⟩
  refine ⟨L₁ i, MvPolynomial T ℂ, inferInstance, inferInstance, a₂ i, hk i, fun y hy hy' => (mem_prod _).2 fun w => ?_,
    fun y hy => ?_, fun _ => rfl, {q : Pl E × ℕ // (ℓ : 𝓞 E) ∈ q.1.asIdeal ∧ 1 ≤ q.2 ∧ q.2 ≤ 2 * Rank.r},
    fun q => q.1.1, fun q => q.1.2, fun q => t' q.1.1 q.1.2, fun q => X (t q.1.1 q.1.2),
    key, fun k hk' x' hx' => ?_⟩
  · by_cases e : w = v
    · subst e; rw [Function.update_self]; exact hy'
    · rw [Function.update_of_ne e]
      rw [D.K] at hy
      exact (mem_prod _).1 hy w
  · have := (mem_prod _).1 hy v
    rwa [Function.update_self] at this
  obtain ⟨β, hβ⟩ := hβ k
  have kl := kill_of hβ i _ (hv₁ k hk') x'
  rw [e] at kl
  refine LowDegreeVanishing.low_zero h5 (mult_of hβ i) hfin (t₀ := t) (t₁ := t') (θ := θ) (fun w hw => ⟨(ht w hw).1, (ht' w hw).1⟩)
    (fun w hw n h hn => ⟨hθ _ w n (key ⟨⟨w, n⟩, hw, h, hn⟩).1 (key ⟨⟨w, n⟩, hw, h, hn⟩).2.2.2.1, ?_⟩) (by rw [← e']; exact h0) n₁ kl
  have := hx' ⟨⟨w, n⟩, hw, h, hn⟩
  rwa [MvPolynomial.algebraMap_eq] at this
end NoLowDegreeCohomology
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical TensorProduct
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
open ArithmeticGroupCohomology (IsLev Level IsTorsionFreeLevel)
open IntegralDuality (powerTorsionSubmodule)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
open MvPolynomial (X C)
namespace AutomorphicCohomology
namespace CharacteristicZeroLevel
open CharZeroLiftStatements MultiplicativeActionEigenvalues SphericalOperatorEigenvalues CongruenceLevelGeometry CuspFormFromEigensystem VectorRepresentationStatements
variable [Rank]
theorem chrKOf_holds : ChrKOf := by
  intro hV hC h1 hU lu d
  obtain ⟨n₁, hV⟩ := hV d
  refine ⟨n₁, fun E _ _ p _ S J₀ hd hq hE => ?_⟩
  have h5 := small_holds
  have h4 := sphSc_holds
  obtain ⟨v, v', aux⟩ := (h5.1 E S).1
  choose b0 hb0 using fun v : Pl E => (h5.1 E (insert v (insert (cP v) S))).2
  choose b1 hb1 using fun v : Pl E =>
    hV E p (insert v (insert (cP v) S)) (Function.update J₀ v (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v (2 * Rank.r) 1)) hd hq hE
  refine ⟨(b0 v ∪ b1 v) ∪ (b0 v' ∪ b1 v'), fun ℓ hℓ hb hs S₀ J hS hJ => ?_⟩
  simp only [Finset.mem_union, not_or] at hb
  intro ι l T' N I _ _ _ _ _ κ L u i a g hf hf' hpk D hLv hTy hg
  have hcp : ∀ w : Pl E, (ℓ : 𝓞 E) ∈ w.asIdeal → cP w ≠ w := fun w hw => by
    obtain ⟨t, -, ht⟩ := hg
    exact ((ht w hw).2 1 le_rfl (by have := Rank.pos; omega)).1
  have hKGL : ∀ w : Pl E, (ℓ : 𝓞 E) ∈ w.asIdeal →
      (fun w => if w ∈ S₀ then (⊤ : Subgroup (GLv (Fin (2 * Rank.r)) w)) else J w) w = SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)) := by
    intro w hw
    have hwS : w ∉ S := fun h => hb0 v ℓ hℓ hb.1.1 w (by simp [h]) hw
    have hw0 : w ∉ S₀ := fun h => hwS (hS.sub h)
    simp only [if_neg hw0]
    exact hS.off w hwS
  obtain ⟨a₀, g₀, hg₀, -⟩ := sphAct_holds E ℓ hℓ hs hcp (Ol p) _ (unitaryLevelAwayFrom (Ol p) S₀ J) hKGL rfl (fun k _ => rfl)
  obtain ⟨e, he1, -, -, -⟩ := hU E S₀ hS.cj
  have hmem : ∀ γ : unitaryCongruenceSubgroup₂ S₀ J, e (rationalToAdelicUnitary₂ E γ.1) ∈ unitaryProductLevel₂ J := fun γ => (mem_prod _).2 fun w => by
    rw [he1]
    split_ifs with h
    · exact (mem_cong _).1 γ.2 w h
    · exact one_mem _
  let φ : unitaryCongruenceSubgroup₂ S₀ J →* unitaryProductLevel₂ J := ((e.comp (rationalToAdelicUnitary₂ E)).comp (unitaryCongruenceSubgroup₂ S₀ J).subtype).codRestrict _ hmem
  have hφ : ∀ γ : unitaryCongruenceSubgroup₂ S₀ J, ∀ w ∈ S₀, unitaryLocalComponent w (φ γ).1 = unitaryLocalComponent w (rationalToAdelicUnitary₂ E γ.1) := fun γ w hw => by
    show unitaryLocalComponent w (e (rationalToAdelicUnitary₂ E γ.1)) = _
    rw [he1, if_pos hw]
  let ρ : Representation (Ol p) (unitaryCongruenceSubgroup₂ S₀ J) N := κ.comp φ
  have hp : IsPadicallyContinuous p ρ := fun s => (hpk s).imp fun m hm γ hγ => hm (φ γ) fun w hw => by
    rw [hφ γ w (hS.ov hw)]; exact hγ w hw
  have D' : WeightTypeDecomposition ι ρ I (fun _ => l) L u := ⟨D.K, D.off, fun j γ k hk y => by
    have h2 : (φ γ).1 ∈ (L j).K := by rw [D.K]; exact (φ γ).2
    show u j (κ (φ γ) y) = _
    rw [D.eqv j γ.1 (φ γ) h2 (hφ γ)]
    have : (L j).χ (k⁻¹ * ⟨(φ γ).1, h2⟩) = 1 := D.off j _ fun w hw => by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, hk w hw, hφ γ w hw, inv_mul_cancel]
    rw [map_mul, map_inv, inv_mul_eq_one] at this
    rw [← this], D.bc⟩
  have hfin : {w : Pl E | (ℓ : 𝓞 E) ∈ w.asIdeal}.Finite := ArithmeticGroupCohomology.SiegelIntegralityBlocks.finite_over hℓ.ne_zero
  have nl : ∀ v, v ∉ S → cP v ≠ v → ℓ ∉ b0 v → ℓ ∉ b1 v → ∀ (x : coefficientCohomology a (matRep l.ρ) (rationalToAdelicUnitary₂ E) (middleDegree E)) θ,
      (∀ t w n, w ∉ S → SphOp a w n t → t • x = algebraMap ℂ T' (θ t) • x) → g • x ≠ 0 →
      NoLowF a (matRep l.ρ) S θ v := fun v hv hv' e0 e1 x θ hθ h0 =>
    NoLowDegreeCohomology.noLowC h1 HeckeSupportLevel.shrunkLevelAction_holds h4 h5 hU hE.1.1 ι a₀ ρ hS hg₀ hp hf hf' D' hv hv' (hb0 v ℓ hℓ e0) (n₁ := n₁)
      (fun shp a₁ ρ₁ g₁ p₁ => (hb1 v ℓ hℓ e1 hs S₀ _ shp (fun w hw => by
        by_cases e : w = v
        · subst e; rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne e, Function.update_of_ne e, hJ w hw]) _ N a₁ ρ₁ g₀ g₁ p₁ hf hf').1)
      i a x hg θ hθ h0 hfin
  obtain ⟨s, hs1, hs2⟩ := chr_out h4 lu hC hE l a hLv hTy aux (middleDegree E)
  exact ⟨s, hs1, fun x hx h0 => hs2 x hx fun θ hθ =>
    ⟨nl v aux.1 aux.2.2.1 hb.1.1 hb.1.2 x θ hθ h0, nl v' aux.2.1 aux.2.2.2.1 hb.2.1 hb.2.2 x θ hθ h0⟩⟩
end CharacteristicZeroLevel
end AutomorphicCohomology
end
end
section
namespace AutomorphicCohomology
theorem annihilatorForm_of_inputs_holds [IwahoriModel.Rank] : AnnihilatorFormOfInputs :=
  AnnihilatorFormAssembly.annihilatorForm_of_substatements ModelExistence.modelExistence_holds CohomologyComparisonResults.abstractComparisonOfInputs_holds IntegralOperatorResults.dblZ_holds GenericPairVanishing.pairGOf_holds GenericPairVanishing.vanKOf_holds
    (KernelAssembly.asm KernelResults.kerAb_holds KernelResults.kerCoOf_holds KernelSubstatements.kerTr_holds) IntegralOperatorResults.matrixKernelOperatorImplication_holds IntegralOperatorResults.paV_holds
    TwistedBasisCondition.twistingImplication_holds CohomologyComparisonResults.levelComparisonOfInputs_holds CharacteristicZeroLevel.chrKOf_holds GenericAnnihilationBase.annihilatorBaseCaseOfInputs_holds GenericAnnihilationLift.annihilatorSecondStepOfInputs_holds
end AutomorphicCohomology
end
