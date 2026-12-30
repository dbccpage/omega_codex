import Gln.Reciprocity.RegularWeight.HeckeAlgebras.ParahoricLevel.UnitaryBaseChange
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableFamilies.SymmetricPowerPurity
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.DegreeShiftingStatement
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.ParahoricLevel.FrobeniusFlagRoots
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.DeRhamLifting
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableDeformations.IsomorphismInvariance
import Gln.Functoriality.SmallRank.NumberFields.CMFields.CMChainDegree
open scoped Matrix Classical NumberField Pointwise
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField
open AutomorphyLiftingStatement hiding Pl
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedVariables false

noncomputable section
namespace SemistableCompatibility

theorem liftingWithMonodromyAtP_of_hypotheses (hP : ChangeOfWeight.T.LiftingWithWeightChange) (hD : SemistableCompatibility.T.IwahoriDegreeShifting) (hA : SemistableCompatibility.T.SemistableLocalConditionsAtP) (l3 : RegularReciprocity.St.GaloisRepExistsConjUnramified) (iwP : AutomorphyLifting.T.PotentiallyIwahoriLevel)
    (hB : ChangeOfWeight.T.BcY) (b2 : DeRhamReciprocity.FrattiniAvoidFieldKeepsJointImage) (b3 : DeRhamReciprocity.AvoidFieldsAndWitnesses) :
    SemistableCompatibility.T.LiftingWithMonodromyAtP := by
  intro p n₀ m _ ι K Y _ μ μ' R R' π' n1 fK mu av rep unr aut cg span off drR reg drR' pure stb
  obtain ⟨lo, hi, lohi, hD'⟩ := hD (n₀ * m) n1
  obtain ⟨rad, radp, hDS⟩ := hD' p
  have : FiniteDimensional ℚ K := fK.1.fd
  obtain ⟨K₁, ext0, tw0, bf0, kp0, hT⟩ := FieldTowerExistence.tower (N := K) b3 b2 (p ^ (2 * (n₀ * m))) fK av rep
    aut.att.1 inferInstance
  have fK₁ : Fd K₁ := bf0.fd
  have : FiniteDimensional ℚ K₁ := fK₁.1.fd
  have : NumberField K₁ := ⟨⟩
  have KK : K ≤ K₁ := FramedDeformation.TowerRegularityDescent.le_of_fieldTower tw0
  have gKK : Gal K₁ ≤ Gal K := NormFunctor.ConjugateBoxCondition.gal_anti KK
  have span₁ := NormFunctor.ConjugateBoxCondition.span_of_forall_exists_eq kp0 span
  have irr₁ : Irr (Gal K₁) (gen R') := FramedDeformation.IrreducibleOfSpan.irr_of_span (S := DeRhamReciprocity.RegularElements K₁ R') (fun x hx => hx.1.1) span₁.2
  obtain ⟨π'', aut₁, -, -⟩ := hB p (n₀ * m) ι K K₁ (hf (n₀ * m)) μ' R' π' (by omega) fK fK₁ KK aut irr₁
  have deg : ∀ L' : Fld, K₁ ≤ L' → FiniteDimensional ℚ L' → ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P →
      2 * (n₀ * m) ≤ PerfectRingCohomology.deg p L' P := fun L' h fd P hP hl =>
    (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).1
      (((hT P hP hl).2 L' h fd).trans (ResidueCardinalityBound.qqDeg p L' P fd hP hl))
  obtain ⟨BR, hBR⟩ := unr
  obtain ⟨L, _, π, wt, ext1, att, wtπ, wtH⟩ := SemistableLiftingCore.core hP hA l3 iwP BlockC.boxSLaw (Main1.algBox A.weilDeligneOfPeriodMatrix_holds) hB b2 b3 p n₀ m ι K₁ Y μ μ' R R'
    π'' lo hi lohi rad radp hDS n1 fK₁ (fun z hz => KK (mu z hz)) av.fin (NormFunctor.ConjugateBoxCondition.isRep_mono gKK rep)
    ⟨BR, fun P hP o => NormFunctor.ConjugateBoxCondition.unram_mono gKK (hBR P hP o)⟩ aut₁ (fun x hx => cg x (gKK hx)) span₁
    (fun P hP hp => ⟨NormFunctor.ConjugateBoxCondition.monEq_mono gKK (off P hP hp).1, NormFunctor.ConjugateBoxCondition.generic_mono₂ fK₁.1.fd KK (off P hP hp).2⟩)
    (DeRhamWeightBounds.drW_of_le inferInstance KK drR) reg (DeRhamWeightBounds.drW_of_le inferInstance KK drR') pure stb deg
    (fun L _ _ π S aut sph offp mat => InitialPurity.seedPure n1 aut sph offp mat)
    (InitialAutomorphicPoint.seedP (NormFunctor.ConjugateBoxCondition.isRep_mono gKK aut.att.1) (DeRhamWeightBounds.drW_of_le inferInstance KK drR'))
  have ext := b3.2.1 K K₁ L Y Y ext0 ext1 le_rfl
  have : IsCMField L := LocallySymmetricDeRham.HeckeIwahoriComparison.cm_of ext.fd.1
  obtain ⟨e, π₀, aut0, -⟩ := NormFunctor.C.endN_holds₂ p (n₀ * m) ι μ L R π wt (by omega) reg wtπ wtH att
  exact ⟨L, inferInstance, e, π₀, ext, aut0⟩

end SemistableCompatibility
