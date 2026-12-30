import Gln.Reciprocity.RegularWeight.AutomorphicForms.AutomorphyLifting.HodgeTateWeightComparison
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Automorphy.AttachedRepresentations
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.IsobaricMembers
import Gln.Reciprocity.RegularWeight.NumberFields.CMFields.ComplexConjugation
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PotentiallyCrystalline.FiniteHodgeTateWeights
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.NormFunctor.CohomologicalTriviality
section

open scoped Classical NumberField Pointwise
open CharactersWithLocalConditions NumberField
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl)
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedVariables false

noncomputable section
namespace NormFunctor.SphericalMatching
variable {l : ℕ} [Fact l.Prime] {m : ℕ} {L : Fld} [NumberField L]

theorem regularAlgebraic_of_autB (hn : 1 < m) (ι : Ql l ≃+* ℂ) {μ : LocalLiftingRing.HodgeTateWeightFamily l} {r : Rep m (Ol l)} {b : Prop}
    {π : Cusp L (Fin m)} (A : DeRhamReciprocity.IsAttachedToUnitaryCuspForm b L ι (AutomorphyLifting.E.hf m) μ r π) : π.IsRegularAlgebraic := by
  apply AutomorphyLifting.E.IsobaricFrobeniusEigenvalues.regularAlgebraic_of_inf_eq_map_nodup π
  · intro τ
    obtain ⟨j, e⟩ := FramedDeformation.CrystallineLiftingExtension.ext_j ι τ
    rw [← e, A.inf j, Multiset.card_map, (A.reg j).2]
  · intro τ
    obtain ⟨j, e⟩ := FramedDeformation.CrystallineLiftingExtension.ext_j ι τ
    refine ⟨(μ j).map fun a => (m : ℤ) - 1 - a,
      (A.reg j).1.map fun a b h => by omega, ?_⟩
    rw [← e, A.inf j, Multiset.map_map]
    congr 1
    funext a
    simp only [Function.comp, AutomorphyLifting.E.hf]
    push_cast [Nat.cast_sub (show 1 ≤ m by omega)]
    ring

theorem cc_ex : ∃ c : G, RegularReciprocity.St.IsComplexConjugationElement c ∧ AutomorphicRepresentationsGL.IsCx c := by
  obtain ⟨φ, -⟩ := CharactersWithLocalConditions.exists_ext ⊥ ((algebraMap ℚ ℂ).comp (IntermediateField.botEquiv ℚ Qb).toRingHom)
  obtain ⟨c, hc⟩ := CharactersWithLocalConditions.exists_conj φ
  exact ⟨c, ⟨φ, hc⟩, ⟨φ, hc⟩⟩

theorem unr_at {π : Cusp L (Fin m)} {w : Pl L} {P : Ideal Zb} (h : TameTaylorWilesSystems.Ov w P) (hs : (π.loc w).Sph) :
    SymmetricPowerDeduction.Loc.Unr (AutomorphicRepresentationsGL.Cusp.par (WeilDeligneTheory.ptP L inferInstance P h.1) π) := by
  have e := NormFunctor.SphericalLevelExistence.pt_v h h.1
  rw [← e] at hs
  exact ((LocalCoefficients.Det.parOps LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal) m (WeilDeligneTheory.ptP L inferInstance P h.1) π).2.2.2.2.2.1.1 hs

theorem frob (l3 : RegularReciprocity.St.GaloisRepExistsConjUnramified) (hm : 1 < m) [IsCMField L] {ι : Ql l ≃+* ℂ} {μ : LocalLiftingRing.HodgeTateWeightFamily l} {R' : Rep m (Ol l)}
    {π' : Cusp L (Fin m)} (A : DeRhamReciprocity.IsAttachedToUnitaryCuspForm False L ι (AutomorphyLifting.E.hf m) μ R' π') (hI : Irr (Gal L) (gen R')) :
    ∀ w P, TameTaylorWilesSystems.Ov w P → (l : Zb) ∉ P → (π'.loc w).Sph → (π'.loc (UnitaryLift.cP w)).Sph →
      UnitarySimilitudeShimura.HasFrobeniusCharpoly ι L P R' (UnitaryTraceFormula.NormalizedHeckePolynomial m w (AutomorphicTensorProduct.sat (π'.loc w))) := by
  intro w P hov hl s1 s2
  obtain ⟨c, hcc, hcx⟩ := cc_ex
  have hov' : TameTaylorWilesSystems.Ov (AutomorphyLiftingStatement.conjPlace L w) (c • P) := WeightedShifting.FrobeniusConjugation.liesOver_complexConj_smul hcx hov
  have hev : Even ((m : ℤ) - 1 - AutomorphyLifting.E.hf m) := by
    simp only [AutomorphyLifting.E.hf]; push_cast [Nat.cast_sub (show 1 ≤ m by omega)]; simp
  obtain ⟨σ', a', s', hu, hfr⟩ := RegularReciprocity.BaseChangeMemberGaloisRep.attachedConjugateForm' l3 l m ι L (Or.inr inferInstance) π' (AutomorphyLifting.E.hf m) R' P hov.1 c hcc
    hov'.1 (by omega) hev (regularAlgebraic_of_autB hm ι A) A.att hl (unr_at hov s1) (unr_at hov' s2)
  obtain ⟨X, hX⟩ := RegularReciprocity.ComplexConjugationOnCM.iso_of_attached_semisimple A.att (NormFunctor.AutomorphyLiftingRepresentations.semisimple_of_irreducible₅ hI) a' s'
  rw [NormFunctor.AutomorphyLiftingRepresentations.hp_eq (by omega) π' hov]
  exact DworkFamily.SatakeParameterLemmas.frobCharpoly_integral_lift ι hX hu hfr
end NormFunctor.SphericalMatching
end
end
section

set_option linter.unusedVariables false

namespace NormFunctor
theorem C.autWtN_holds : NormFunctor.C.AutWtN := by
  intro l3 l _ m ι μ L _ _ R' π' hm A hI
  exact ⟨NormFunctor.SphericalMatching.regularAlgebraic_of_autB hm ι A, NormFunctor.SphericalMatching.frob l3 hm A hI⟩

theorem C.endN_holds₂ : NormFunctor.C.EndN := NormFunctor.AbsoluteValueTwist.endN

theorem C.gramU_holds : NormFunctor.C.GramU := NormFunctor.GramMatrixNonvanishing.gramU
end NormFunctor
end
