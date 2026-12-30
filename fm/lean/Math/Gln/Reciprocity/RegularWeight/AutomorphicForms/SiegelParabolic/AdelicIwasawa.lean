import Gln.Reciprocity.RegularWeight.HeckeAlgebras.CosetSums.RightCosetRepresentatives
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.LeviImageOfLevel
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryFaces.GlobalIwasawa
import Gln.Reciprocity.RegularWeight.Heights.UnitaryReduction.MajorantBlocks
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.GlobalData
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryLevels.CharacterTwist
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa localComponentGL prodGL)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa siegel unitaryLocalComponent unitaryProductLevel₂ ix4)
open CharactersWithLocalConditions (Fld)
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality
namespace AdelicSiegelIwasawa
variable [Rank] {L : Fld} [NumberField L] [IsCMField L]

variable (L) in
def intAd : Subring (AutomorphicRepresentationsGL.FiniteAdeles₄ L) :=
  ⨅ w : Pl L, ((w.adicCompletionIntegers L).toSubring).comap (AutomorphicRepresentationsGL.ev w)

theorem mem_intAd {a : AutomorphicRepresentationsGL.FiniteAdeles₄ L} : a ∈ intAd L ↔ ∀ w, ‖AutomorphicRepresentationsGL.ev w a‖ ≤ 1 := by
  simp only [intAd, Subring.mem_iInf, Subring.mem_comap, ValuationSubring.mem_toSubring]
  refine forall_congr' fun w => ?_
  rw [ArithmeticGroupCohomology.HeightProductBounds.norm_le_one_iff, IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers]

theorem star_intAd (a : AutomorphicRepresentationsGL.FiniteAdeles₄ L) (ha : a ∈ intAd L) : star a ∈ intAd L :=
  mem_intAd.2 fun w => (WeightedShifting.UnitaryLevelLeviImage.star_norm w a).2 (mem_intAd.1 ha _)

def reindexGLFinSum : GL (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ L) ≃* GL (Fin (Rank.r + Rank.r)) (AutomorphicRepresentationsGL.FiniteAdeles₄ L) :=
  Units.mapEquiv (reindexAlgEquiv ℤ (AutomorphicRepresentationsGL.FiniteAdeles₄ L) finSumFinEquiv).toMulEquiv

theorem reindexGLFinSum_symm (g : GL (Fin (Rank.r + Rank.r)) (AutomorphicRepresentationsGL.FiniteAdeles₄ L)) (i j : UnitaryLift.EvenUnitaryIndex Rank.r) :
    (reindexGLFinSum.symm g).val i j = g.val (finSumFinEquiv i) (finSumFinEquiv j) := rfl

theorem toBlocks21_eq_zero_of_blockTriangular (g : GL (Fin (Rank.r + Rank.r)) (AutomorphicRepresentationsGL.FiniteAdeles₄ L))
    (hg : g.val.BlockTriangular fun x => decide (Rank.r ≤ x.val)) : ((reindexGLFinSum.symm g).val).toBlocks₂₁ = 0 := by
  refine Matrix.ext fun i j => ?_
  show (reindexGLFinSum.symm g).val (.inr i) (.inl j) = 0
  rw [reindexGLFinSum_symm]
  apply hg
  simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Nat.not_le.2 j.isLt]

theorem int_K (K1 : GL (Fin (Rank.r + Rank.r)) (AutomorphicRepresentationsGL.FiniteAdeles₄ L))
    (hK : ∀ w, localComponentGL w K1 ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (Rank.r + Rank.r))) :
    BlockIntegralUnitaryMatrices.HasEntriesInSubring (intAd L) (reindexGLFinSum.symm K1).val := by
  intro i j
  rw [reindexGLFinSum_symm, mem_intAd]
  intro w
  have h1 := hK w
  have := (SymplecticTransfer.mem_integralGLSubgroup.1 h1).1 (finSumFinEquiv i) (finSumFinEquiv j)
  rwa [WeightedShifting.BlockDiagonalLevel.cmp_ent] at this

theorem adelic_iwasawa_integral (h : UUa L) : ∃ k : UUa L, h * k⁻¹ ∈ siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L) ∧
    ∀ w, unitaryLocalComponent w k ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨hh, hk⟩ := WeightedShifting.GlobalIwasawaProof.globalIwasawaDecomposition_holds L 2 Rank.r Rank.r ∅ (reindexGLFinSum h.1)
  set K1 := hh.1⁻¹ * reindexGLFinSum h.1 with hK1
  have hk1 : ∀ w, localComponentGL w K1 ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (Rank.r + Rank.r)) := fun w => by
    simpa using Subgroup.mem_comap.1 (Subgroup.mem_iInf.1 hk w)
  have hK1' : ∀ w, localComponentGL w K1⁻¹ ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (Rank.r + Rank.r)) := fun w => by
    rw [map_inv]; exact Subgroup.inv_mem _ (hk1 w)
  have hbk : UnitaryLift.mat h = (reindexGLFinSum.symm hh.1).val * (reindexGLFinSum.symm K1).val := by
    rw [← Units.val_mul, ← map_mul, hK1, mul_inv_cancel_left, MulEquiv.symm_apply_apply]
  have hcb : (reindexGLFinSum.symm hh.1⁻¹).val * (reindexGLFinSum.symm hh.1).val = 1 := by
    rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
  have hka : (reindexGLFinSum.symm K1).val * (reindexGLFinSum.symm K1⁻¹).val = 1 := by
    rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
  obtain ⟨hI, hZ, hP⟩ := BlockIntegralUnitaryMatrices.iwasawa_toBlocks21_mul_inv_eq_zero h _ _ _ _ hbk hcb (toBlocks21_eq_zero_of_blockTriangular _ hh.2.1) (toBlocks21_eq_zero_of_blockTriangular _ hh.2.2) hka
  refine ⟨BlockIntegralUnitaryMatrices.kUni _ _ _ _ hI hZ, hP, fun w => ?_⟩
  have hkI := int_K K1 hk1
  have haI := int_K K1⁻¹ hK1'
  obtain ⟨-, -, hx, hy⟩ := BlockIntegralUnitaryMatrices.HasEntriesInSubring.blocks _ hkI
  obtain ⟨-, hu, -, hv⟩ := BlockIntegralUnitaryMatrices.HasEntriesInSubring.blocks _ haI
  obtain ⟨i1, i2⟩ := BlockIntegralUnitaryMatrices.kUni_int (intAd L) star_intAd _ _ _ _ hI hZ hx hy hu hv
  rw [WeightedShifting.UnitaryLevelLeviImage.unitaryComponent_mem_integralGL_iff_norm_entries_le_one]
  exact ⟨fun x y => mem_intAd.1 (i1 x y) w, fun x y => mem_intAd.1 (i2 x y) w⟩

theorem e_siegel (S : Finset (Pl L)) [∀ w, Decidable (w ∈ S)] (e : UUa L →* UUa L)
    (he : ∀ g w, unitaryLocalComponent w (e g) = if w ∈ S then unitaryLocalComponent w g else 1)
    (p : UUa L) (hp : p ∈ siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L)) : e p ∈ siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L) := by
  have hp' : (UnitaryLift.mat p).toBlocks₂₁ = 0 := hp
  show (UnitaryLift.mat (e p)).toBlocks₂₁ = 0
  refine Matrix.ext fun i j => AutomorphicRepresentationsGL.ext_ev fun w => ?_
  show AutomorphicRepresentationsGL.ev w (UnitaryLift.mat (e p) (.inr i) (.inl j)) = AutomorphicRepresentationsGL.ev w 0
  rw [← WeightedShifting.UnitaryLevelLeviImage.cmpUU_val_ix4, he, map_zero]
  split_ifs
  · rw [WeightedShifting.UnitaryLevelLeviImage.cmpUU_val_ix4, show UnitaryLift.mat p (.inr i) (.inl j) = 0 from congrFun (congrFun hp' i) j, map_zero]
  · rw [Units.val_one, Matrix.one_apply_ne (fun h => Sum.inr_ne_inl (ix4.injective h))]

theorem adelic_iwasawa_levelFullAtPrime (l : ℕ) (S : Finset (Pl L)) (Jt : AutomorphicCohomology.LocalLevelFamily L)
    (hoff : ∀ w ∉ S, Jt w = SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) (hS : ∀ w, UnitaryLift.cP w ∈ S ↔ w ∈ S) (h : UUa L)
    (hh : h ∈ Classicality.hU l S Jt) : ∃ p : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L), p.1 ∈ Classicality.hU l S Jt ∧ p.1⁻¹ * h ∈ Classicality.levelFullAtPrime l Jt := by
  classical
  obtain ⟨k, hk, hkK⟩ := AdelicSiegelIwasawa.adelic_iwasawa_integral h
  obtain ⟨e, he, -⟩ := UnitaryCusps.UnitarySymmetricSpace₂.unitarySPartExists_holds₂ L S hS
  set p0 := h * k⁻¹ with hp0
  have hep := e_siegel S e he p0 hk
  refine ⟨(⟨e p0, hep⟩ : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L))⁻¹ * ⟨p0, hk⟩, ?_, ?_⟩
  · show (e p0)⁻¹ * p0 ∈ Classicality.hU l S Jt
    refine Subgroup.mem_iInf.2 fun w => Subgroup.mem_comap.2 ?_
    beta_reduce
    by_cases hw : w ∈ S
    · rw [map_mul, map_inv, he, if_pos hw, inv_mul_cancel]; exact Subgroup.one_mem _
    · rw [if_neg (fun h => hw h.1)]; exact Subgroup.mem_top _
  · show ((e p0)⁻¹ * p0)⁻¹ * h ∈ Classicality.levelFullAtPrime l Jt
    refine Subgroup.mem_iInf.2 fun w => Subgroup.mem_comap.2 ?_
    beta_reduce
    by_cases hl : w ∈ UnitaryTraceFormula.ovP L l
    · rw [if_pos hl]; exact Subgroup.mem_top _
    rw [if_neg hl]
    have e1 : ((e p0)⁻¹ * p0)⁻¹ * h = p0⁻¹ * e p0 * h := by group
    have e2 : p0⁻¹ * h = k := by rw [hp0]; group
    by_cases hw : w ∈ S
    · rw [e1, map_mul, map_mul, he, if_pos hw, map_inv, inv_mul_cancel, one_mul]
      have := Subgroup.mem_comap.1 (Subgroup.mem_iInf.1 hh w)
      beta_reduce at this
      rwa [if_pos (show w ∈ S ∧ w ∉ UnitaryTraceFormula.ovP L l from ⟨hw, hl⟩)] at this
    · rw [e1, map_mul, map_mul, he, if_neg hw, mul_one, ← map_mul, e2, hoff w hw]
      exact hkK w
end AdelicSiegelIwasawa
end IntegralDuality
end
end
section
open ChangeOfWeight Filter NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl IsLev)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
open NormFunctor (LvJ levelAwayFromPrime)
open Classicality Classicality.SectionRestrictionMapDefs Classicality.T
noncomputable section
namespace IntegralDuality
theorem siegelIwasawaDecomposition_holds : SiegelIwasawaDecomposition := by
  intro _ L _ _ l q _ U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E _ _ _ _ Lc pv κ 𝒢 h1 h2 h3 h4 h5 h6 h7 h8
  obtain ⟨S₀, -, hshp⟩ := h7.shp
  refine fun h hh => AdelicSiegelIwasawa.adelic_iwasawa_levelFullAtPrime l S Jt hshp.off (fun w => ⟨fun hw => ?_, fun hw => (hshp.split w hw).2⟩) h hh
  have := (hshp.split _ hw).2
  simpa only [UnitaryLift.cP, AutomorphyLiftingStatement.cPl_cPl] using this
end IntegralDuality
end
end
