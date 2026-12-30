import Gln.Reciprocity.RegularWeight.PadicGroups.Parahorics.ProPIwahori
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.InducedEmbeddings
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.Twists
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.CuspidalSupport
import Gln.Functoriality.SmallRank.Analysis.IntegralTransforms.GammaVerticalStrips
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.SphericalHeckeOperators
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Eigensystems.FixedVectors
import Gln.Functoriality.SmallRank.HeckeAlgebras.SphericalOperators.SphericalVectors
import Gln.Reciprocity.RegularWeight.PadicGroups.JacquetModules.CommutingActions
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeMaps.ResidueCardinalityUnit
import Gln.Functoriality.SmallRank.TraceFormula.UnitarySpectralSide.FromTwistedTraceFormula
import Gln.Reciprocity.RegularWeight.PadicGroups.Parahorics.TaylorWilesParahoric
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.UnramifiedCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.IwahoriInertia.UnlinkedCharacters
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeMaps.SiegelCosetCounts
import Gln.Reciprocity.RegularWeight.PadicGroups.JacquetModules.ParabolicEmbedding
import Gln.Functoriality.SmallRank.GaloisRepresentations.Polarisable.Main
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
import Gln.Reciprocity.RegularWeight.Assembly.LocalGlobalCompatibility.GaloisPointsFromVanishing
import Gln.Reciprocity.RegularWeight.Assembly.LocalGlobalCompatibility.AnnihilationFromShifting
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.IntegralEntries
import Gln.Reciprocity.RegularWeight.Assembly.LocalGlobalCompatibility.DeepLevelFromVanishing
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TraceLimits.LeviLimit
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeightedPoints.Main
import Gln.Reciprocity.RegularWeight.Assembly.LocalGlobalCompatibility.AllWeightsConditional
section
open NumberField
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphicComparison (Rp GLv)
set_option linter.unusedVariables false
open scoped Classical TensorProduct
noncomputable section
namespace WeightedShifting
namespace LeviLevelFactorisation
variable {x : Pt} {m : ℕ}

def lev (b : GLv (Fin m) x.v) (hb : AutomorphicRepresentationsGL.Lc.IsUpperTriangular₂ b) (i : Fin (AutomorphicRepresentationsGL.borel m).r) : GL ((AutomorphicRepresentationsGL.borel m).B i) (AdelicSymplecticBasics.Fv x.k x.v) :=
  Matrix.GeneralLinearGroup.scalar _ (Units.mk0 (b.val i i) (AutomorphicRepresentationsGL.Lc.IsUpperTriangular₂.ne hb i))

theorem inQ (b : GLv (Fin m) x.v) (hb : AutomorphicRepresentationsGL.Lc.IsUpperTriangular₂ b) : (AutomorphicRepresentationsGL.borel m).HasLeviComponent (lev b hb) b := by
  refine ⟨fun a c h => hb a c h, fun i a c => ?_⟩
  obtain ⟨a, ha⟩ := a
  obtain ⟨c, hc⟩ := c
  have h1 : a = i := ha
  have h2 : c = i := hc
  subst h1; subst h2
  simp [lev, Matrix.GeneralLinearGroup.coe_scalar]

theorem det_lev (b : GLv (Fin m) x.v) (hb : AutomorphicRepresentationsGL.Lc.IsUpperTriangular₂ b) (i : Fin (AutomorphicRepresentationsGL.borel m).r) :
    ((lev b hb i).val).det = b.val i i := by
  have : Subsingleton ((AutomorphicRepresentationsGL.borel m).B i) := ⟨fun p q => Subtype.ext (p.2.trans q.2.symm)⟩
  rw [Matrix.det_eq_elem_of_subsingleton _ (⟨i, rfl⟩ : (AutomorphicRepresentationsGL.borel m).B i)]
  simp [lev, Matrix.GeneralLinearGroup.coe_scalar]

variable (ξ : Fin m → BaseChangeAndInduction.Chr x)
def phi : (⨂[ℂ] i : Fin (AutomorphicRepresentationsGL.borel m).r, (TameTaylorWilesSystems.ParahoricBlocks.pc (x := x) (ι := (AutomorphicRepresentationsGL.borel m).B i) (ξ i)).Y) ≃ₗ[ℂ] ℂ :=
  (PiTensorProduct.constantBaseRingEquiv (Fin (AutomorphicRepresentationsGL.borel m).r) ℂ).toLinearEquiv

def toC {ξ0 : BaseChangeAndInduction.Chr x} {ι : Type} [Fintype ι] [DecidableEq ι] (y : (TameTaylorWilesSystems.ParahoricBlocks.pc (x := x) (ι := ι) ξ0).Y) : ℂ := y

theorem levi_projection_aux_apply {ξ0 : BaseChangeAndInduction.Chr x} {ι : Type} [Fintype ι] [DecidableEq ι] (g : GL ι (AdelicSymplecticBasics.Fv x.k x.v))
    (y : (TameTaylorWilesSystems.ParahoricBlocks.pc (x := x) (ι := ι) ξ0).Y) :
    toC ((TameTaylorWilesSystems.ParahoricBlocks.pc (x := x) (ι := ι) ξ0).π g y) = ((ξ0 (Matrix.GeneralLinearGroup.det g) : ℂˣ) : ℂ) * toC y := rfl

theorem phi_tprod (v : ∀ i : Fin (AutomorphicRepresentationsGL.borel m).r, (TameTaylorWilesSystems.ParahoricBlocks.pc (x := x) (ι := (AutomorphicRepresentationsGL.borel m).B i) (ξ i)).Y) :
    phi ξ (PiTensorProduct.tprod ℂ v) = ∏ i, toC (v i) :=
  PiTensorProduct.constantBaseRingEquiv_tprod _

theorem phi_map (L : ∀ i : Fin (AutomorphicRepresentationsGL.borel m).r, GL ((AutomorphicRepresentationsGL.borel m).B i) (AdelicSymplecticBasics.Fv x.k x.v))
    (t : ⨂[ℂ] i : Fin (AutomorphicRepresentationsGL.borel m).r, (TameTaylorWilesSystems.ParahoricBlocks.pc (x := x) (ι := (AutomorphicRepresentationsGL.borel m).B i) (ξ i)).Y) :
    phi ξ (PiTensorProduct.map (fun i => (TameTaylorWilesSystems.ParahoricBlocks.pc (x := x) (ι := (AutomorphicRepresentationsGL.borel m).B i) (ξ i)).π (L i)) t) =
      (∏ i : Fin (AutomorphicRepresentationsGL.borel m).r, ((ξ i (Matrix.GeneralLinearGroup.det (L i)) : ℂˣ) : ℂ)) * phi ξ t := by
  have : (phi ξ).toLinearMap ∘ₗ PiTensorProduct.map (fun i => (TameTaylorWilesSystems.ParahoricBlocks.pc (x := x) (ι := (AutomorphicRepresentationsGL.borel m).B i) (ξ i)).π (L i)) =
      (∏ i : Fin (AutomorphicRepresentationsGL.borel m).r, ((ξ i (Matrix.GeneralLinearGroup.det (L i)) : ℂˣ) : ℂ)) • (phi ξ).toLinearMap := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.coe_comp, Function.comp_apply,
      PiTensorProduct.map_tprod, LinearEquiv.coe_coe, LinearMap.smul_apply, smul_eq_mul]
    rw [phi_tprod, phi_tprod]
    simp only [levi_projection_aux_apply]
    exact Finset.prod_mul_distrib
  exact LinearMap.congr_fun this t

theorem norm_ne (b : GLv (Fin m) x.v) (hb : AutomorphicRepresentationsGL.Lc.IsUpperTriangular₂ b) (a : Fin m) : ((‖b.val a a‖ : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (AutomorphicRepresentationsGL.Lc.IsUpperTriangular₂.ne hb a))

theorem fac (z : Fin m → ℂ) (b : GLv (Fin m) x.v) (hb : AutomorphicRepresentationsGL.Lc.IsUpperTriangular₂ b) (i : Fin (AutomorphicRepresentationsGL.borel m).r) :
    ((‖((lev b hb i).val).det‖ : ℝ) : ℂ) ^ ((0 : Fin (AutomorphicRepresentationsGL.borel m).r → ℂ) i + (AutomorphicRepresentationsGL.borel m).rho i) *
      ((BaseChangeAndInduction.nu x (z i) (Matrix.GeneralLinearGroup.det (lev b hb i)) : ℂˣ) : ℂ) =
    ((‖b.val i i‖ : ℝ) : ℂ) ^ (z i + (AutomorphicRepresentationsGL.borel m).rho i) := by
  have e1 : ((BaseChangeAndInduction.nu x (z i) (Matrix.GeneralLinearGroup.det (lev b hb i)) : ℂˣ) : ℂ) =
      ((‖b.val i i‖ : ℝ) : ℂ) ^ z i := by
    rw [show BaseChangeAndInduction.nu x (z i) = WeilDeligneTheory.E.om x (z i) from rfl, AutomorphicRepresentationsGL.Lc.om_eq_norm_cpow]
    congr 3
    rw [Matrix.GeneralLinearGroup.val_det_apply, det_lev]
  rw [e1, det_lev, Pi.zero_apply, zero_add, ← Complex.cpow_add _ _ (norm_ne b hb i), add_comm]

theorem key {ρ : Rp (GLv (Fin m) x.v)} (hg : ρ.Good) (z : Fin m → ℂ)
    (he : AutomorphicRepresentationsGL.Lc.Emb (AutomorphicComparison.ParabolicInducedSpace (AutomorphicRepresentationsGL.borel m) (fun i => TameTaylorWilesSystems.ParahoricBlocks.pc (BaseChangeAndInduction.nu x (z i))) 0) ρ) :
    ∃ l : ρ.Y →ₗ[ℂ] ℂ, l ≠ 0 ∧ ∀ b, AutomorphicRepresentationsGL.Lc.IsUpperTriangular₂ b → ∀ y,
      l (ρ.π b y) = (∏ a : Fin m, ((‖b.val a a‖ : ℝ) : ℂ) ^ (z a + (AutomorphicRepresentationsGL.borel m).rho a)) * l y := by
  obtain ⟨q, q0, hq⟩ := (AutomorphicRepresentationsGL.Lc.emb_fr hg).1 he
  refine ⟨(phi (fun i => BaseChangeAndInduction.nu x (z i))).toLinearMap ∘ₗ q, fun e => q0 (LinearMap.ext fun y => ?_), fun b hb y => ?_⟩
  · have := LinearMap.congr_fun e y
    simpa using this
  · rw [LinearMap.comp_apply, hq (lev b hb) b y (inQ b hb), AutomorphicRepresentationsGL.Lc.act, LinearMap.smul_apply, map_smul,
      LinearEquiv.coe_coe, phi_map, smul_eq_mul, LinearMap.comp_apply, LinearEquiv.coe_coe, ← mul_assoc,
      ← Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_congr rfl fun i _ => fac z b hb i

end LeviLevelFactorisation
end WeightedShifting
end
end
section
open NumberField
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphicComparison (Rp GLv)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace TriangularHeckeSatakeEquality
variable {x : Pt} {m : ℕ}

theorem upperTriangular_and_diag_eq_one_of_mem_un (u : GLv (Fin m) x.v) (hu : u ∈ TameTaylorWilesSystems.ParahoricBlocks.UpperUnipotentGroup₃ x.v m) : AutomorphicRepresentationsGL.Lc.IsUpperTriangular₂ u ∧ ∀ a, u.val a a = 1 := by
  refine ⟨fun a c h => ?_, fun a => ?_⟩
  · rw [TameTaylorWilesSystems.ParahoricBlocks.unipotent_entry_eq_one_of_le hu a c h.le, Matrix.one_apply_ne h.ne']
  · rw [TameTaylorWilesSystems.ParahoricBlocks.unipotent_entry_eq_one_of_le hu a a le_rfl, Matrix.one_apply_eq]

theorem diagonal_upperTriangular_and_apply (d : Fin m → (TameTaylorWilesSystems.Fv x.v)ˣ) : AutomorphicRepresentationsGL.Lc.IsUpperTriangular₂ (TameTaylorWilesSystems.ParahoricBlocks.dgU d) ∧ ∀ a, (TameTaylorWilesSystems.ParahoricBlocks.dgU d).val a a = d a := by
  refine ⟨fun a c h => ?_, fun a => ?_⟩
  · rw [TameTaylorWilesSystems.ParahoricBlocks.localDiagonal_val, Matrix.diagonal_apply_ne _ h.ne']
  · rw [TameTaylorWilesSystems.ParahoricBlocks.localDiagonal_val, Matrix.diagonal_apply_eq]

theorem torusCharacter_normPower_eq_prod (z : Fin m → ℂ) (d : Fin m → (TameTaylorWilesSystems.Fv x.v)ˣ) :
    torC (fun i => BaseChangeAndInduction.nu x (z i)) d = ∏ a : Fin m, ((‖(d a : TameTaylorWilesSystems.Fv x.v)‖ : ℝ) : ℂ) ^ (z a + (AutomorphicRepresentationsGL.borel m).rho a) := by
  unfold torC
  rw [Units.coe_prod]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [MonoidHom.mul_apply, Units.val_mul]
  show ((WeilDeligneTheory.E.om x (z a) (d a) : ℂˣ) : ℂ) * ((TameTaylorWilesSystems.ParahoricBlocks.nh x.v (SymplecticTransfer.Blocks.rho (AutomorphicRepresentationsGL.borel m) a) (d a) : ℂˣ) : ℂ) = _
  rw [AutomorphicRepresentationsGL.Lc.om_eq_norm_cpow, TameTaylorWilesSystems.ParahoricBlocks.normCharacter_val,
    ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (d a).ne_zero))]

theorem exists_unipotentInvariant_torusEigenfunctional {ρ : Rp (GLv (Fin m) x.v)} (hg : ρ.Good) (z : Fin m → ℂ)
    (he : AutomorphicRepresentationsGL.Lc.Emb (AutomorphicComparison.ParabolicInducedSpace (AutomorphicRepresentationsGL.borel m) (fun i => TameTaylorWilesSystems.ParahoricBlocks.pc (BaseChangeAndInduction.nu x (z i))) 0) ρ) :
    ∃ l : ρ.Y →ₗ[ℂ] ℂ, l ≠ 0 ∧ (∀ g ∈ TameTaylorWilesSystems.ParahoricBlocks.UpperUnipotentGroup₃ x.v m, ∀ v, l (ρ.π g v) = l v) ∧
      ∀ d v, l (ρ.π (TameTaylorWilesSystems.ParahoricBlocks.dgU d) v) = torC (fun i => BaseChangeAndInduction.nu x (z i)) d * l v := by
  obtain ⟨l, l0, hl⟩ := LeviLevelFactorisation.key hg z he
  refine ⟨l, l0, fun g hg v => ?_, fun d v => ?_⟩
  · rw [hl g (upperTriangular_and_diag_eq_one_of_mem_un g hg).1]
    simp [(upperTriangular_and_diag_eq_one_of_mem_un g hg).2]
  · rw [hl _ (diagonal_upperTriangular_and_apply d).1, torusCharacter_normPower_eq_prod]
    simp only [(diagonal_upperTriangular_and_apply d).2]

theorem hecke {ρ : Rp (GLv (Fin m) x.v)} (hg : ρ.Good) (hs : ρ.Sph) (z : Fin m → ℂ)
    (he : AutomorphicRepresentationsGL.Lc.Emb (AutomorphicComparison.ParabolicInducedSpace (AutomorphicRepresentationsGL.borel m) (fun i => TameTaylorWilesSystems.ParahoricBlocks.pc (BaseChangeAndInduction.nu x (z i))) 0) ρ) :
    AutomorphicRepresentationsGL.HeckeM ρ (fun a => (SymplecticTransfer.qv x.v : ℂ) ^ (-z a)) := by
  obtain ⟨l, l0, hl⟩ := LeviLevelFactorisation.key hg z he
  have hb : AutomorphicRepresentationsGL.Lc.HasBorelExponent ρ (fun a => z a + (AutomorphicRepresentationsGL.borel m).rho a) := ⟨l, l0, hl⟩
  refine ⟨hs, _, (AutomorphicRepresentationsGL.Lc.HasBorelExponent.emb hg AutomorphicRepresentationsGL.Lc.rho_borel hb).subquotient_of_embedding, fun a => ?_⟩
  rw [AutomorphicRepresentationsGL.Lc.rho_borel]
  ring_nf

theorem sat_eq {ρ : Rp (GLv (Fin m) x.v)} (hg : ρ.Good) (hs : ρ.Sph) (z : Fin m → ℂ)
    (he : AutomorphicRepresentationsGL.Lc.Emb (AutomorphicComparison.ParabolicInducedSpace (AutomorphicRepresentationsGL.borel m) (fun i => TameTaylorWilesSystems.ParahoricBlocks.pc (BaseChangeAndInduction.nu x (z i))) 0) ρ) :
    AutomorphicTensorProduct.sat ρ = AutomorphicRepresentationsGL.ms (fun a => (SymplecticTransfer.qv x.v : ℂ) ^ (-z a)) := by
  obtain ⟨β, hβ, es⟩ := TameTaylorWilesSystems.sat_spec hg hs
  rw [es, RankinSelbergTheory.GammaVerticalStrips.satakeMultiset_twist_absDet hβ hg.1 (hecke hg hs z he) hg.1 (LinearEquiv.refl ℂ _) 0 (fun g y => by simp)]
  simp

end TriangularHeckeSatakeEquality
end WeightedShifting
end
end
section
open NumberField
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphicComparison (Rp GLv)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace SatakeEigenvalueEquality

theorem ev_eq {x : Pt} {m : ℕ} (z : Fin m → ℂ) (k : Fin (m + 1)) :
    UnitaryTraceFormula.ev x.v m k ((AutomorphicRepresentationsGL.ms fun a => (SymplecticTransfer.qv x.v : ℂ) ^ (-z a)).map (·⁻¹)) =
      (Ideal.absNorm x.v.asIdeal : ℂ) ^ ((((k : ℕ) : ℂ) * ((m : ℂ) - (k : ℕ))) / 2) *
        (Finset.univ.val.map fun i => (Ideal.absNorm x.v.asIdeal : ℂ) ^ z i).esymm k := by
  have hq : ((SymplecticTransfer.qv x.v : ℝ) : ℂ) = (Ideal.absNorm x.v.asIdeal : ℂ) := by simp [SymplecticTransfer.qv]
  have hk : (k : ℕ) ≤ m := Nat.lt_succ_iff.1 k.2
  unfold UnitaryTraceFormula.ev AutomorphicRepresentationsGL.ms
  rw [Multiset.map_map, hq]
  congr 2
  · push_cast [Nat.cast_sub hk]
    ring
  · refine Multiset.map_congr rfl fun a _ => ?_
    simp [Function.comp, Complex.cpow_neg]

end SatakeEigenvalueEquality

theorem principalSeriesBlockEigenvalue_holds : PrincipalSeriesBlockEigenvalue := by
  intro x m ρ z hm hg he
  refine ⟨TriangularHeckeSatakeEquality.exists_unipotentInvariant_torusEigenfunctional hg z he, fun y hy k => ?_⟩
  by_cases y0 : y = 0
  · subst y0
    simp
  have hs : ρ.Sph := ⟨y, y0, hy⟩
  rw [AutomorphicCohomology.DoubleCosetOrbitIsotypic.act_dbl ρ _ _ (UnitaryTraceFormula.LocalRepresentationTraces.finite_doubleCoset_maximalCompact _) y, UnitaryTraceFormula.LocalRepresentationTraces.heckeOperator_inv_eq_smul_of_spherical hg hs (Nat.lt_succ_iff.1 k.2) hy,
    TriangularHeckeSatakeEquality.sat_eq hg hs z he, SatakeEigenvalueEquality.ev_eq]

end WeightedShifting

end
end
section
namespace WeightedShifting
theorem galoisShapeOfTraces_holds : GaloisShapeOfTraces :=
  PrincipalSeriesShape.galoisShapeOfTraces_of_shapeConditions ShapeIntegrality.shInt_holds ShapeRamification.shapeConditionOne_holds ShapeConjugateSelfDual.shapeConditionTwo_holds ShapeConjugateSelfDual.shapeConditionThree_holds
theorem blkTwo_closed : BlkTwo := blkTwo_of sphericalEmbedsInPrincipalSeries_holds principalSeriesBlockEigenvalue_holds
theorem twoAb_closed : TwoAb := twoAbOf_holds blkTwo_closed
end WeightedShifting
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryLift (cP)
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace GaloisDataAtPlace
theorem gal_at (hGP : UnitaryTraceFormula.GaloisPrincipalSeriesSplit) (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ)
    (hUn : AutomorphicTensorProduct.IsUnramifiedCMField F) (N : ℕ) (Pi : AutomorphicRepresentationsGL.Cusp F (Fin N)) (r : Rep N (Ol p)) (hN : 0 < N) (rc : Pi.IsRegularAlgebraicConjSelfDual)
    (hcont : IsRep (Gal F) r) (hss : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal F) (AutomorphyLiftingStatement.gen r))
    (hfr : ∀ (v : Pl F) (o : UnitarySimilitudeShimura.Over F v), v ∉ UnitaryTraceFormula.ovP F p → (Pi.loc v).Sph →
      UnitarySimilitudeShimura.HasFrobeniusCharpoly ι F o.P r (UnitaryTraceFormula.NormalizedHeckePolynomial N v (AutomorphicTensorProduct.sat (Pi.loc v))))
    (w : Pl F) (hs : cP w ≠ w) (hwp : w ∉ UnitaryTraceFormula.ovP F p) (P' : Ideal Zb) (hw : TameTaylorWilesSystems.Ov w P')
    (ξ : Fin N → BaseChangeAndInduction.Chr (WeilDeligneTheory.ptV F w)) (hξc : ∀ i, Continuous (ξ i))
    (hsupp : LocalHarmonicAnalysis.LinkedSegments.supp (LocalHarmonicAnalysis.LinkedSegments.cl (x := WeilDeligneTheory.ptV F w) (Pi.loc w)) = Finset.univ.val.map fun i => BaseChangeAndInduction.ch (ξ i))
    (hunl : ∀ i j, ξ i ≠ ξ j * BaseChangeAndInduction.nu (WeilDeligneTheory.ptV F w) 1) :
    (∃ e : ℕ, 0 < e ∧ ∀ g ∈ Ine P' ⊓ Gal F, r g ^ e = 1) ∧
    ∀ g ∈ loc F P', ∀ t : (Fv F w)ˣ, TameTaylorWilesSystems.rc w P' g = t → ι (AutomorphyLiftingStatement.gen r g).val.trace =
      ∑ i, (ξ i t : ℂ) * (Ideal.absNorm w.asIdeal : ℂ) ^ (-(WeilDeligneTheory.E.F.od (v := w) t : ℂ) * ((1 - (N : ℂ)) / 2)) := by
  have hP := hw.1
  have hl := ResidueCardUnit.p_notMem hwp hw
  obtain rfl : (PolarisedDeformation.pt F P' hP).v = w := TameTaylorWilesSystems.S1.place_eq_of_over hw hP
  let ξ' : Fin N → BaseChangeAndInduction.Chr (PolarisedDeformation.pt F P' hP) := ξ
  have hunl' : ∀ i j, ξ' i ≠ ξ' j * BaseChangeAndInduction.nu (PolarisedDeformation.pt F P' hP) 1 := fun i j e => by
    apply hunl i j
    ext t
    have h := congrArg (fun f : BaseChangeAndInduction.Chr (PolarisedDeformation.pt F P' hP) => (f t : ℂ)) e
    simp only [MonoidHom.mul_apply, Units.val_mul, ResidueCardUnit.nu_val] at h ⊢
    exact h
  obtain ⟨hfin, htr⟩ := hGP F p ι hUn N Pi r hN rc hcont hss hfr P' hP hl ((UnitaryTraceFormula.TwistedSpectralSide.split_iff _).2 hs) ξ' hξc hsupp hunl'
  refine ⟨hfin, fun g hg t ht => ?_⟩
  obtain ⟨hW', ht'⟩ := TameTaylorWilesSystems.S1.rc_unit hP t ht
  rw [htr ⟨g, hW'⟩]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [WeilDeligneTheory.chQ, WeilDeligneTheory.subgroupExtendByZero₃, dif_pos hW']
  rw [ht']
  erw [MonoidHom.mul_apply, Units.val_mul, ResidueCardUnit.nu_val]
  rfl
end GaloisDataAtPlace
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open AutomorphicComparison (Rp GLv)
open IwahoriModel (Rank)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace BlockParabolicMatrices
def IsBlockUnipotentMatrix {A : Type} [CommRing A] {N : ℕ} (m : ℕ) (X : Matrix (Fin N) (Fin N) A) : Prop :=
  ∀ i j : Fin N, ¬ (i.val < m ∧ m ≤ j.val) → X i j = (1 : Matrix (Fin N) (Fin N) A) i j
theorem sqz {A : Type} [CommRing A] {N m : ℕ} {X Y : Matrix (Fin N) (Fin N) A} (hX : IsBlockUnipotentMatrix m X) (hY : IsBlockUnipotentMatrix m Y) :
    (X - 1) * (Y - 1) = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : k.val < m
  · rw [Matrix.sub_apply, hX i k (by omega), sub_self, zero_mul]
  · by_cases hj : m ≤ j.val
    · rw [Matrix.sub_apply (A := Y), hY k j (by omega), sub_self, mul_zero]
    · rw [Matrix.sub_apply (A := Y), hY k j (by omega), sub_self, mul_zero]
theorem blockUnipotent_mul_eq_add_sub_one {A : Type} [CommRing A] {N m : ℕ} {X Y : Matrix (Fin N) (Fin N) A} (hX : IsBlockUnipotentMatrix m X) (hY : IsBlockUnipotentMatrix m Y) :
    X * Y = X + Y - 1 := by
  have h := sqz hX hY
  have e : X * Y = (X - 1) * (Y - 1) + (X + Y - 1) := by noncomm_ring
  rw [e, h, zero_add]
theorem isBlockUnipotentMatrix_mul {A : Type} [CommRing A] {N m : ℕ} {X Y : Matrix (Fin N) (Fin N) A} (hX : IsBlockUnipotentMatrix m X) (hY : IsBlockUnipotentMatrix m Y) :
    IsBlockUnipotentMatrix m (X * Y) := by
  intro i j h
  rw [blockUnipotent_mul_eq_add_sub_one hX hY, Matrix.sub_apply, Matrix.add_apply, hX i j h, hY i j h, add_sub_cancel_right]
theorem isBlockUnipotentMatrix_inv {A : Type} [CommRing A] {N m : ℕ} {g : GL (Fin N) A} (hg : IsBlockUnipotentMatrix m g.val) : IsBlockUnipotentMatrix m (g⁻¹).val := by
  have e1 : g.val * (1 + (1 - g.val)) = 1 := by
    have h := blockUnipotent_mul_eq_add_sub_one hg hg
    have e : g.val * (1 + (1 - g.val)) = g.val + g.val - g.val * g.val := by noncomm_ring
    rw [e, h]; noncomm_ring
  have e2 : (g⁻¹).val = 1 + (1 - g.val) := by
    calc (g⁻¹).val = (g⁻¹).val * (g.val * (1 + (1 - g.val))) := by rw [e1, Matrix.mul_one]
      _ = 1 + (1 - g.val) := by rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  intro i j h
  rw [e2, Matrix.add_apply, Matrix.sub_apply, hg i j h, sub_self, add_zero]
def blockUnipotentRadical₂ (A : Type) [CommRing A] (N m : ℕ) : Subgroup (GL (Fin N) A) where
  carrier := {g | InRad m g}
  one_mem' := fun i j _ => rfl
  mul_mem' := fun ha hb => isBlockUnipotentMatrix_mul ha hb
  inv_mem' := fun ha => isBlockUnipotentMatrix_inv ha
end BlockParabolicMatrices
theorem gExRad_holds : GExRad := fun x => ⟨BlockParabolicMatrices.blockUnipotentRadical₂ _ _ _, fun g => Iff.rfl⟩
namespace BlockParabolicMatrices
theorem bv [Rank] {A : Type} [CommRing A] (a b : GL (Fin Rank.r) A) (i j : Fin (2 * Rank.r)) :
    (reFin.symm (AutomorphicCohomology.blockDiagonalGL Rank.r Rank.r (a, b))).val i j =
      if h : i.val < Rank.r ∧ j.val < Rank.r then a.val ⟨i, h.1⟩ ⟨j, h.2⟩
      else if h' : Rank.r ≤ i.val ∧ Rank.r ≤ j.val then b.val ⟨i - Rank.r, by omega⟩ ⟨j - Rank.r, by omega⟩ else 0 := by
  rw [ReindexTransfer.reFin_symm_val, AutomorphicCohomology.BlockMatrixDecomposition.blockDiagonalGL_val]
  have ci : ∀ k : Fin (2 * Rank.r), Fin.cast (two_mul Rank.r) k = finSumFinEquiv
      (if h : k.val < Rank.r then Sum.inl ⟨k, h⟩ else Sum.inr ⟨k - Rank.r, by omega⟩) := by
    intro k
    by_cases h : k.val < Rank.r
    · rw [dif_pos h]; ext; simp
    · rw [dif_neg h]; ext; simp; omega
  rw [ci i, ci j, AutomorphicCohomology.BlockMatrixDecomposition.rx_finSumFinEquiv]
  by_cases hi : i.val < Rank.r <;> by_cases hj : j.val < Rank.r
  · simp [hi, hj]
  · simp [hi, hj, not_le.2 hi]
  · simp [hi, hj, not_le.2 hj]
  · simp [hi, hj, not_lt.1 hi, not_lt.1 hj]
theorem upperLeftEmbedding_val_apply [Rank] {A : Type} [CommRing A] (g : GL (Fin Rank.r) A) (i j : Fin (2 * Rank.r)) :
    (firstDiagonalBlock g).val i j = if h : i.val < Rank.r ∧ j.val < Rank.r then g.val ⟨i, h.1⟩ ⟨j, h.2⟩
      else (1 : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) A) i j := by
  show (reFin.symm (AutomorphicCohomology.blockDiagonalGL Rank.r Rank.r (g, 1))).val i j = _
  rw [bv]
  by_cases h : i.val < Rank.r ∧ j.val < Rank.r
  · rw [dif_pos h, dif_pos h]
  · rw [dif_neg h, dif_neg h]
    by_cases h' : Rank.r ≤ i.val ∧ Rank.r ≤ j.val
    · rw [dif_pos h', Units.val_one]
      by_cases e : i = j
      · subst e; simp
      · rw [Matrix.one_apply_ne e, Matrix.one_apply_ne]
        intro e'; apply e; ext; simp only [Fin.ext_iff] at e'; omega
    · rw [dif_neg h', Matrix.one_apply_ne]; intro e; subst e; omega
theorem lowerRightEmbedding_val_apply [Rank] {A : Type} [CommRing A] (g : GL (Fin Rank.r) A) (i j : Fin (2 * Rank.r)) :
    (secondDiagonalBlock g).val i j = if h : Rank.r ≤ i.val ∧ Rank.r ≤ j.val then
      g.val ⟨i - Rank.r, by omega⟩ ⟨j - Rank.r, by omega⟩
      else (1 : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) A) i j := by
  show (reFin.symm (AutomorphicCohomology.blockDiagonalGL Rank.r Rank.r (1, g))).val i j = _
  rw [bv]
  by_cases h : i.val < Rank.r ∧ j.val < Rank.r
  · rw [dif_pos h, dif_neg (by omega)]; simp [Matrix.one_apply, Fin.ext_iff]
  · rw [dif_neg h]
    by_cases h' : Rank.r ≤ i.val ∧ Rank.r ≤ j.val
    · rw [dif_pos h', dif_pos h']
    · rw [dif_neg h', dif_neg h', Matrix.one_apply_ne]; intro e; subst e; omega
end BlockParabolicMatrices
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open AutomorphicComparison (Rp GLv)
open IwahoriModel (Rank)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace BlockDiagonalConjugation
open BlockParabolicMatrices
def IsBlockDiagonalAtCut {A : Type} [CommRing A] {N : ℕ} (m : ℕ) (D : Matrix (Fin N) (Fin N) A) : Prop :=
  ∀ i k : Fin N, D i k ≠ 0 → (i.val < m ↔ k.val < m)
theorem conj_blockDiagonal_preserves_blockCondition {A : Type} [CommRing A] {N m : ℕ} {D D' X : Matrix (Fin N) (Fin N) A} (hD : IsBlockDiagonalAtCut m D) (hD' : IsBlockDiagonalAtCut m D')
    (e : D * D' = 1) (hX : IsBlockUnipotentMatrix m X) : IsBlockUnipotentMatrix m (D * X * D') := by
  have E : D * X * D' = D * D' + D * (X - 1) * D' := by noncomm_ring
  intro i j h
  rw [E, e, Matrix.add_apply, add_eq_left, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases h1 : k.val < m ∧ m ≤ l.val
  · by_cases h2 : D i k = 0
    · simp [h2]
    · by_cases h3 : D' l j = 0
      · simp [h3]
      · exfalso; apply h
        exact ⟨(hD i k h2).2 h1.1, by have := hD' l j h3; omega⟩
  · rw [Matrix.sub_apply, hX k l h1, sub_self, mul_zero, zero_mul]
theorem bdL [Rank] {A : Type} [CommRing A] (g : GL (Fin Rank.r) A) : IsBlockDiagonalAtCut Rank.r (firstDiagonalBlock g).val := by
  intro i k hne
  rw [upperLeftEmbedding_val_apply] at hne
  by_cases h : i.val < Rank.r ∧ k.val < Rank.r
  · omega
  · rw [dif_neg h] at hne
    by_cases e : i = k
    · subst e; rfl
    · exact absurd (Matrix.one_apply_ne e) hne
theorem bdR [Rank] {A : Type} [CommRing A] (g : GL (Fin Rank.r) A) : IsBlockDiagonalAtCut Rank.r (secondDiagonalBlock g).val := by
  intro i k hne
  rw [lowerRightEmbedding_val_apply] at hne
  by_cases h : Rank.r ≤ i.val ∧ Rank.r ≤ k.val
  · omega
  · rw [dif_neg h] at hne
    by_cases e : i = k
    · subst e; rfl
    · exact absurd (Matrix.one_apply_ne e) hne
theorem inRadical_conj_blockDiagonal {A : Type} [CommRing A] {N m : ℕ} {d n : GL (Fin N) A} (hd : IsBlockDiagonalAtCut m d.val) (hd' : IsBlockDiagonalAtCut m (d⁻¹).val)
    (hn : InRad m n) : InRad m (d * n * d⁻¹) := by
  show IsBlockUnipotentMatrix m (d * n * d⁻¹).val
  rw [Units.val_mul, Units.val_mul]
  exact conj_blockDiagonal_preserves_blockCondition hd hd' (Units.mul_inv d) hn
theorem unipotent_entry_eq_one_entry [Rank] {x : Pt} {g : GLv (Fin Rank.r) x.v} (hg : g ∈ TameTaylorWilesSystems.ParahoricBlocks.UpperUnipotentGroup₃ x.v Rank.r) (i k : Fin (2 * Rank.r))
    (h : k ≤ i) (hh : i.val < Rank.r ∧ k.val < Rank.r) :
    g.val ⟨i, hh.1⟩ ⟨k, hh.2⟩ = (1 : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv x.k x.v)) i k := by
  rw [TameTaylorWilesSystems.ParahoricBlocks.unipotent_entry_eq_one_of_le hg _ _ (by rw [Fin.le_def] at h ⊢; exact h)]
  simp [Matrix.one_apply, Fin.ext_iff]
theorem unipotent_lower_block_entry_eq_one_entry [Rank] {x : Pt} {g : GLv (Fin Rank.r) x.v} (hg : g ∈ TameTaylorWilesSystems.ParahoricBlocks.UpperUnipotentGroup₃ x.v Rank.r) (i k : Fin (2 * Rank.r))
    (h : k ≤ i) (hh : Rank.r ≤ i.val ∧ Rank.r ≤ k.val) :
    g.val ⟨i - Rank.r, by omega⟩ ⟨k - Rank.r, by omega⟩ =
      (1 : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv x.k x.v)) i k := by
  rw [TameTaylorWilesSystems.ParahoricBlocks.unipotent_entry_eq_one_of_le hg _ _ (by rw [Fin.le_def] at h ⊢; simp; omega)]
  by_cases e : i = k
  · subst e; simp
  · rw [Matrix.one_apply_ne e, Matrix.one_apply_ne]
    intro e'; apply e; ext; simp only [Fin.ext_iff] at e'; omega
end BlockDiagonalConjugation
theorem gExBlk_holds : GExBlk := by
  intro _ x
  refine ⟨fun g n hn => ⟨?_, ?_⟩, fun g h => ?_, fun n hn => ?_, fun g hg => ⟨?_, ?_⟩⟩
  · exact BlockDiagonalConjugation.inRadical_conj_blockDiagonal (BlockDiagonalConjugation.bdL g) (by rw [← map_inv]; exact BlockDiagonalConjugation.bdL _) hn
  · exact BlockDiagonalConjugation.inRadical_conj_blockDiagonal (BlockDiagonalConjugation.bdR g) (by rw [← map_inv]; exact BlockDiagonalConjugation.bdR _) hn
  · show reFin.symm (AutomorphicCohomology.blockDiagonalGL _ _ (g, 1)) * reFin.symm (AutomorphicCohomology.blockDiagonalGL _ _ (1, h)) =
      reFin.symm (AutomorphicCohomology.blockDiagonalGL _ _ (1, h)) * reFin.symm (AutomorphicCohomology.blockDiagonalGL _ _ (g, 1))
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, Prod.mk_mul_mk, Prod.mk_mul_mk, mul_one, one_mul, mul_one, one_mul]
  · exact BorelRadicalFactors.mem_un_of_upper_unitriangular fun i k h => hn i k (by rw [Fin.le_def] at h; omega)
  · refine BorelRadicalFactors.mem_un_of_upper_unitriangular fun i k h => ?_
    rw [BlockParabolicMatrices.upperLeftEmbedding_val_apply]
    by_cases hh : i.val < Rank.r ∧ k.val < Rank.r
    · rw [dif_pos hh]; exact BlockDiagonalConjugation.unipotent_entry_eq_one_entry hg i k h hh
    · rw [dif_neg hh]
  · refine BorelRadicalFactors.mem_un_of_upper_unitriangular fun i k h => ?_
    rw [BlockParabolicMatrices.lowerRightEmbedding_val_apply]
    by_cases hh : Rank.r ≤ i.val ∧ Rank.r ≤ k.val
    · rw [dif_pos hh]; exact BlockDiagonalConjugation.unipotent_lower_block_entry_eq_one_entry hg i k h hh
    · rw [dif_neg hh]
namespace BlockDiagonalConjugation
end BlockDiagonalConjugation
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open AutomorphicComparison (Rp GLv)
open IwahoriModel (Rank)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
theorem gExPar_holds : GExPar := by
  intro _ x M hM
  obtain ⟨K, hK⟩ := parQEx_holds x.k x.v Rank.r M
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · show InParQ x.v Rank.r M (reFin (reFin.symm (AutomorphicCohomology.blockDiagonalGL Rank.r Rank.r (k, 1))))
    rw [MulEquiv.apply_symm_apply]
    exact (hK _).1 (BlockGroupAlgebraMap.blockDiag_mem_parahoric hK hk (one_mem _))
  · show InParQ x.v Rank.r M (reFin (reFin.symm (AutomorphicCohomology.blockDiagonalGL Rank.r Rank.r (1, k))))
    rw [MulEquiv.apply_symm_apply]
    exact (hK _).1 (BlockGroupAlgebraMap.blockDiag_mem_parahoric hK (one_mem _) hk)
theorem gExTorSplit_holds : GExTorSplit := by
  intro _ x d
  set d1 : Fin Rank.r → (TameTaylorWilesSystems.Fv x.v)ˣ := fun i => d ⟨i, by omega⟩ with hd1
  set d2 : Fin Rank.r → (TameTaylorWilesSystems.Fv x.v)ˣ := fun i => d ⟨Rank.r + i, by omega⟩ with hd2
  have e : firstDiagonalBlock (TameTaylorWilesSystems.ParahoricBlocks.dgU d1) * secondDiagonalBlock (TameTaylorWilesSystems.ParahoricBlocks.dgU d2) =
      reFin.symm (AutomorphicCohomology.blockDiagonalGL Rank.r Rank.r (TameTaylorWilesSystems.ParahoricBlocks.dgU d1, TameTaylorWilesSystems.ParahoricBlocks.dgU d2)) := by
    show reFin.symm (AutomorphicCohomology.blockDiagonalGL _ _ (_, 1)) * reFin.symm (AutomorphicCohomology.blockDiagonalGL _ _ (1, _)) = _
    rw [← map_mul, ← map_mul, Prod.mk_mul_mk, mul_one, one_mul]
  rw [e]; apply Units.ext; ext i j
  rw [BlockParabolicMatrices.bv, TameTaylorWilesSystems.ParahoricBlocks.localDiagonal_val]
  by_cases h : i.val < Rank.r ∧ j.val < Rank.r
  · rw [dif_pos h, TameTaylorWilesSystems.ParahoricBlocks.localDiagonal_val]
    by_cases e : i = j
    · subst e; simp [hd1]
    · rw [Matrix.diagonal_apply_ne _ e, Matrix.diagonal_apply_ne]
      intro e'; apply e; ext; simp only [Fin.ext_iff] at e'; exact e'
  · rw [dif_neg h]
    by_cases h' : Rank.r ≤ i.val ∧ Rank.r ≤ j.val
    · rw [dif_pos h', TameTaylorWilesSystems.ParahoricBlocks.localDiagonal_val]
      by_cases e : i = j
      · subst e
        have ei : (⟨Rank.r + (i.val - Rank.r), by omega⟩ : Fin (2 * Rank.r)) = i := Fin.ext (by simp; omega)
        simp [hd2, ei]
      · rw [Matrix.diagonal_apply_ne _ e, Matrix.diagonal_apply_ne]
        intro e'; apply e; ext; simp only [Fin.ext_iff] at e'; omega
    · rw [dif_neg h', Matrix.diagonal_apply_ne]
      intro e; subst e; omega
end WeightedShifting
end
end
section
example : WeightedShifting.GExRad := WeightedShifting.gExRad_holds
example : WeightedShifting.GExPar := WeightedShifting.gExPar_holds
example : WeightedShifting.GExBlk := WeightedShifting.gExBlk_holds
example : WeightedShifting.GExTorSplit := WeightedShifting.gExTorSplit_holds
end
section

open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open AutomorphicComparison (Rp GLv)
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace NormCharacterBlocks

theorem nu_eq_normCharacter (x : Pt) (s : ℂ) (t : (TameTaylorWilesSystems.Fv x.v)ˣ) :
    ((BaseChangeAndInduction.nu x s t : ℂˣ) : ℂ) = ((TameTaylorWilesSystems.ParahoricBlocks.nh x.v s t : ℂˣ) : ℂ) := by
  rw [PolarisedDeformation.kb.normPowerChar_apply_eq_cpow, TameTaylorWilesSystems.ParahoricBlocks.normCharacter_val]
  have h := SymplecticTransfer.norm_of_val x.v (x := (t : TameTaylorWilesSystems.Fv x.v)) (k := -WeilDeligneTheory.E.F.od t) (WeilDeligneTheory.E.F.valued_eq_exp_neg_ord₂ t)
  rw [h, AutomorphicRepresentationsGL.Lc.zpow_cpow (SymplecticTransfer.residueCard_pos₃ x.v)]
  push_cast; ring_nf

theorem normCharacter_mul_eq_add (x : Pt) (a b : ℂ) (t : (TameTaylorWilesSystems.Fv x.v)ˣ) :
    ((TameTaylorWilesSystems.ParahoricBlocks.nh x.v a t : ℂˣ) : ℂ) * ((TameTaylorWilesSystems.ParahoricBlocks.nh x.v b t : ℂˣ) : ℂ) = ((TameTaylorWilesSystems.ParahoricBlocks.nh x.v (a + b) t : ℂˣ) : ℂ) := by
  rw [TameTaylorWilesSystems.ParahoricBlocks.normCharacter_val, TameTaylorWilesSystems.ParahoricBlocks.normCharacter_val, TameTaylorWilesSystems.ParahoricBlocks.normCharacter_val, ← Complex.cpow_add]
  exact Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 t.ne_zero)

theorem rho_borel_apply (a : ℕ) (i : Fin a) : SymplecticTransfer.Blocks.rho (AutomorphicRepresentationsGL.borel a) i = ((a : ℂ) - 1) / 2 - (i.val : ℂ) := by
  rw [AutomorphicRepresentationsGL.Lc.rho_borel]; rfl

theorem torCVal {x : Pt} {a : ℕ} (ξ : Fin a → BaseChangeAndInduction.Chr x) (d : Fin a → (TameTaylorWilesSystems.Fv x.v)ˣ) :
    torC ξ d = ∏ i, ((ξ i (d i) : ℂˣ) : ℂ) * ((TameTaylorWilesSystems.ParahoricBlocks.nh x.v (((a : ℂ) - 1) / 2 - (i.val : ℂ)) (d i) : ℂˣ) : ℂ) := by
  unfold torC
  rw [Units.coe_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [MonoidHom.mul_apply, Units.val_mul, rho_borel_apply]

theorem prodSplit (r : ℕ) (g : Fin (2 * r) → ℂ) :
    ∏ i, g i = (∏ i : Fin r, g ⟨i, by omega⟩) * ∏ i : Fin r, g ⟨r + i, by omega⟩ := by
  rw [← Fin.prod_congr' g (two_mul r).symm, Fin.prod_univ_add]
  rfl

theorem zMk {r : ℕ} (z : Fin r → ℂ) (k : ℕ) (hk : k < r) (i : Fin r) (h : k = i.val) : z ⟨k, hk⟩ = z i := by
  subst h; rfl

theorem blockOne [IwahoriModel.Rank] (x : Pt) (ξ' : Fin IwahoriModel.Rank.r → BaseChangeAndInduction.Chr x) (z : Fin IwahoriModel.Rank.r → ℂ)
    (d : Fin (2 * IwahoriModel.Rank.r) → (TameTaylorWilesSystems.Fv x.v)ˣ) (i : Fin IwahoriModel.Rank.r) :
    ((JacquetExponentCharacter.xiOf ξ' z ⟨i, by omega⟩ (d ⟨i, by omega⟩) : ℂˣ) : ℂ) *
      ((TameTaylorWilesSystems.ParahoricBlocks.nh x.v ((((2 * IwahoriModel.Rank.r : ℕ) : ℂ) - 1) / 2 - (i.val : ℂ)) (d ⟨i, by omega⟩) : ℂˣ) : ℂ) =
    ((ξ' i (d ⟨i, by omega⟩) : ℂˣ) : ℂ) *
      ((TameTaylorWilesSystems.ParahoricBlocks.nh x.v (((IwahoriModel.Rank.r : ℂ) - 1) / 2 - (i.val : ℂ)) (d ⟨i, by omega⟩) : ℂˣ) : ℂ) := by
  unfold JacquetExponentCharacter.xiOf
  rw [dif_pos i.2, MonoidHom.mul_apply, Units.val_mul, nu_eq_normCharacter, mul_assoc, normCharacter_mul_eq_add]
  congr 3
  push_cast; ring_nf

theorem blockTwo [IwahoriModel.Rank] (x : Pt) (ξ' : Fin IwahoriModel.Rank.r → BaseChangeAndInduction.Chr x) (z : Fin IwahoriModel.Rank.r → ℂ)
    (d : Fin (2 * IwahoriModel.Rank.r) → (TameTaylorWilesSystems.Fv x.v)ˣ) (i : Fin IwahoriModel.Rank.r) :
    ((JacquetExponentCharacter.xiOf ξ' z ⟨IwahoriModel.Rank.r + i, by omega⟩ (d ⟨IwahoriModel.Rank.r + i, by omega⟩) : ℂˣ) : ℂ) *
      ((TameTaylorWilesSystems.ParahoricBlocks.nh x.v ((((2 * IwahoriModel.Rank.r : ℕ) : ℂ) - 1) / 2 - ((IwahoriModel.Rank.r + i.val : ℕ) : ℂ))
        (d ⟨IwahoriModel.Rank.r + i, by omega⟩) : ℂˣ) : ℂ) =
    ((BaseChangeAndInduction.nu x (z i) (d ⟨IwahoriModel.Rank.r + i, by omega⟩) : ℂˣ) : ℂ) *
      ((TameTaylorWilesSystems.ParahoricBlocks.nh x.v (((IwahoriModel.Rank.r : ℂ) - 1) / 2 - (i.val : ℂ)) (d ⟨IwahoriModel.Rank.r + i, by omega⟩) : ℂˣ) : ℂ) := by
  unfold JacquetExponentCharacter.xiOf
  rw [dif_neg (by simp), zMk z _ _ i (by simp), MonoidHom.mul_apply, Units.val_mul]
  simp only [nu_eq_normCharacter]
  rw [mul_assoc, normCharacter_mul_eq_add]
  congr 3
  push_cast; ring_nf

end NormCharacterBlocks

theorem gExTorC_holds : GExTorC := by
  intro _ x ξ' z d
  rw [NormCharacterBlocks.torCVal, NormCharacterBlocks.torCVal, NormCharacterBlocks.torCVal, NormCharacterBlocks.prodSplit]
  congr 1
  · exact Finset.prod_congr rfl fun i _ => NormCharacterBlocks.blockOne x ξ' z d i
  · exact Finset.prod_congr rfl fun i _ => NormCharacterBlocks.blockTwo x ξ' z d i

end WeightedShifting

end
end
section
open Polynomial
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace EigenvalueRootFactors
theorem uOperatorEigenvalue_succ {m : ℕ} (cU : Fin m → ℂ) (s : Fin m) : uOperatorEigenvalue cU ((s : ℕ) + 1) = cU s := by
  unfold uOperatorEigenvalue
  rw [if_neg (Nat.succ_ne_zero _), dif_pos (by simp)]
  rfl
theorem heckeFactor_sum_ne_zero {q : ℂ} {m E : ℕ} {cU : Fin m → ℂ} {cB : Fin (m + 1) → ℂ} (h : localFactorComplex q m E cU cB ≠ 0) :
    (∀ s : Fin m, cU s ≠ 0) ∧
    (∀ s s' : Fin m, s ≠ s' → q ^ (s' : ℕ) * uOperatorEigenvalue cU (s' + 1) * uOperatorEigenvalue cU s - q ^ ((s : ℕ) + 1) * uOperatorEigenvalue cU (s + 1) * uOperatorEigenvalue cU s' ≠ 0) ∧
    ∀ s : Fin m, ∀ e ∈ Finset.range (2 * E + 1), ∑ k : Fin (m + 1),
      ((-1) ^ (k : ℕ) * q ^ ((k : ℕ) * ((k : ℕ) - 1) / 2) * (q ^ ((e : ℤ) - E)) ^ (m - k)) * cB k *
        (q ^ (s : ℕ) * uOperatorEigenvalue cU (s + 1)) ^ (k : ℕ) * uOperatorEigenvalue cU s ^ (m - k) ≠ 0 := by
  unfold localFactorComplex at h
  obtain ⟨h12, h3⟩ := mul_ne_zero_iff.1 h
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h12
  refine ⟨fun s => ?_, fun s s' hss => ?_, fun s e he => ?_⟩
  · have := (Finset.prod_ne_zero_iff.1 h1) s (Finset.mem_univ _)
    rwa [uOperatorEigenvalue_succ] at this
  · have := (Finset.prod_ne_zero_iff.1 ((Finset.prod_ne_zero_iff.1 h2) s (Finset.mem_univ _))) s' (Finset.mem_univ _)
    rwa [if_neg hss] at this
  · exact (Finset.prod_ne_zero_iff.1 ((Finset.prod_ne_zero_iff.1 h3) s (Finset.mem_univ _))) e he
theorem hom_sum (a : Multiset ℂ) (Y Z : ℂ) (hZ : Z ≠ 0) :
    ∑ k ∈ Finset.range (Multiset.card a + 1), (-1) ^ k * a.esymm k * Y ^ (Multiset.card a - k) * Z ^ k =
      Z ^ Multiset.card a * ((a.map fun t => X - C t).prod.eval (Y / Z)) := by
  rw [Multiset.prod_X_sub_X_eq_sum_esymm, eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ Multiset.card a := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  simp only [eval_mul, eval_pow, eval_neg, eval_one, eval_C, eval_X, div_pow]
  have e : Z ^ Multiset.card a = Z ^ (Multiset.card a - k) * Z ^ k := by rw [← pow_add, Nat.sub_add_cancel hk']
  rw [e]
  have hz : Z ^ (Multiset.card a - k) ≠ 0 := pow_ne_zero _ hZ
  field_simp
theorem root_zero (a : Multiset ℂ) (α : ℂ) (h : α ∈ a) : (a.map fun t => X - C t).prod.eval α = 0 := by
  rw [eval_multiset_prod]
  apply Multiset.prod_eq_zero
  rw [Multiset.map_map]
  exact Multiset.mem_map.2 ⟨α, h, by simp⟩
theorem not_mul_uOperatorEigenvalue_succ_eq {q : ℂ} {m E : ℕ} {cU : Fin m → ℂ} {cB : Fin (m + 1) → ℂ} (h : localFactorComplex q m E cU cB ≠ 0) (hq : q ≠ 0)
    (M : Multiset ℂ) (hM : Multiset.card M = m)
    (hB : ∀ k : Fin (m + 1), q ^ ((k : ℕ) * ((k : ℕ) - 1) / 2) * cB k = M.esymm k) (s : Fin m) (n : ℕ) (hn : n ≤ E)
    (α : ℂ) (hαM : α ∈ M) (hα : α * (q ^ (s : ℕ) * uOperatorEigenvalue cU (s + 1)) = q ^ n * uOperatorEigenvalue cU s) : False := by
  obtain ⟨h1, -, h3⟩ := heckeFactor_sum_ne_zero h
  have hT : q ^ (s : ℕ) * uOperatorEigenvalue cU (s + 1) ≠ 0 := mul_ne_zero (pow_ne_zero _ hq) (by rw [uOperatorEigenvalue_succ]; exact h1 s)
  have he : E + n ∈ Finset.range (2 * E + 1) := Finset.mem_range.2 (by omega)
  apply h3 s (E + n) he
  have hX : q ^ (((E + n : ℕ) : ℤ) - E) = q ^ n := by
    rw [show (((E + n : ℕ) : ℤ) - E) = (n : ℤ) by push_cast; ring, zpow_natCast]
  rw [hX]
  subst hM
  have key := hom_sum M (q ^ n * uOperatorEigenvalue cU s) (q ^ (s : ℕ) * uOperatorEigenvalue cU (s + 1)) hT
  rw [show q ^ n * uOperatorEigenvalue cU s / (q ^ (s : ℕ) * uOperatorEigenvalue cU (s + 1)) = α by rw [← hα, mul_div_assoc, div_self hT, mul_one], root_zero M α hαM, mul_zero] at key
  rw [← key, ← Fin.sum_univ_eq_sum_range (fun k => (-1) ^ k * M.esymm k * (q ^ n * uOperatorEigenvalue cU s) ^ (Multiset.card M - k) *
    (q ^ (s : ℕ) * uOperatorEigenvalue cU (s + 1)) ^ k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← hB k, mul_pow]
  ring
end EigenvalueRootFactors
end WeightedShifting
end
end
section
open NumberField
open CharactersWithLocalConditions WeilDeligneTheory
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace UnlinkedCharacters
theorem card_filter_le_fin_two_mul (r : ℕ) : (Finset.univ.filter fun i : Fin (2 * r) => r ≤ i.val).card = r := by
  calc _ = (Finset.univ : Finset (Fin r)).card :=
        Finset.card_bij (fun i hi => ⟨i.val - r, by have := i.2; omega⟩) (by simp)
          (fun a ha b hb h => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
            simp only [Fin.mk.injEq] at h
            ext; omega)
          (fun b _ => ⟨⟨r + b, by omega⟩, by simp, by ext; simp⟩)
    _ = r := Finset.card_fin r
theorem sq_half (q : ℂ) (hq : q ≠ 0) (r : ℕ) (hr : 0 < r) :
    q ^ ((((2 * r : ℕ) : ℂ) - 1) / 2) * q ^ ((((2 * r : ℕ) : ℂ) - 1) / 2) = q ^ (2 * r - 1) := by
  rw [← Complex.cpow_add _ _ hq, ← Complex.cpow_natCast]
  congr 1
  rw [Nat.cast_sub (by omega)]
  push_cast; ring
theorem uOperatorEigenvalue_ne_zero {r : ℕ} {cU : Fin r → ℂ} (h : ∀ s, cU s ≠ 0) (k : ℕ) (hk : k ≤ r) : uOperatorEigenvalue cU k ≠ 0 := by
  rcases k with _ | s
  · simp [uOperatorEigenvalue]
  · have := EigenvalueRootFactors.uOperatorEigenvalue_succ cU ⟨s, by omega⟩
    simp only at this
    rw [this]; exact h _
theorem ne_mul_normCharacter_of_lt (x : Pt) (r E : ℕ) (hr : 0 < r) (hE : 2 * r ≤ E) (ϖ : x.Kˣ)
    (hϖ : Valued.v (ϖ : x.K) = WithZero.exp (-1 : ℤ)) (ξ : Fin (2 * r) → BaseChangeAndInduction.Chr x) (cU : Fin r → ℂ)
    (cB : Fin (r + 1) → ℂ) (ht : localFactorComplex (Ideal.absNorm x.v.asIdeal : ℂ) r E cU cB ≠ 0)
    (hξϖ : ∀ (i : Fin (2 * r)), i.val < r → (ξ i ϖ : ℂ) * (Ideal.absNorm x.v.asIdeal : ℂ) ^ ((((2 * r : ℕ) : ℂ) - 1) / 2) =
        (Ideal.absNorm x.v.asIdeal : ℂ) ^ i.val * uOperatorEigenvalue cU (i + 1) / uOperatorEigenvalue cU i)
    (hupperHalfRatioNe : ∀ i j : Fin (2 * r), r ≤ i.val → i < j → ξ i ≠ ξ j * BaseChangeAndInduction.nu x 1)
    (hB : ∀ k : Fin (r + 1), (Ideal.absNorm x.v.asIdeal : ℂ) ^ ((k : ℕ) * ((k : ℕ) - 1) / 2) * cB k =
      ((Finset.univ.filter fun i : Fin (2 * r) => r ≤ i.val).val.map fun i =>
        (Ideal.absNorm x.v.asIdeal : ℂ) ^ ((((2 * r : ℕ) : ℂ) - 1) / 2) / (ξ i ϖ : ℂ)).esymm k) :
    ∀ i j : Fin (2 * r), i < j → ξ i ≠ ξ j * BaseChangeAndInduction.nu x 1 := by
  intro i j hij e
  have hq := LocalGlobalTorsion.IwahoriEigenvector.norm_ne_zero x
  have hν : (ξ i ϖ : ℂ) = (ξ j ϖ : ℂ) * (Ideal.absNorm x.v.asIdeal : ℂ)⁻¹ := by
    have h := congrArg (fun f : BaseChangeAndInduction.Chr x => (f ϖ : ℂ)) e
    simp only [MonoidHom.mul_apply, Units.val_mul] at h
    rw [h, LocalGlobalTorsion.IwahoriEigenvector.nu_one_ne hϖ]
  have hc := (EigenvalueRootFactors.heckeFactor_sum_ne_zero ht).1
  have hij' : i.val < j.val := hij
  by_cases hjr : j.val < r
  · have hir : i.val < r := by omega
    have hUi := uOperatorEigenvalue_ne_zero hc i.val hir.le
    have hUj := uOperatorEigenvalue_ne_zero hc j.val hjr.le
    have key : (Ideal.absNorm x.v.asIdeal : ℂ) ^ i.val * uOperatorEigenvalue cU (i + 1) / uOperatorEigenvalue cU i =
        (Ideal.absNorm x.v.asIdeal : ℂ) ^ j.val * uOperatorEigenvalue cU (j + 1) / uOperatorEigenvalue cU j * (Ideal.absNorm x.v.asIdeal : ℂ)⁻¹ := by
      rw [← hξϖ i hir, ← hξϖ j hjr, hν]; ring
    apply (EigenvalueRootFactors.heckeFactor_sum_ne_zero ht).2.1 ⟨i, hir⟩ ⟨j, hjr⟩ (by simp [Fin.ext_iff]; omega)
    simp only
    field_simp at key
    rw [pow_succ]
    linear_combination (-1 : ℂ) * key
  · by_cases hir : i.val < r
    · have hUi := uOperatorEigenvalue_ne_zero hc i.val hir.le
      have hj0 : (ξ j ϖ : ℂ) ≠ 0 := Units.ne_zero _
      have h1 := hξϖ i hir
      have hT : (Ideal.absNorm x.v.asIdeal : ℂ) ^ i.val * uOperatorEigenvalue cU (i + 1) =
          (ξ i ϖ : ℂ) * (Ideal.absNorm x.v.asIdeal : ℂ) ^ ((((2 * r : ℕ) : ℂ) - 1) / 2) * uOperatorEigenvalue cU i := by
        rw [h1]; field_simp
      refine EigenvalueRootFactors.not_mul_uOperatorEigenvalue_succ_eq ht hq _ (by rw [Multiset.card_map]; exact card_filter_le_fin_two_mul r) hB ⟨i, hir⟩ (2 * r - 2) (by omega)
        ((Ideal.absNorm x.v.asIdeal : ℂ) ^ ((((2 * r : ℕ) : ℂ) - 1) / 2) / (ξ j ϖ : ℂ))
        (Multiset.mem_map.2 ⟨j, by simp only [Finset.mem_val, Finset.mem_filter, Finset.mem_univ, true_and]; omega, rfl⟩) ?_
      simp only
      rw [hT, hν]
      have h2 := sq_half _ hq r hr
      have h3 : (Ideal.absNorm x.v.asIdeal : ℂ) ^ (2 * r - 1) = (Ideal.absNorm x.v.asIdeal : ℂ) ^ (2 * r - 2) *
          (Ideal.absNorm x.v.asIdeal : ℂ) := by rw [← pow_succ]; congr 1; omega
      field_simp
      rw [sq, h2, h3]
      ring
    · exact hupperHalfRatioNe i j (by omega) hij e
end UnlinkedCharacters
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace TelescopingExponentProduct
theorem tri_exp (n : ℕ) : (n + 1) * n / 2 = n * (n - 1) / 2 + n := by
  rcases n with _ | n
  · rfl
  · rw [show (n + 1 + 1) * (n + 1) = n * (n + 1) + 2 * (n + 1) by ring, show (n + 1) * (n + 1 - 1) = n * (n + 1) by simp [mul_comm],
      Nat.add_mul_div_left _ _ (by norm_num)]
theorem prod_range_pow_mul_div_telescoping (q : ℂ) (hq : q ≠ 0) (U : ℕ → ℂ) (n : ℕ) (hU : ∀ a ≤ n, U a ≠ 0) :
    ∏ a ∈ Finset.range n, (q ^ a * U (a + 1) / U a) = q ^ (n * (n - 1) / 2) * U n / U 0 := by
  induction n with
  | zero => simp [div_self (hU 0 le_rfl)]
  | succ n ih =>
    rw [Finset.prod_range_succ, ih (fun a ha => hU a (by omega)), show n + 1 - 1 = n by omega, tri_exp, pow_add]
    have h1 := hU n (by omega)
    have h0 := hU 0 (by omega)
    field_simp
theorem prod_filt {r : ℕ} (g : ℕ → ℂ) (s : Fin r) :
    ∏ a ∈ (Finset.univ : Finset (Fin r)).filter (fun a => a ≤ s), g a = ∏ a ∈ Finset.range ((s : ℕ) + 1), g a :=
  Finset.prod_bij (fun a _ => a.val)
    (fun a ha => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha; exact Finset.mem_range.2 (by
      have : a.val ≤ s.val := ha; omega))
    (fun a _ b _ h => Fin.ext h)
    (fun b hb => ⟨⟨b, by have := Finset.mem_range.1 hb; have := s.2; omega⟩, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; show b ≤ s.val; have := Finset.mem_range.1 hb; omega, rfl⟩)
    (fun a _ => rfl)
theorem mul_prod_filter_le_eq_cU {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {r : ℕ} (qu' : (Ol p)ˣ) (q : ℂ) (hq : q ≠ 0)
    (hqu : ι (((qu' : Ol p) : Ql p)) = q) (cU : Fin r → ℂ) (hc : ∀ s, cU s ≠ 0) (t : Fin r → Ol p)
    (ht : ∀ a : Fin r, ι ((t a : Ol p) : Ql p) = q ^ a.val * uOperatorEigenvalue cU (a + 1) / uOperatorEigenvalue cU a) (s : Fin r) :
    AutomorphicCohomology.toC ι ((((qu')⁻¹ ^ (((s : ℕ) + 1) * (s : ℕ) / 2) : (Ol p)ˣ) : Ol p) *
      ∏ a ∈ (Finset.univ : Finset (Fin r)).filter (fun a => a ≤ s), t a) = cU s := by
  have hU : ∀ a ≤ (s : ℕ) + 1, uOperatorEigenvalue cU a ≠ 0 := fun a ha => UnlinkedCharacters.uOperatorEigenvalue_ne_zero hc a (by have := s.2; omega)
  simp only [AutomorphicCohomology.toC, RingHom.comp_apply, map_mul, map_prod, Units.val_pow_eq_pow_val, map_pow]
  have e1 : ∀ a : Fin r, ι.toRingHom (algebraMap (Ol p) (Ql p) (t a)) = q ^ a.val * uOperatorEigenvalue cU (a + 1) / uOperatorEigenvalue cU a := fun a => ht a
  simp only [e1]
  rw [prod_filt (fun a => q ^ a * uOperatorEigenvalue cU (a + 1) / uOperatorEigenvalue cU a) s, prod_range_pow_mul_div_telescoping q hq _ _ hU, EigenvalueRootFactors.uOperatorEigenvalue_succ]
  have e2 : ι.toRingHom (algebraMap (Ol p) (Ql p) ((qu'⁻¹ : (Ol p)ˣ) : Ol p)) = q⁻¹ := by
    rw [← hqu, ← map_inv₀]
    show ι _ = ι _
    congr 1
    apply eq_inv_of_mul_eq_one_left
    show algebraMap (Ol p) (Ql p) _ * algebraMap (Ol p) (Ql p) (qu' : Ol p) = 1
    rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  rw [e2, show (s : ℕ) + 1 - 1 = s by omega]
  simp only [uOperatorEigenvalue, if_pos]
  rw [mul_comm ((s : ℕ) + 1), div_one, ← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hq), one_mul]
end TelescopingExponentProduct
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryLift (cP)
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace ElementarySymmetricUnits
theorem esymm_hom {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (s : Multiset R) (n : ℕ) :
    f (s.esymm n) = (s.map f).esymm n := by
  simp only [Multiset.esymm, map_multiset_sum, Multiset.powersetCard_map, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun t _ => ?_
  simp [map_multiset_prod]
theorem unit_of {x : Pt} {t : x.Kˣ} (h : Valued.v ((t : x.K) - 1) < 1) : Valued.v (t : x.K) = 1 := by
  have e : (t : x.K) = 1 + ((t : x.K) - 1) := by ring
  rw [e, Valuation.map_add_eq_of_lt_left _ (by rwa [Valuation.map_one])]
  exact Valuation.map_one _
theorem pow_mul_symm_eq_esymm_div {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {α : Type} (S : Finset α) (q e N k : ℕ) (c : ℂ) (f : α → ℂ)
    (g : α → Ql p) (hc : (q : ℂ) ^ e * c = (S.val.map f).esymm k)
    (hg : ∀ a, ι ((q : Ql p) ^ N / g a) = f a) :
    (q : Ql p) ^ e * ι.symm c = (S.val.map fun a => (q : Ql p) ^ N / g a).esymm k := by
  apply ι.injective
  have h := esymm_hom (ι : Ql p →+* ℂ) (S.val.map fun a => (q : Ql p) ^ N / g a) k
  rw [RingEquiv.coe_toRingHom] at h
  rw [map_mul, map_pow, map_natCast, RingEquiv.apply_symm_apply, hc, h, Multiset.map_map]
  congr 1
  exact Multiset.map_congr rfl fun a _ => (hg a).symm
end ElementarySymmetricUnits
set_option maxHeartbeats 1000000 in
theorem locQOf_holds : LocQOf := by
  intro hExp hUnl hShape hGP hG
  intro inst F hnf hcm p hpp ι Pi r w P φ τ M E ϖ u K y cδ cU cB hUnr hrac hcont hss hcsd hfr hs hwp hM htw hw hφ hτ hϖ hu hK hE heig ht
  have hP := hw.1
  obtain rfl : (PolarisedDeformation.pt F P hP).v = w := TameTaylorWilesSystems.S1.place_eq_of_over hw hP
  set x := PolarisedDeformation.pt F P hP with hx
  have hr := inst.pos
  obtain ⟨hgood, hgen, hgpsi, -⟩ := hG F (2 * IwahoriModel.Rank.r) Pi x.v (by omega)
  have hcU := (EigenvalueRootFactors.heckeFactor_sum_ne_zero ht).1
  obtain ⟨ξ, hξc, hemb, hξ1, hξlow, hξhigh, hupperHalfRatioNe, hcB⟩ := hExp x M ϖ u K (Pi.loc x.v) y cδ cU cB hgood hM htw hK heig hcU
  have hlt := UnlinkedCharacters.ne_mul_normCharacter_of_lt x IwahoriModel.Rank.r E hr hE ϖ htw.unif ξ cU cB ht (fun i hi => (hξlow i hi).2.2) hupperHalfRatioNe hcB
  have hunl := hUnl x (2 * IwahoriModel.Rank.r) (Pi.loc x.v) _ ξ hgpsi hgood hgen hξc hemb hlt
  have hsupp := TameTaylorWilesSystems.ParahoricBlocks.supp_of_subquotient_principalSeries hgood ξ hξc hemb.subquotient_of_embedding
  let z : ℂ := (1 - ((2 * IwahoriModel.Rank.r : ℕ) : ℂ)) / 2
  let ξ'' : Fin (2 * IwahoriModel.Rank.r) → x.Kˣ →* (Ql p)ˣ := fun i =>
    (Units.map ι.symm.toRingHom.toMonoidHom).comp (ξ i * BaseChangeAndInduction.nu x z)
  have hξ''v : ∀ i t, ((ξ'' i t : (Ql p)ˣ) : Ql p) = ι.symm ((ξ i t : ℂ) * (BaseChangeAndInduction.nu x z t : ℂ)) := fun i t => by
    simp [ξ'']
  have hq := LocalGlobalTorsion.IwahoriEigenvector.norm_ne_zero x
  have hνϖ : (BaseChangeAndInduction.nu x z ϖ : ℂ) = (Ideal.absNorm x.v.asIdeal : ℂ) ^ ((((2 * IwahoriModel.Rank.r : ℕ) : ℂ) - 1) / 2) := by
    rw [TameTaylorWilesSystems.S1.nu_pi x htw.unif]; congr 1; simp only [z]; ring
  let ξv : Fin (2 * IwahoriModel.Rank.r) → BaseChangeAndInduction.Chr (WeilDeligneTheory.ptV x.k x.v) := ξ
  have hunlV : ∀ i j, ξv i ≠ ξv j * BaseChangeAndInduction.nu (WeilDeligneTheory.ptV x.k x.v) 1 := fun i j e => by
    apply hunl i j
    ext t
    have h := congrArg (fun f : BaseChangeAndInduction.Chr (WeilDeligneTheory.ptV x.k x.v) => (f t : ℂ)) e
    simp only [MonoidHom.mul_apply, Units.val_mul, ResidueCardUnit.nu_val] at ⊢
    erw [MonoidHom.mul_apply, Units.val_mul, ResidueCardUnit.nu_val] at h
    exact h
  have hgal := fun P' (hw' : TameTaylorWilesSystems.Ov x.v P') => GaloisDataAtPlace.gal_at hGP F p ι (ResidueCardUnit.unrCM_of_unr hUnr) (2 * IwahoriModel.Rank.r) Pi r
    (by omega) hrac hcont hss hfr x.v hs hwp P' hw' ξv hξc hsupp hunlV
  have h1 : ∀ i (t : x.Kˣ), Valued.v ((t : x.K) - 1) < 1 → ξ'' i t = 1 := fun i t ht1 => by
    apply Units.ext
    rw [hξ''v, hξ1 i t ht1]
    erw [WeilDeligneTheory.E.normQuasicharacter_eq_one_of_valued_eq_one _ (ElementarySymmetricUnits.unit_of ht1)]
    simp
  have h2 : ∀ i : Fin (2 * IwahoriModel.Rank.r), IwahoriModel.Rank.r ≤ i.val → ∀ t : x.Kˣ, Valued.v (t : x.K) = 1 → ξ'' i t = 1 :=
    fun i hi t ht1 => by
      apply Units.ext
      rw [hξ''v, hξhigh i hi t ht1]
      erw [WeilDeligneTheory.E.normQuasicharacter_eq_one_of_valued_eq_one _ ht1]
      simp
  have h3 : ∀ P', TameTaylorWilesSystems.Ov x.v P' → (∃ e : ℕ, 0 < e ∧ ∀ g ∈ Ine P' ⊓ Gal F, r g ^ e = 1) ∧
      ∀ g ∈ loc F P', ∀ t : x.Kˣ, TameTaylorWilesSystems.rc x.v P' g = t → (AutomorphyLiftingStatement.gen r g).val.trace = ∑ i, (ξ'' i t : Ql p) :=
    fun P' hw' => ⟨(hgal P' hw').1, fun g hg t ht' => ι.injective (by
      rw [(hgal P' hw').2 g hg t ht', map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hξ''v, RingEquiv.apply_symm_apply, ResidueCardUnit.nu_val]
      rfl)⟩
  have h4 : ∀ k : Fin (IwahoriModel.Rank.r + 1), (Ideal.absNorm x.v.asIdeal : Ql p) ^ ((k : ℕ) * ((k : ℕ) - 1) / 2) * ι.symm (cB k) =
      ((Finset.univ.filter fun i : Fin (2 * IwahoriModel.Rank.r) => IwahoriModel.Rank.r ≤ i.val).val.map fun i =>
        (Ideal.absNorm x.v.asIdeal : Ql p) ^ (2 * IwahoriModel.Rank.r - 1) / (ξ'' i ϖ : Ql p)).esymm k := fun k =>
    ElementarySymmetricUnits.pow_mul_symm_eq_esymm_div ι (Finset.univ.filter fun i : Fin (2 * IwahoriModel.Rank.r) => IwahoriModel.Rank.r ≤ i.val)
      (Ideal.absNorm x.v.asIdeal) ((k : ℕ) * ((k : ℕ) - 1) / 2) (2 * IwahoriModel.Rank.r - 1) (k : ℕ) (cB k)
      (fun i => (Ideal.absNorm x.v.asIdeal : ℂ) ^ ((((2 * IwahoriModel.Rank.r : ℕ) : ℂ) - 1) / 2) / (ξ i ϖ : ℂ))
      (fun i => (ξ'' i ϖ : Ql p)) (hcB k) fun i => by
      have hc : ι (Ideal.absNorm x.v.asIdeal : Ql p) = (Ideal.absNorm x.v.asIdeal : ℂ) := map_natCast ι _
      rw [map_div₀, map_pow, hc]
      erw [hξ''v i ϖ]
      rw [RingEquiv.apply_symm_apply, hνϖ, ← UnlinkedCharacters.sq_half _ hq _ hr]
      have : (ξ i ϖ : ℂ) ≠ 0 := Units.ne_zero _
      field_simp
  obtain ⟨t, δ, b2, htu, htξ, hb2, hsh⟩ := hShape F p (2 * IwahoriModel.Rank.r) IwahoriModel.Rank.r r x.v P φ τ ϖ u ξ''
    (fun k => ι.symm (cB k)) rfl hr hcont hcsd hwp hw hφ hτ htw.unif hϖ hu h1 h2 h3 h4
  have hqu : ι (((qu (F := F) p x.v : Ol p) : Ql p)) = (Ideal.absNorm x.v.asIdeal : ℂ) := by
    rw [ResidueCardUnit.qu_eq_absNorm₂ (F := F) x.v hwp]
    exact map_natCast (ι.toRingHom.comp (Ol p).subtype) _
  refine ⟨t, δ, b2, htu, fun s => ?_, fun k => ?_, fun s => ?_, hsh⟩
  · show ι ((δ s : Ol p) : Ql p) = cδ s
    rw [(htξ s).2]
    erw [hξ''v]
    rw [RingEquiv.apply_symm_apply]
    erw [WeilDeligneTheory.E.normQuasicharacter_eq_one_of_valued_eq_one _ htw.unit]
    rw [Units.val_one, mul_one]
    exact (hξlow ⟨s, by omega⟩ s.2).1
  · show ι ((b2 k : Ol p) : Ql p) = cB k
    rw [hb2 k, RingEquiv.apply_symm_apply]
  · refine TelescopingExponentProduct.mul_prod_filter_le_eq_cU ι (qu (F := F) p x.v) _ hq hqu cU hcU t (fun a => ?_) s
    rw [(htξ a).1]
    erw [hξ''v]
    rw [RingEquiv.apply_symm_apply, hνϖ]
    exact (hξlow ⟨a, by omega⟩ a.2).2.2
end WeightedShifting
end
end
section
namespace WeightedShifting
theorem jacP_holds : SiegelJacquetEigenvector := SiegelJacquetModule.jacquet_of_eigenvectorNotInJacquetKernel (JacquetNonvanishing.eigenvectorNotInJacquetKernel_of_heckeSum SiegelHeckeOperator.hkU_holds)
theorem expQ_holds : EigenvaluePrincipalSeriesEmbedding :=
  expQOf_holds (ExponentEigenvector.gExVecS_holds twoAb_closed gExRad_holds gExPar_holds gExBlk_holds gExTorSplit_holds gExTorC_holds
    gExTorT_holds borelRadicalGeneration_holds diamondEigenvaluesRootsOfUnity_holds gExCont_holds) gExFun_holds
    jacP_holds locSatQ_holds locSatQ2_holds diamondTameCharacters_holds blkOne_holds blkTwo_closed
theorem locQ_holds : ParahoricEigenvectorLocalData := locQOf_holds expQ_holds genericUnlinkedSupport_holds galoisShapeOfTraces_holds UnitaryTraceFormula.Top.galoisPrincipalSeriesSplit_holds₉ BaseChangeAndInduction.Main.glob
end WeightedShifting
end
section
namespace WeightedShifting
theorem killA_van (hV : ∀ [IwahoriModel.Rank], UnitaryVanishing.Van) : IdealPowersAnnihilateCohomology := idealPowersAnnihilateCohomology_of_deepLevel (hGx_van hV) (deepX_of_int (deepLevelInteriorClasses_of_vanishing hV locQ_holds))
theorem weightedPointsKillIdeal_of_vanishing (hV : ∀ [IwahoriModel.Rank], UnitaryVanishing.Van) : WeightedPointsKillIdeal :=
  weightedPointsKillIdeal_of_hypotheses lGp_final lGq_final lGb_final pairRes_final trEq_final (bdEx_van blockDecompositionHypothesis_holds hV)
theorem degreeShiftingLocalGlobalCharpoly_of_van (hV : ∀ [IwahoriModel.Rank], UnitaryVanishing.Van) : NormFunctor.DegreeShiftingLocalGlobalCharpoly := degreeShiftingLocalGlobalCharpoly_of_hGx (hGx_van hV) (deepLevelInteriorClasses_of_vanishing hV locQ_holds) (weightedPointsKillIdeal_of_vanishing hV)
theorem iwahoriSemistableGaloisRep_of_van_autB (hV : ∀ [IwahoriModel.Rank], UnitaryVanishing.Van) (hA : SemistableCompatibility.T.IwahoriCuspFormGaloisRep) : SemistableCompatibility.T.IwahoriSemistableGaloisRep :=
  iwahoriSemistableGaloisRep_of_hGx_autB (hGx_van hV) (deepLevelInteriorClasses_of_vanishing hV locQ_holds) (weightedPointsKillIdeal_of_vanishing hV) hA
theorem degreeShiftingLocalGlobalWeight_of_van (hV : ∀ [IwahoriModel.Rank], UnitaryVanishing.Van) : ChangeOfWeight.T.DegreeShiftingLocalGlobalWeight := AllWeightsAssembly.degreeShiftingLocalGlobalWeight_of_killA_ptW (killA_van hV) (weightedPointsKillIdeal_of_vanishing hV)
theorem iwahoriDegreeShifting_of_van_autB (hV : ∀ [IwahoriModel.Rank], UnitaryVanishing.Van) (hA : SemistableCompatibility.T.IwahoriCuspFormGaloisRep) : SemistableCompatibility.T.IwahoriDegreeShifting := AllWeightsAssembly.iwahoriDegreeShifting_of_killA_ptW_autB (killA_van hV) (weightedPointsKillIdeal_of_vanishing hV) hA
end WeightedShifting
end
