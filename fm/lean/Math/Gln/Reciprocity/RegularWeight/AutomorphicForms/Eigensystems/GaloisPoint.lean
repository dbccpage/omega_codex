import Gln.Reciprocity.RegularWeight.AutomorphicForms.Eigensystems.DoubleCosetPushforward
import Gln.Reciprocity.RegularWeight.AutomorphicForms.CharacteristicZeroLift.IntegralEigenvalues
import Gln.Reciprocity.RegularWeight.AutomorphicForms.CharacteristicZeroLift.Substatements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.CharacteristicZeroLift.SphericalVectors
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Eigensystems.OperatorSupport
section
open scoped NumberField Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel (Rank)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace CuspFormGaloisPointAnyWeight
variable [Rank]
theorem galoisPoint_cuspForm_any_weight (hG : UnitaryTraceFormula.WeakGaloisRepresentationsOfCuspForms) {E : Fld} [NumberField E] [IsCMField E] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (E₀ : Fld)
    (S : Finset (Pl E)) (a : (E →+* ℂ) → Fin (2 * Rank.r) → ℤ) (Pi : Cusp E (Fin (2 * Rank.r))) (hp : UnitaryTraceFormula.ovP E p ⊆ S)
    (hc : UnitaryTraceFormula.Coh a Pi) (hsph : ∀ w ∉ S, (Pi.loc w).Sph) :
    ∃ x : WeightedShifting.GPt p ι E₀ (2 * Rank.r) S, (∀ w, x.lam w = AutomorphicTensorProduct.sat (Pi.loc w)) ∧
      ∀ (i : UnitaryTraceFormula.Ix (2 * Rank.r) S) (y : (Pi.loc i.1.1).Y),
      (∀ z ∈ SymplecticTransfer.IntegralGLSubgroup i.1.1 (Fin (2 * Rank.r)), (Pi.loc i.1.1).π z y = y) →
      (Pi.loc i.1.1).π.asAlgebraHom (zC ι (ArithmeticGroupCohomology.dbl (Ol p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup i.1.1 (Fin (2 * Rank.r)))
        (UnitaryTraceFormula.tk i.1.1 (2 * Rank.r) i.2))) y = toC ι (x.b i) • y := by
  have hN : 0 < 2 * Rank.r := by have := Rank.pos; omega
  have rc : Pi.IsRegularAlgebraicConjSelfDual := ⟨⟨_, hc.2.2⟩, hc.2.1⟩
  obtain ⟨r, h1, h2, -, h4⟩ := hG E p ι (2 * Rank.r) Pi hN rc
  have Lc := fun w (sph : (Pi.loc w).Sph) =>
    (UnitaryTraceFormula.localTraceProperties_holds UnitaryTraceFormula.os0 UnitaryTraceFormula.hL0 E (2 * Rank.r) w hN (Pi.loc w) (LocalHarmonicAnalysis.locAll.1 E _ Pi w).1.1).2.2.2.2.2.2.2 sph
  have nov : ∀ w, w ∉ S → w ∉ UnitaryTraceFormula.ovP E p := fun w hw q => hw (hp q)
  have key : ∀ i : UnitaryTraceFormula.Ix (2 * Rank.r) S, ∃ b : Ol p,
      ι (b : Ql p) = UnitaryTraceFormula.ev i.1.1 (2 * Rank.r) i.2 (AutomorphicTensorProduct.sat (Pi.loc i.1.1)) :=
    fun i => HeckeEigenvalueIntegrality.ldpInt E p ι _ r i.1.1 _ (nov _ i.1.2.1) (Lc _ (hsph _ i.1.2.1)).1
      (fun v => h4 i.1.1 v (nov _ i.1.2.1) (hsph _ i.1.2.1)) i.2 (Nat.lt_succ_iff.1 i.2.2)
  choose b hb using key
  refine ⟨⟨b, fun w => AutomorphicTensorProduct.sat (Pi.loc w), r, fun x => ⟨(Lc _ (hsph _ x.1.2.1)).1, hb x⟩,
    ⟨h1, h2, fun w v hw _ => h4 w v (nov w hw) (hsph w hw)⟩⟩, fun w => rfl, fun i y hy => ?_⟩
  have hf : (UnitaryTraceComparison.dc (SymplecticTransfer.IntegralGLSubgroup i.1.1 (Fin (2 * Rank.r))) (UnitaryTraceFormula.tk i.1.1 (2 * Rank.r) i.2)).Finite :=
    (UnitaryTraceFormula.hL0 UnitaryTraceFormula.os0 E i.1.1 _ (UnitaryTraceFormula.tk i.1.1 _ i.2)).1
  rw [TypeVectorHeckePoint.complexify_eq_mapRingHom, TypeVectorHeckePoint.map_dbl ι _ _ hf, DoubleCosetOrbitIsotypic.act_dbl _ _ _ hf,
    (Lc _ (hsph _ i.1.2.1)).2.2.2.2.1 y ((Representation.mem_invariants _ _).2 fun u => hy u u.2) i.2
      (Nat.lt_succ_iff.1 i.2.2)]
  show _ = ι (b i : Ql p) • y
  rw [hb i]
end CuspFormGaloisPointAnyWeight
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical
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
open IntegralDuality (Hcs InteriorCohomology unitaryIsotropicSubspaces powerTorsionSubmodule)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace WeightedCuspidalLift
variable [Rank]
theorem conjPlace_mem_iff_of_stable {E : Fld} [NumberField E] [IsCMField E] {S : Finset (Pl E)} (h : ∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) (w : Pl E) :
    cP w ∈ S ↔ w ∈ S :=
  ⟨fun m => UnitaryLift.conjPlace_conjPlace₆ w ▸ (h _ m).2, fun m => (h _ m).2⟩
set_option maxHeartbeats 1000000 in
theorem liftCWOf_of : LiftCWOf := by
  intro hVO hLG hGal hPart hLoc d
  obtain ⟨N₁, hN⟩ := hVO d
  obtain ⟨N₂, hN₂⟩ := hLG d
  refine ⟨N₁, ?_⟩
  intro E _ _ p _ S J₀ hcard hIQ hBs
  obtain ⟨bad₁, hb₁⟩ := hN E p S J₀ hcard hIQ hBs
  obtain ⟨bad₂, hb₂⟩ := hN₂ E p S J₀ hcard hIQ hBs
  obtain ⟨bad₃, hb₃⟩ := GenericElementOffSubset.isGen_and_offSupport_of_subset E p S
  refine ⟨bad₁ ∪ bad₂ ∪ bad₃, ?_⟩
  intro ℓ hℓ hbad hspl S₀ J hshp hJ₀ ι E₀ N _ _ a ρ I _ l L u hPA hFr hFin hdec hX
  have hb1 : ℓ ∉ bad₁ := fun h => hbad (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hb2 : ℓ ∉ bad₂ := fun h => hbad (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hb3 : ℓ ∉ bad₃ := fun h => hbad (Finset.mem_union_right _ h)
  have hgen := hb₃ ℓ hℓ hb3 hspl S₀ J a hshp.sub hshp.cj hX
  have hvo := hb₁ ℓ hℓ hb1 hspl S₀ J hshp hJ₀ (WeightedShifting.HeckeRingUnitaryAwayS p (2 * Rank.r) S) N a ρ
    (WeightedShifting.gen p (2 * Rank.r) S ℓ) hgen.1 hPA hFr hFin
  have hlg := hb₂ ℓ hℓ hb2 hspl S₀ J hshp hJ₀ ι (WeightedShifting.HeckeRingUnitaryAwayS p (2 * Rank.r) S)
    N a ρ (WeightedShifting.gen p (2 * Rank.r) S ℓ) I l L u hgen.1 hgen.2 hPA hFr hFin hdec
  beta_reduce at hlg
  obtain ⟨m, i, Pi, hPi, hmain⟩ := hlg
  have hpt := fun j => CuspFormGaloisPointAnyWeight.galoisPoint_cuspForm_any_weight hGal ι E₀ S (l (i j)).a (Pi j) (hshp.ov.trans hshp.sub) (hPi j).1 (hPi j).2.2.1
  choose x hxl hx using hpt
  refine ⟨m, x, i, Pi, fun j => ⟨(hPi j).1, (hPi j).2.1, (hPi j).2.2.1, hxl j, (hPi j).2.2.2⟩, ?_, hvo.2.1, hvo.2.2⟩
  intro Q hQ y
  have h1 : ∀ x' : UnitaryTraceFormula.Ix (2 * Rank.r) S, x'.1.1 ∉ S₀ ∧ LocOp a x'.1.1 (ArithmeticGroupCohomology.dbl (Ol p) (MonoidHom.id _)
      (SymplecticTransfer.IntegralGLSubgroup x'.1.1 (Fin (2 * Rank.r))) (UnitaryTraceFormula.tk x'.1.1 (2 * Rank.r) x'.2)) (MvPolynomial.X x') :=
    fun x' => ⟨fun h => x'.1.2.1 (hshp.sub h), hX x'⟩
  have h3 : ∀ j, MvPolynomial.eval₂ (toC ι) (fun x' => toC ι ((x j).b x')) Q = 0 := fun j =>
    ComplexLiftAssembly.eval2_toC_eq_zero_of_eval_eq_zero ι (x j).b Q (RingHom.mem_ker.mp ((Ideal.mem_iInf.mp hQ) j))
  have h2 : ∀ j (x' : UnitaryTraceFormula.Ix (2 * Rank.r) S) e (y' : ((Pi j).loc x'.1.1).Y), IsLocalUnitaryEmbedding x'.1.1 e →
      IsoAt (L (i j)) e ((Pi j).loc x'.1.1) y' → ((Pi j).loc x'.1.1).π.asAlgebraHom (zC ι (ArithmeticGroupCohomology.dbl (Ol p) (MonoidHom.id _)
      (SymplecticTransfer.IntegralGLSubgroup x'.1.1 (Fin (2 * Rank.r))) (UnitaryTraceFormula.tk x'.1.1 (2 * Rank.r) x'.2))) y' = toC ι ((x j).b x') • y' :=
    fun j x' e y' hloc hiso => hx j x' y' (TypeVectorsSpherical.ldIso E S J (L (i j)) x'.1.1 e _ y' (hdec.lev (i j)).1 (hdec.K (i j))
      hshp.off (conjPlace_mem_iff_of_stable hshp.split) x'.1.2.1 x'.1.2.2 hloc hiso)
  have hm := hmain (UnitaryTraceFormula.Ix (2 * Rank.r) S) MvPolynomial.X (fun x' => x'.1.1)
    (fun x' => ArithmeticGroupCohomology.dbl (Ol p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup x'.1.1 (Fin (2 * Rank.r))) (UnitaryTraceFormula.tk x'.1.1 (2 * Rank.r) x'.2))
    (fun j x' => toC ι ((x j).b x')) Q h1 h2 h3 y
  rwa [MvPolynomial.aeval_X_left_apply] at hm
end WeightedCuspidalLift
theorem liftCWOf_holds [Rank] : LiftCWOf := WeightedCuspidalLift.liftCWOf_of
end AutomorphicCohomology
end
end
