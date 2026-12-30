import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeValues.GeneratorSmallness
import Gln.Reciprocity.RegularWeight.PadicGroups.Iwahori.IdentityTheorem
import Gln.Reciprocity.RegularWeight.Families.UnitTorsion.Statements
import Gln.Reciprocity.RegularWeight.Families.Distributions.TorsionCokernel
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCuspForms.BlockScalar
import Gln.Reciprocity.RegularWeight.ClassFieldTheory.RayClassCharacters.SplitPlacesChebotarev
import Gln.Reciprocity.RegularWeight.Families.UnitTorsion.PowersOfSequenceIdeals
import Gln.Reciprocity.RegularWeight.Families.UnitTorsion.IntegralPointOverWeights
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeValues.UniformizerSmallness
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeValues.FullSymmetricFunctions
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.KernelOperators.SmallDeterminant
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeValues.DiagonalTorusElement
import Gln.Reciprocity.RegularWeight.Families.SiegelStratum.VanishingAtPrimes
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.SmallSlope
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.KonigLemma
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.MultiplicationCone
import Gln.Reciprocity.RegularWeight.PadicGroups.Iwahori.LocalDatum
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.SequenceEigenvalues
import Gln.Reciprocity.RegularWeight.ClassFieldTheory.RayClassCharacters.UnramifiedPlaces
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.ResiduesSeparateBlocks
import Gln.Reciprocity.RegularWeight.Families.BoundaryCohomology.ChebotarevPrime
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.FrobeniusSequences
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.ResidueFields.NullIdeal
import Gln.Reciprocity.RegularWeight.ClassFieldTheory.RayClassCharacters.ScalarMatrices
import Gln.Reciprocity.RegularWeight.ClassFieldTheory.RayClassCharacters.PrincipalValues
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeValues.GenericElementNonzero
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryCohomology.SiegelTowerCone
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.KernelOperators.DoubleCosetOperators
import Gln.Reciprocity.RegularWeight.ClassFieldTheory.RayClassCharacters.DeepLevel
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCuspForms.CentralOperators
section

open ChangeOfWeight Filter NumberField CategoryTheory IsLocalRing
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open scoped Classical

noncomputable section
namespace AutomorphicCohomology
namespace TorusDiagonalOnMonomials

theorem exU_strictAnti {V : Type} {m : ℕ} (v₀ : V) (u : Unit) (v : V) :
    StrictAnti (Classicality.exU (m := m) v₀ (Sum.inl u) v) := by
  intro i j hij
  show 2 * (m : ℤ) - 1 - j.val < 2 * (m : ℤ) - 1 - i.val
  have : i.val < j.val := hij
  omega

section loc
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field E] [Algebra O E]
  [Algebra ℚ_[p] E] [Algebra ℤ_[p] O] {ϖ : O} {L : Classicality.LocalDataAtPrime p O E}

theorem diag_of (hO : Classicality.CoefficientRingConditions p O E ϖ) {N C : ℕ} (Δ : Submonoid (L.G N)) (hΔ : Δ = L.IwahoriDominantMonoid N) {β η}
    (𝔞 : Classicality.MonoidActionMatrices (PowerSeries O) Δ (L.MonomialExponent N) (PowerSeries.C ϖ) Classicality.LocalDataAtPrime.deg C) (hP : Classicality.LocalDataAtPrime.Pts β η 𝔞) (t : Δ)
    (a : L.V → Fin N → ℤ) (ht : (t : L.G N) = L.tor a) (ha : ∀ v, StrictAnti (a v)) :
    (∀ j k, j ≠ k → 𝔞.a t j k = 0) ∧ ∀ j, PowerSeries.C ϖ ^ Classicality.LocalDataAtPrime.deg j ∣ 𝔞.a t j j := by
  subst hΔ
  obtain ⟨t, h⟩ := t
  obtain rfl : t = L.tor a := ht
  exact (Classicality.locIw_holds p O E ϖ L hO N).2.2.2.2 C β η 𝔞 hP Classicality.ptsId_holds a h ha
end loc

end TorusDiagonalOnMonomials

theorem diagonalMonomialAction_holds : Classicality.WeightSpaceBounds.DiagonalMonomialAction := by
  intro _ l _ E L _ _ q U _ _ F Z hF hZ hB 𝒢 h𝒢 o Φ hΦ
  exact TorusDiagonalOnMonomials.diag_of hF.coefficientConditions _ hF.kt.2 Φ.𝔞 hΦ.pts (F.Pt.t (Sum.inl ())) _ (hF.tt (Sum.inl ()))
    (TorusDiagonalOnMonomials.exU_strictAnti F.v₀ ())

end AutomorphicCohomology
end
end
section

open IsLocalRing
open scoped Classical

noncomputable section
namespace Classicality
namespace FactorNonvanishingProof
open BlockScalarStatements
section
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O] [Algebra ℤ_[p] O]
theorem ev_fac (Ψ : Polynomial ℤ_[p]) (hΨ : Ψ.Monic) (ζ : O) (κ : PowerSeries O) (ev : PowerSeries O →ₐ[O] O) :
    ev (fac Ψ ζ κ) = ((Ψ.map (algebraMap ℤ_[p] O)).scaleRoots (ev κ)).eval ζ := by
  have hC : ∀ a : O, (ev : PowerSeries O →+* O) (PowerSeries.C a) = a := fun a => by
    rw [RingHom.coe_coe, show PowerSeries.C a = a • (1 : PowerSeries O) by rw [PowerSeries.smul_eq_C_mul, mul_one], map_smul,
      map_one, smul_eq_mul, mul_one]
  have hcomp : (ev : PowerSeries O →+* O).comp (algebraMap ℤ_[p] (PowerSeries O)) = algebraMap ℤ_[p] O := by
    ext c
    simp only [RingHom.comp_apply, RingHom.coe_coe, PowerSeries.algebraMap_apply, hC]
  unfold fac
  show (ev : PowerSeries O →+* O) _ = _
  rw [Polynomial.eval, Polynomial.hom_eval₂, RingHom.comp_id, ← Polynomial.eval_map, hC]
  congr 1
  have hl : (ev : PowerSeries O →+* O) (Ψ.map (algebraMap ℤ_[p] (PowerSeries O))).leadingCoeff ≠ 0 := by
    rw [(hΨ.map _).leadingCoeff, map_one]; exact one_ne_zero
  rw [Polynomial.map_scaleRoots _ _ _ hl, Polynomial.map_map, hcomp]
  rfl
end
set_option maxHeartbeats 1000000 in
theorem nz_holds : InterpolatedFactorNonvanishing := by
  intro p _ O E _ _ _ _ _ _ _ ϖ hO Ψ ζ x z κ hΨ hz hI hf
  have := hO.cpl
  set Ψ' := Ψ.map (algebraMap ℤ_[p] O) with hΨ'
  have hΨ0 : Ψ' ≠ 0 := (hΨ.map _).ne_zero
  set v : ℕ → Oˣ := fun r => ζ * (x * z ^ (p * r))⁻¹ with hv
  have hroot : ∀ r, Ψ'.IsRoot (v r : O) := by
    intro r
    have h1 := ev_fac Ψ hΨ (ζ : O) κ (PhiModuleTheory.RescaledSeriesIdentity.evalP (I := maximalIdeal O) hO.pm (r : O))
    rw [hf, map_zero, hI _ r (PhiModuleTheory.RescaledSeriesIdentity.evalP_X _ _)] at h1
    have h2 := Polynomial.scaleRoots_eval₂_mul (RingHom.id O) (v r : O) ((x * z ^ (p * r) : Oˣ) : O) (p := Ψ')
    have h3 : (RingHom.id O) (((x * z ^ (p * r) : Oˣ) : O)) * (v r : O) = ζ := by
      show ((x * z ^ (p * r) : Oˣ) : O) * ((ζ * (x * z ^ (p * r))⁻¹ : Oˣ) : O) = ζ
      rw [← Units.val_mul, mul_left_comm, mul_inv_cancel, mul_one]
    rw [h3, ← Polynomial.eval, ← Polynomial.eval, Units.val_mul, Units.val_pow_eq_pow_val] at h2
    rw [← h1] at h2
    have h4 := h2.symm
    rw [RingHom.id_apply] at h4
    rcases mul_eq_zero.1 h4 with h5 | h5
    · exact absurd (pow_eq_zero_iff'.1 h5).1 ((x * z ^ (p * r)).ne_zero ∘ by simp [Units.val_mul])
    · exact h5
  have hinj : Function.Injective fun r => (v r : O) := by
    intro r r' h
    have h1 : v r = v r' := Units.ext h
    simp only [hv, mul_right_inj, inv_inj, mul_right_inj] at h1
    have h2 : Function.Injective fun n : ℕ => z ^ n := by
      rw [injective_pow_iff_not_isOfFinOrder, isOfFinOrder_iff_pow_eq_one]
      rintro ⟨n, hn, h⟩; exact hz n hn h
    have h3 := h2 h1
    exact Nat.eq_of_mul_eq_mul_left (Nat.Prime.pos (Fact.out)) h3
  exact (Set.infinite_range_of_injective hinj) ((Polynomial.finite_setOfPred_isRoot hΨ0).subset
    (by rintro _ ⟨r, rfl⟩; exact hroot r))
end FactorNonvanishingProof
end Classicality
end
end
section

namespace Classicality
theorem killingUnitOfCentralScalar_holds (hCore : BlockScalarStatements.BlockScalarFormula) : UnitTorsionStatements.KillingUnitOfCentralScalar :=
  KillingUnitAssembly.polyOf FactorNonvanishingProof.nz_holds PointOnConstantsProof.pt_holds hCore
end Classicality
end
section

namespace Classicality
namespace UnitTorsionInputs
theorem tpSmall (hQ : T.CentralElementsAction) (h : SmallDeterminantSupportPoint.BlockProductCloseToFrobeniusDet) : UnitTorsionStatements.GeneratorsSmallOnSupport :=
  SmallnessFromLeviGenerators.generatorsSmallOfInputs_of_leviGeneratorsSmall (LeviGeneratorSmallness.leviGeneratorsSmallOf_holds (ResidualTorusValueMain.residualTorusValueOf_of fun _ _ _ _ _ => SmallDeterminantFromSupportPoint.blockDeterminantSmall_of h))
    intPt residualCentralCharacter_holds resSep_holds hQ prinEx_holds rayF
theorem zbBndP (hI : T.IwahoriLevelBounds) (hS : T.SiegelStratumInflation) (hC : T.ConcreteClassicalityData) : WeightSpaceBounds.SiegelStratumBound := AutomorphicCohomology.siegelStratumBoundOf_holds hI hS hC brF_holds AutomorphicCohomology.weightSpaceBoundGL_holds
theorem zbFil : WeightSpaceBounds.MonomialFiltrationData := WeightSpaceBounds.zbFilOfD_holds monoF_holds AutomorphicCohomology.diagonalMonomialAction_holds
theorem tpFin (hI : T.IwahoriLevelBounds) (hS : T.SiegelStratumInflation) (hC : T.ConcreteClassicalityData) : UnitTorsionStatements.ConeLimitFiniteOverWeightSpace :=
  WeightSpaceBounds.coneLimitFiniteOfBounds_holds finM_holds (twOf_holds towerLongExactSequence_holds twLaw_holds) towerLongExactSequence_holds twLaw_holds
    (twFin_holds towerLongExactSequence_holds twLaw_holds twDep_holds) towerNakayama_holds twDep_holds
    (zbBndP hI hS hC) zbFil
theorem torsP_of (hA : T.AbstractClassicality) (hC : T.ConcreteClassicalityData) (hQ : T.CentralElementsAction) (hS : T.SiegelStratumInflation) (hI : T.IwahoriLevelBounds) (hK : BlockScalarStatements.BlockScalarFormula) (h : SmallDeterminantSupportPoint.BlockProductCloseToFrobeniusDet) : T.SiegelStratumTorsion :=
  TorsionAtPointAssembly.tors_of (tpFin hI hS hC) integralPointOverWeightSpace_holds
    (killingUnitOfCentralScalar_holds hK hA hC hS towerBaseRingChange_holds twLaw_holds ptsId_holds (tpCen hQ)) (tpSmall hQ h) unitTors
end UnitTorsionInputs
end Classicality
end
section

open NumberField
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld G Gal Ine IsFrob Zb)
open AutomorphyLiftingStatement (Ql Ol)
open IwahoriModel (Rank)
open scoped Classical Pointwise

noncomputable section
namespace Classicality
namespace CharacterOnInertia

theorem character_eq_one_of_mem_inertia {L : Fld} [NumberField L] {l : ℕ} [Fact l.Prime] (χ : G → (Ol l)ˣ) (hom : AutomorphyLiftingStatement.IsHom (Gal L) χ)
    (hfr : ∀ (w : Pl L) φ, w ∉ UnitaryTraceFormula.ovP L l → FrAt w φ → ((χ φ⁻¹ : (Ol l)ˣ) : Ol l) = Ideal.absNorm w.asIdeal)
    (w : Pl L) (hw : w ∉ UnitaryTraceFormula.ovP L l) (P : Ideal Zb) (hP : TameTaylorWilesSystems.Ov w P) (t : G) (ht : t ∈ Ine P ⊓ Gal L) : χ t = 1 := by
  have := hP.1
  obtain ⟨φ, hφ⟩ := CharactersWithLocalConditions.exists_frob L P
  have hD := CharactersWithLocalConditions.frob_Dec hφ
  have hφt : IsFrob L P (φ * t) := by
    refine ⟨mul_mem hφ.1 ht.2, fun x => ?_⟩
    have h2 : t • x - x ∈ P := ht.1 x
    have h3 : φ • (t • x - x) ∈ P := (CharactersWithLocalConditions.smul_mem_iff_of_Dec hD _).2 h2
    have e : (φ * t) • x - x ^ Nat.card (𝓞 L ⧸ P.under (𝓞 L)) =
        φ • (t • x - x) + (φ • x - x ^ Nat.card (𝓞 L ⧸ P.under (𝓞 L))) := by
      rw [mul_smul, smul_sub]; ring
    rw [e]; exact add_mem h3 (hφ.2 x)
  have e1 := hfr w φ hw ⟨P, hP, hφ⟩
  have e2 := hfr w (φ * t) hw ⟨P, hP, hφt⟩
  have hti : t⁻¹ ∈ Gal L := inv_mem ht.2
  have hφi : φ⁻¹ ∈ Gal L := inv_mem hφ.1
  have e3 : χ t⁻¹ * χ φ⁻¹ = χ φ⁻¹ := by
    rw [← hom _ hti _ hφi, ← mul_inv_rev]; exact Units.ext (e2.trans e1.symm)
  have h4 : χ t⁻¹ = 1 := by simpa using e3
  have h1 : χ 1 = 1 := by
    have := hom 1 (one_mem _) 1 (one_mem _); rw [mul_one] at this
    simpa using this.symm
  have := hom t ht.2 t⁻¹ hti
  rw [mul_inv_cancel, h4, mul_one, h1] at this
  exact this.symm

end CharacterOnInertia
theorem sxX_holds : PlaceIndexingDefs.SxX := by
  intro _ l _ E L _ _ q U _ _ F Z hF hZ hB 𝒢 h𝒢
  obtain ⟨-, -, -, -, -, -, -, hθw, P, hP, g, hg, hθg⟩ := h𝒢.th
  have hcx := h𝒢.base.2.2.2
  have hq := h𝒢.q2
  have ov : TameTaylorWilesSystems.Ov (cP 𝒢.q₂) (𝒢.cx • P) := LocalGlobalTorsion.T.HeckeDataPlaces.liesOver_conjugatePlace hP (WeightedShifting.CyclotomicUnramifiedStatement.complexConj_induces_cmConj L 𝒢.cx hcx)
  have hx : 𝒢.cx * g * 𝒢.cx⁻¹ ∈ Ine (𝒢.cx • P) ⊓ Gal L :=
    ⟨WeightedShifting.CyclotomicUnramifiedStatement.conj_mem_inertia_smul₅ P 𝒢.cx g hg.1, (WeightedShifting.CyclotomicUnramifiedStatement.complexConj_conj_mem_galoisGroup L 𝒢.cx hcx g hg.2).1⟩
  have hconj : 𝒢.cx * (𝒢.cx * g * 𝒢.cx⁻¹) * 𝒢.cx⁻¹ = g := by
    have hm := WeightedShifting.CyclotomicUnramifiedStatement.complexConj_mul_self₅ 𝒢.cx hcx
    rw [WeightedShifting.CyclotomicUnramifiedStatement.complexConj_inv_eq_self 𝒢.cx hcx]
    simp only [← mul_assoc, hm, one_mul]
    rw [mul_assoc, hm, mul_one]
  have hov : cP 𝒢.q₂ ∉ UnitaryTraceFormula.ovP L l := fun h => hq.1 (by
    have := (UnitarySimilitudeShimura.E.nat_mem_cPl (cP 𝒢.q₂) l).2 h
    rwa [AutomorphyLiftingStatement.cPl_cPl] at this)
  refine ⟨𝒢.cx * g * 𝒢.cx⁻¹, hx.2, ⟨𝒢.cx • P, ov, hx.1⟩, hθw (cP 𝒢.q₂) (𝒢.cx • P) hq.2.1 ov _ hx,
    CharacterOnInertia.character_eq_one_of_mem_inertia 𝒢.χ h𝒢.chi.1 h𝒢.chi.2.2 (cP 𝒢.q₂) hov (𝒢.cx • P) ov _ hx,
    h𝒢.res.2.1 (cP 𝒢.q₂) (𝒢.cx • P) (Or.inr (Or.inr rfl)) ov _ hx, ?_, ?_⟩
  · rw [hconj]; exact h𝒢.res.2.1 𝒢.q₂ P (Or.inr (Or.inl rfl)) hP g hg
  · rw [hconj]; exact hθg

end Classicality
end
end
section

open NumberField
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open IwahoriModel (Rank)
open scoped Classical

noncomputable section
namespace Classicality
namespace ContinuityNearOne
variable {l : ℕ} [Fact l.Prime]

theorem small {L : Fld} (f : G → Ql l) (hf : ContinuousOn f (Gal L)) (h1 : f 1 = 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : Fld, FiniteDimensional ℚ M ∧ ∀ h ∈ Gal L, h ∈ Gal M → ‖f h - 1‖ < δ := by
  have hV : Metric.ball (1 : Ql l) δ ∈ nhds (f 1) := by rw [h1]; exact Metric.ball_mem_nhds _ hδ
  have hpre := hf 1 (Gal L).one_mem hV
  obtain ⟨U, hU, hUs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hpre
  obtain ⟨M, hMf, hM⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb U).1 hU
  refine ⟨M, hMf, fun h hL hMh => ?_⟩
  have hx := hUs ⟨hM (show h ∈ M.fixingSubgroup from hMh), hL⟩
  simpa [Metric.mem_ball, dist_eq_norm] using hx

theorem unit_one {L : Fld} (χ : G → (Ol l)ˣ) (h : AutomorphyLiftingStatement.IsHom (Gal L) χ) : χ 1 = 1 := by
  have e := h 1 (Gal L).one_mem 1 (Gal L).one_mem
  rw [mul_one] at e
  exact mul_left_cancel (a := χ 1) (by rw [mul_one]; exact e.symm)

end ContinuityNearOne

theorem sxM_holds : PlaceIndexingDefs.SxM := by
  intro _ l _ E L _ _ q U _ _ F Z hF hZ hB 𝒢 h𝒢
  have hcx := h𝒢.base.2.2.2
  obtain ⟨M₁, hM₁, hθ⟩ := h𝒢.th.2.2.2.2.2.1
  have hl : (0 : ℝ) < ‖(l : Ql l)‖ ^ (𝒢.c + 1) :=
    pow_pos (norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)) _
  obtain ⟨M₂, hM₂, hχ⟩ := ContinuityNearOne.small (L := L) (fun g => (((𝒢.χ g : (Ol l)ˣ) : Ol l) : Ql l)) h𝒢.chi.2.1
    (by simp [ContinuityNearOne.unit_one 𝒢.χ h𝒢.chi.1]) hl
  obtain ⟨M₃, hM₃, hR⟩ := TraceDifferenceLinearRelation.cont_small h𝒢.res.1 (δ := 1 / 2) (by norm_num)
  have := hM₁
  have := hM₂
  have := hM₃
  obtain ⟨N, hN, hgal, hle⟩ := FramedDeformation.ReSt.normEx_holds (M₁ ⊔ M₂ ⊔ M₃) inferInstance
  have hN1 : Gal N ≤ Gal M₁ := CharactersWithLocalConditions.Gal_anti (le_trans (le_trans le_sup_left le_sup_left) hle)
  have hN2 : Gal N ≤ Gal M₂ := CharactersWithLocalConditions.Gal_anti (le_trans (le_trans le_sup_right le_sup_left) hle)
  have hN3 : Gal N ≤ Gal M₃ := CharactersWithLocalConditions.Gal_anti (le_trans le_sup_right hle)
  have hcG : 𝒢.cx ∈ Gal ⊥ := by
    rw [CharactersWithLocalConditions.Gal, IntermediateField.fixingSubgroup_bot]; exact Subgroup.mem_top _
  refine ⟨N, hN, fun h hL hNh => ?_⟩
  have hL' := (WeightedShifting.CyclotomicUnramifiedStatement.complexConj_conj_mem_galoisGroup L 𝒢.cx hcx h hL).1
  have hN' := hgal.2 𝒢.cx hcG h hNh
  exact ⟨hθ h hL (hN1 hNh), hθ _ hL' (hN1 hN'), (hχ h hL (hN2 hNh)).le, (hχ _ hL' (hN2 hN')).le,
    fun a b => lt_of_le_of_lt (hR h hL (hN3 hNh) a b) (by norm_num),
    fun a b => lt_of_le_of_lt (hR _ hL' (hN3 hN') a b) (by norm_num)⟩

end Classicality
end
end
section

namespace Classicality
namespace PlaceIndexingAssembly

theorem placeIndexing_all : PlaceIndexingDefs.SxX ∧ PlaceIndexingDefs.SxM ∧ PlaceIndexingDefs.PlacesOverPrimeMemSn ∧ PlaceIndexingDefs.PlacesHaveRankIndex :=
  ⟨sxX_holds, sxM_holds, placesOverPrimeMemSn_holds, placesHaveRankIndex_holds⟩

end PlaceIndexingAssembly
end Classicality

end
section

namespace Classicality
namespace UnitTorsionInputs
theorem pointsOverIntegral_of (hI : T.IwahoriLevelBounds) (hS : T.SiegelStratumInflation) (hC : T.ConcreteClassicalityData) : SatakeSubmultiset.PointsOverIntegral :=
  SatakeSubmultiset.intO_of_monomialFiltrationData finM_holds (twOf_holds towerLongExactSequence_holds twLaw_holds) towerLongExactSequence_holds twLaw_holds
    (twFin_holds towerLongExactSequence_holds twLaw_holds twDep_holds) towerNakayama_holds twDep_holds (zbBndP hI hS hC) zbFil
theorem torsP' (hA : T.AbstractClassicality) (hC : T.ConcreteClassicalityData) (hQ : T.CentralElementsAction) (hS : T.SiegelStratumInflation) (hI : T.IwahoriLevelBounds) (hK : T.CentralActsByCoefficients) (hM : T.MonomialModuleContinuity) (hG : T.GlobEx)
    (h1 : CentralCharacterCone.CenKillOf) (h2 : PrincipalValueDefs.DeepOf) (h4 : SmallDeterminantDefs.PrincipalPlacePairChoice) : T.SiegelStratumTorsion := by
  have hO : SatakeSubmultiset.PointsOverIntegral := @pointsOverIntegral_of hI @hS hC
  have hc : SatakeSubmultiset.CenOne :=
    @CentralCharacterTrivialProof.cenOneOf_of_split ConeRelationAtOne.relOneOf_holds h1 hA hC hK hM ptsId_holds @hS towerBaseRingChange_holds twLaw_holds
  have hP : SatakeSubmultiset.PrincipalDivisorValue := @principalDivisorValueOfInputs_holds h2 prodOneAddPowCongrOneOfIntegral_holds hQ @hG @hO @hc
  have hSat : SatakeSubmultiset.SatSub := @SatakeSubmultiset.satSub_of @pointFactorsThroughUltrafilter₂ @SatakeLabels.satakeOperatorLabels_holds
  have hT : ResidualPigeonholeDefs.Twist := @twistOf_holds (@twChoice_holds @sxX_holds @sxM_holds @placesOverPrimeMemSn_holds @placesHaveRankIndex_holds) @frobeniusEigenvaluesNormOne_of_pigeonhole prinEx_holds rayF
    @hO @hP @hSat
  have hG' : SatakeSubmultiset.CentralValueResiduallyDet := @PigeonholeSequenceAssembly.centralValueResiduallyDet_of @hT @frobeniusEigenvaluesNormOne_of_pigeonhole (ResidualPigeonholeDerivation.residualPigeonhole_of pigeonholeProduct_holds)
  have hD : SmallDeterminantSupportPoint.BlockProductCloseToFrobeniusDet := @sdFinOf_holds @h4 prinEx_holds rayF @hO @hP @hG'
  exact @torsP_of hA hC hQ @hS hI blockScalarFormula_holds₂ @hD
theorem torsP (hA : T.AbstractClassicality) (hC : T.ConcreteClassicalityData) (hQ : T.CentralElementsAction) (hS : T.SiegelStratumInflation) (hI : T.IwahoriLevelBounds) (hK : T.CentralActsByCoefficients) (hM : T.MonomialModuleContinuity) (hG : T.GlobEx) :
    T.SiegelStratumTorsion := @torsP' hA hC hQ @hS hI hK hM @hG CentralCharacterTrivialProof.cenKillOf_holds deepOf_holds @centralChoice_holds
end UnitTorsionInputs
end Classicality
end
