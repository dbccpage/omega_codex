import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeightedPoints.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.PlaceRepresentatives
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.QuadraticDescent
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealBaseChange.QuadraticSteps
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.HeckeData
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.TeichmullerSection
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalCM.InertiaCharacters
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.AllWeights.HeckePolynomialReduction
section
open NumberField
open scoped Pointwise Classical
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open FramedDeformation (Trc HasRepresentativeNear TaylorWilesPrimes)
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace InertiaConjugatePlaces

theorem complexConj_mem_gal_realSubfield_not_mem (L : Fld) [NumberField L] [IsCMField L] {c : G} (hc : AutomorphicRepresentationsGL.IsCx c) :
    c ∈ Gal (PolarisedDeformation.kp L) ∧ c ∉ Gal L := by
  refine ⟨?_, TotallyRealFunctoriality.QuadraticStepLifting.complexConj_notMem_gal_of_isCMField hc⟩
  rw [← PolarisedDeformation.kb.maximalReal_eq_maximalReal L]
  exact (AutomorphicRepresentationsGL.complexConj_mem_gal_and_sq inferInstance hc).1

theorem liesOver_conjPlace_complexConj_smul₂ {L : Fld} [NumberField L] [IsCMField L] {c : G} (hc : AutomorphicRepresentationsGL.IsCx c) {w : Pl L} {P : Ideal Zb}
    (h : TameTaylorWilesSystems.Ov w P) : TameTaylorWilesSystems.Ov (cP w) (c • P) :=
  LocalGlobalTorsion.T.HeckeDataPlaces.liesOver_conjugatePlace h (complexConj_mem_gal_realSubfield_not_mem L hc)

theorem triv_conj {L : Fld} {M : Type} [Monoid M] (ρ : G → M)
    (hom : ∀ g ∈ Gal L, ∀ h ∈ Gal L, ρ (g * h) = ρ g * ρ h) (one : ρ 1 = 1) {s y : G} (hs : s ∈ Gal L)
    (hy : y ∈ Gal L) (h : ρ y = 1) : ρ (s * y * s⁻¹) = 1 := by
  have hsi : s⁻¹ ∈ Gal L := inv_mem hs
  rw [hom _ (mul_mem hs hy) _ hsi, hom _ hs _ hy, h, mul_one, ← hom _ hs _ hsi, mul_inv_cancel, one]

variable {L : Fld} [NumberField L] [IsCMField L] {l m : ℕ} [Fact l.Prime] {a : ℕ} {δ₀ : ℝ}
  {D : WeightedPointData L l m a δ₀} {q : ℕ} {E' : Cf l} {K : ℕ}

theorem exists_smul_eq_of_liesOver_conjPlace (V : WeightedPointLevelData D q) (i : Fin q) {P : Ideal Zb} (hov : TameTaylorWilesSystems.Ov (cP (V.Y.w i)) P) :
    ∃ s ∈ Gal L, P = s • (D.cx • V.Q.P i) :=
  TameTaylorWilesSystems.UnitaryFormTowers.same_place_of_liesOver (liesOver_conjPlace_complexConj_smul₂ D.hcx (V.tw.ov i)) hov

theorem eq_one_of_mem_inertia_conj_smul (A : WeightedPointGaloisData D) (V : WeightedPointLevelData D q) {x : V.Y.T₁ →+* Trc E' K} {t δ : Fin q × Fin m → OE E'}
    {ρ : G → Matrix (Fin m) (Fin m) (Trc E' K)} (hom : ∀ g ∈ Gal L, ∀ h ∈ Gal L, ρ (g * h) = ρ g * ρ h)
    (one : ρ 1 = 1) (hQ : AtQ V x t δ ρ) (i : Fin q) {s : G} (hs : s ∈ Gal L) :
    ∀ g ∈ Ine (s • (D.cx • V.Q.P i)) ⊓ Gal L, ρ g = 1 := by
  intro g hg
  obtain ⟨hg1, hg2⟩ := Subgroup.mem_inf.1 hg
  have g1 : s⁻¹ * g * s ∈ Ine (D.cx • V.Q.P i) := AutomorphyLiftingStatement.mem_Ine_smul.1 hg1
  have g2 : D.cx⁻¹ * (s⁻¹ * g * s) * D.cx ∈ Ine (V.Q.P i) := AutomorphyLiftingStatement.mem_Ine_smul.1 g1
  have hci : D.cx⁻¹ = D.cx := inv_eq_of_mul_eq_one_right A.conj.1
  rw [hci] at g2
  have gL : s⁻¹ * g * s ∈ Gal L := mul_mem (mul_mem (inv_mem hs) hg2) hs
  have g3 := (hQ i).2.2.1 _ (Subgroup.mem_inf.2 ⟨g2, A.conj.2 _ gL⟩)
  have e : D.cx * (D.cx * (s⁻¹ * g * s) * D.cx) * D.cx = (D.cx * D.cx) * (s⁻¹ * g * s) * (D.cx * D.cx) := by
    simp only [mul_assoc]
  rw [e, A.conj.1, one_mul, mul_one] at g3
  have := triv_conj ρ hom one hs gL g3
  rwa [show s * (s⁻¹ * g * s) * s⁻¹ = g by group] at this

end InertiaConjugatePlaces

theorem InertiaConjugatePlaces.unramifiedOffTaylorWilesPlaces_holds : UnramifiedConjugateStatements.UnramifiedOffTaylorWilesPlaces := by
  intro L _ _ l m _ a δ₀ D A q V E' K x t δ ρ hom one hQ hoff P hP hout hns g hg
  obtain ⟨w, hov⟩ : ∃ w : Pl L, TameTaylorWilesSystems.Ov w P := ⟨(PolarisedDeformation.pt L P hP).v, (TameTaylorWilesSystems.UnitaryDatumConstruction₂.liesOver_iff_exists _ P).2 ⟨hP, rfl⟩⟩
  have hwS : w ∉ D.S := (D.out _ P hov).1 hout
  by_cases h1 : w ∈ V.S1
  swap
  · exact hoff _ P h1 hov g hg
  have h2 : w ∈ D.S ∪ Finset.image V.Y.w Finset.univ ∪
      Finset.image (fun i => cP (V.Y.w i)) Finset.univ := h1
  rw [Finset.mem_union, Finset.mem_union, Finset.mem_image, Finset.mem_image] at h2
  simp only [Finset.mem_univ, true_and] at h2
  rcases h2 with (h1 | ⟨i, hi⟩) | ⟨i, hi⟩
  · exact absurd h1 hwS
  · exact absurd (TameTaylorWilesSystems.UnitaryFormTowers.same_place_of_liesOver (hi ▸ V.tw.ov i) hov) (hns i)
  · obtain ⟨s, hs, hsP⟩ := InertiaConjugatePlaces.exists_smul_eq_of_liesOver_conjPlace V i (hi ▸ hov)
    rw [hsP] at hg
    exact InertiaConjugatePlaces.eq_one_of_mem_inertia_conj_smul A V hom one hQ i hs g hg
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open FramedDeformation (Trc HasRepresentativeNear TaylorWilesPrimes)
open scoped Pointwise Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace FrobeniusCharpolyConjugatePlace

theorem conjugateFrobeniusCharpoly_holds : UnramifiedConjugateStatements.ConjugateFrobeniusCharpoly := by
  intro L _ _ l m _ a δ₀ D A q V E' K x t δ ρ hom one hQ i P φ hov hfr
  obtain ⟨s, hs, hsP⟩ := InertiaConjugatePlaces.exists_smul_eq_of_liesOver_conjPlace V i hov
  have hc := InertiaConjugatePlaces.complexConj_mem_gal_realSubfield_not_mem L D.hcx
  have hci : D.cx⁻¹ = D.cx := inv_eq_of_mul_eq_one_right A.conj.1
  have hf0 := V.ok.frob i
  have hf1 : IsFrob (PolarisedDeformation.kp L) (D.cx • V.Q.P i) (D.cx * V.Q.φ i * D.cx⁻¹) := WeilDeligneTheory.IsFrob.conj hf0 hc.1
  have hmax1 : (D.cx • V.Q.P i).IsMaximal := (InertiaConjugatePlaces.liesOver_conjPlace_complexConj_smul₂ D.hcx (V.tw.ov i)).1
  have hloc : AutomorphyLiftingStatement.loc (PolarisedDeformation.kp L) (D.cx • V.Q.P i) ≤ Gal L := by
    intro g hg
    obtain ⟨hg1, hg2⟩ := Subgroup.mem_inf.1 hg
    have h3 : D.cx⁻¹ * g * D.cx ∈ AutomorphyLiftingStatement.loc (PolarisedDeformation.kp L) (V.Q.P i) :=
      Subgroup.mem_inf.2 ⟨AutomorphyLiftingStatement.mem_Dec_smul.1 hg1, mul_mem (mul_mem (inv_mem hc.1) hg2) hc.1⟩
    have h4 := (Subgroup.mem_inf.1 (V.ok.split i h3)).1
    have h5 := A.conj.2 _ h4
    rwa [hci, show D.cx * (D.cx * g * D.cx) * D.cx = (D.cx * D.cx) * g * (D.cx * D.cx) by simp only [mul_assoc],
      A.conj.1, one_mul, mul_one] at h5
  have : FiniteDimensional ℚ (PolarisedDeformation.kp L) := PolarisedDeformation.kb.maximalReal_eq_maximalReal L ▸ inferInstance
  have hf2 : IsFrob L (D.cx • V.Q.P i) (D.cx * V.Q.φ i * D.cx⁻¹) :=
    EllipticTateModule.TeichmullerQuadraticTwisting.frob_up (PolarisedDeformation.kb.maximalReal_eq_maximalReal L ▸ AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.maximalRealSubfield_le₃ L) hloc hf1
  have hf3 : IsFrob L P (s * (D.cx * V.Q.φ i * D.cx⁻¹) * s⁻¹) := hsP ▸ WeilDeligneTheory.IsFrob.conj hf2 hs
  have hu := DerivedPatching.DecompositionInertiaCharacters.frobenius_mul_inv_mem_inertia₃ hfr hf3
  have hρu : ρ (s * (D.cx * V.Q.φ i * D.cx⁻¹) * s⁻¹ * φ⁻¹) = 1 := by
    rw [hsP] at hu; exact InertiaConjugatePlaces.eq_one_of_mem_inertia_conj_smul A V hom one hQ i hs _ hu
  have hy : D.cx * (V.Q.φ i)⁻¹ * D.cx⁻¹ ∈ Gal L := by
    have := inv_mem hf2.1
    rwa [show (D.cx * V.Q.φ i * D.cx⁻¹)⁻¹ = D.cx * (V.Q.φ i)⁻¹ * D.cx⁻¹ by group] at this
  have e : φ⁻¹ = (s * (D.cx * (V.Q.φ i)⁻¹ * D.cx⁻¹) * s⁻¹) * (s * (D.cx * V.Q.φ i * D.cx⁻¹) * s⁻¹ * φ⁻¹) := by
    group
  have hsy : s * (D.cx * (V.Q.φ i)⁻¹ * D.cx⁻¹) * s⁻¹ ∈ Gal L := mul_mem (mul_mem hs hy) (inv_mem hs)
  rw [e, hom _ hsy _ (Subgroup.mem_inf.1 hu).2, hρu, mul_one, hom _ (mul_mem hs hy) _ (inv_mem hs), hom _ hs _ hy,
    mul_assoc, Matrix.charpoly_mul_comm, mul_assoc, ← hom _ (inv_mem hs) _ hs, inv_mul_cancel, one, mul_one, hci]

end FrobeniusCharpolyConjugatePlace
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open FramedDeformation (Trc HasRepresentativeNear TaylorWilesPrimes)
open NormFunctor (LvJ IxS TwOf placesOverSplitPrimes heckeComparisonPlaces₂ IsHyperspecialOutsideLevel AdmissibleFieldData IsHeckeEigenvalueOfRep TorsionRepOfLevel mkT incO elementarySymmetricValue Cmn)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace UnramifiedOffFiniteSet

theorem pFin_of (hU : UnramifiedConjugateStatements.UnramifiedOffTaylorWilesPlaces) (hC : UnramifiedConjugateStatements.ConjugateFrobeniusCharpoly) (hB : UnramifiedConjugateStatements.MaximalIdealLiesOverPlace) : PFin := by
  intro L _ _ l m _ a δ₀ D A q V 𝒯 ε r M K K₁ K' h₁ h E' hE x t δ ρ ρ₂ κ hP hε hT hQ hbox
  have hhom : ∀ g ∈ Gal L, ∀ g' ∈ Gal L,
      (ρ (g * g')).map (truncationReduction₂ E' h) = (ρ g).map (truncationReduction₂ E' h) * (ρ g').map (truncationReduction₂ E' h) := by
    intro g hg g' hg'
    rw [hT.smoothHomTriple₂.h1.1 g hg g' hg', Matrix.map_mul]
  have hone : (ρ 1).map (truncationReduction₂ E' h) = 1 := by
    rw [hT.smoothHomTriple₂.h1.2.1]; exact Matrix.map_one _ (map_zero _) (map_one _)
  have key : ∀ i P φ, (V.Y.inj i).1.1 ∈ heckeComparisonPlaces₂ l D.c D.E₀ L ∪ Set.range (fun i => cP (V.Y.w i)) →
      TameTaylorWilesSystems.Ov (V.Y.inj i).1.1 P → IsFrob L P φ →
      Cmn (((-1) ^ ((V.Y.inj i).2.val + 1) * (Ideal.absNorm (V.Y.inj i).1.1.asIdeal : Trc E' K) ^
        (((V.Y.inj i).2.val + 1) * (V.Y.inj i).2.val / 2)) * x (X (Sum.inl i)))
        (((ρ φ⁻¹).map (truncationReduction₂ E' h)).charpoly.coeff (m - ((V.Y.inj i).2.val + 1))) := by
    intro i P φ hw hov hfr
    have hk : (V.Y.inj i).2.val + 1 ≤ m := (V.Y.inj i).2.isLt
    by_cases hc : ∃ j, (V.Y.inj i).1.1 = cP (V.Y.w j)
    · obtain ⟨j, hj⟩ := hc
      have hcp := hC L l m a δ₀ D A q V E' K' ((truncationReduction₂ E' h).comp ((truncationReduction₂ E' h₁).comp x)) t δ
        (fun g => (ρ g).map (truncationReduction₂ E' h)) hhom hone hQ j P φ (hj ▸ hov) hfr
      have hq := ((hQ j).2.2.2)
      rw [show ((ρ φ⁻¹).map (truncationReduction₂ E' h)).charpoly = _ from hcp, hq, TruncatedReductionLemmas.coeff_sum_C_mul_X_pow_sub _ _ hk]
      simp only [RingHom.comp_apply]
      rw [← hj, HeckeVariableInjection.tY_inj_eq_X_inl, hj, HeckeVariableInjection.absNorm_conjPlace_eq_one_truncation V (le_trans hP.le le_rfl) j, one_pow, mul_one]
      have e : ((-1) ^ ((V.Y.inj i).2.val + 1) * truncationReduction₂ E' h (truncationReduction₂ E' h₁ (x (X (Sum.inl i))))  : Trc E' K') =
          truncationReduction₂ E' h (truncationReduction₂ E' h₁ ((-1) ^ ((V.Y.inj i).2.val + 1) * x (X (Sum.inl i)))) := by
        simp [map_mul, map_pow, map_neg, map_one]
      rw [e]; exact TruncatedReductionLemmas.common_truncationReduction_comp h₁ h _
    · push Not at hc
      have hwc : (V.Y.inj i).1.1 ∈ heckeComparisonPlaces₂ l D.c D.E₀ L := by
        rcases hw with hw | ⟨j, hj⟩
        · exact hw
        · exact absurd hj.symm (hc j)
      have hcw : cP (V.Y.inj i).1.1 ≠ (V.Y.inj i).1.1 := by
        obtain ⟨z, hz, _, hz'⟩ := hwc.1
        intro he
        rw [show AutomorphyLiftingStatement.conjPlace L (V.Y.inj i).1.1 = (V.Y.inj i).1.1 from he] at hz'
        exact hz' hz
      have hwS : (V.Y.inj i).1.1 ∉ V.S1 := by
        have hr := ((V.tw.rng (V.Y.inj i)).1 ⟨i, rfl⟩).2
        simp only [WeightedPointLevelData.S1, addTaylorWilesPlaces, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
        exact ⟨⟨(V.Y.inj i).1.2, fun j e => hr j e.symm⟩, fun j e => hc j e.symm⟩
      have hW : (V.Y.inj i).1.1 ∈ ComparisonPlaces₃ l D.c D.E₀ V.S1 := ⟨hwS, hcw, hwc.1, hwc.2⟩
      have hch := (hT.chp _ hW P φ hov hfr).2.1
      rw [Matrix.charpoly_map, hch, Polynomial.coeff_map, TruncatedReductionLemmas.hpoly_coeff _ _ _ hk,
        HeckeVariableInjection.evaluation_at_point V V.S1 _ hwS hcw (by omega) hk, HeckeVariableInjection.tY_inj_eq_X_inl]
      simp only [RingHom.comp_apply]
      have e : truncationReduction₂ E' h ((-1) ^ ((V.Y.inj i).2.val + 1) *
          ((Ideal.absNorm (V.Y.inj i).1.1.asIdeal : ℕ) : Trc E' K₁) ^ (((V.Y.inj i).2.val + 1) * ((V.Y.inj i).2.val + 1 - 1) / 2) *
          truncationReduction₂ E' h₁ (x (X (Sum.inl i)))) =
          truncationReduction₂ E' h (truncationReduction₂ E' h₁ ((-1) ^ ((V.Y.inj i).2.val + 1) * (Ideal.absNorm (V.Y.inj i).1.1.asIdeal : Trc E' K) ^
            (((V.Y.inj i).2.val + 1) * (V.Y.inj i).2.val / 2) * x (X (Sum.inl i)))) := by
        simp [map_mul, map_pow, map_neg, map_one, map_natCast]
      rw [e]; exact TruncatedReductionLemmas.common_truncationReduction_comp h₁ h _
  refine ⟨⟨hhom, hone, ?_, ?_, ?_, fun i => (hQ i).1, fun i => (hQ i).2.1, ?_⟩, ?_, key⟩
  · obtain ⟨N, hN, hs⟩ := hT.smoothHomTriple₂.h1.2.2
    exact ⟨N, hN, fun g hg hgN => by
      show (ρ g).map (truncationReduction₂ E' h) = 1
      rw [hs g hg hgN]; exact Matrix.map_one _ (map_zero _) (map_one _)⟩
  · exact hU L l m a δ₀ D A q V E' K' ((truncationReduction₂ E' h).comp ((truncationReduction₂ E' h₁).comp x)) t δ
      (fun g => (ρ g).map (truncationReduction₂ E' h)) hhom hone hQ (fun w P hw hov g hg => by
        show (ρ g).map (truncationReduction₂ E' h) = 1
        rw [(hT.unr w P hw hov g hg).1]; exact Matrix.map_one _ (map_zero _) (map_one _))
  · intro g hg i j
    obtain ⟨o, ho, hcg⟩ := hT.near.1 g hg i j
    exact ⟨o, by rw [Matrix.map_apply, ← ho]; exact (TruncatedReductionLemmas.truncationReduction_mk₄ h o).symm, le_trans hcg hε⟩
  · intro P hPm hl
    obtain ⟨v, hv, hov⟩ := hB L l P hPm hl
    exact hbox v hv P hov
  · intro i P φ hw h0 hov hfr
    have hk := key i P φ (Or.inl hw) hov hfr
    rw [h0] at hk
    simp only [zero_add, pow_one, mul_zero, Nat.zero_div, pow_zero, mul_one, neg_one_mul] at hk
    have hcm := TruncatedReductionLemmas.common_truncation_neg hk
    rw [neg_neg] at hcm
    have hne : Nonempty (Fin m) := ⟨⟨0, by have := D.one; omega⟩⟩
    rw [Matrix.trace_eq_neg_charpoly_coeff, Fintype.card_fin]
    exact hcm

end UnramifiedOffFiniteSet

theorem pFin_holds : PFin :=
  UnramifiedOffFiniteSet.pFin_of InertiaConjugatePlaces.unramifiedOffTaylorWilesPlaces_holds FrobeniusCharpolyConjugatePlace.conjugateFrobeniusCharpoly_holds MaximalIdealOverPlace.maximalIdealLiesOverPlace_holds

end WeightedShifting
end
end
