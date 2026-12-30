import Gln.Reciprocity.RegularWeight.Statements.LocalGlobalCompatibility.ParametricShiftingStatements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.WeightRangeTwist
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.GaloisPoints.PointIdeals
import Gln.Reciprocity.RegularWeight.NumberFields.CMFields.SplitPlaces
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DegreeShifting.GenericElement
section

open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open WeightedShifting
open scoped Classical
set_option linter.unusedVariables false

noncomputable section
namespace NormFunctor.CrystallineLocalBoxes

theorem boxI_of_boxW {k : Fld} {p n : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {a : (k →+* ℂ) → Fin (n + 1) → ℤ}
    {P : Ideal Zb} {r : Rep (n + 1) (Ol p)} {B : ℤ} (hb : ∀ τ i, |a τ i| ≤ B) (h : _root_.Crystallinity.IsCrystallineInWeightRange ι a P r) :
    AutomorphyLifting.X.IsCrystallineWeightsIn (n + 1) (-B) (B + n) k P r := by
  obtain ⟨hc, M, hM, hw⟩ := h
  refine ⟨hc, M, hM, fun j hj x hx => ?_⟩
  obtain ⟨h1, h2⟩ := hw j hj x hx
  have e1 := abs_le.1 (hb (ι.toRingHom.comp (j.comp (algebraMap k Qb))) (Fin.last n))
  have e2 := abs_le.1 (hb (ι.toRingHom.comp (j.comp (algebraMap k Qb))) 0)
  constructor <;> linarith [e1.1, e2.2]

theorem natCast_mem_of_liesOver₂ {L : Fld} [NumberField L] {l : ℕ} {a : Pl L} {P : Ideal Zb} (ha : a ∈ UnitaryTraceFormula.ovP L l)
    (hov : TameTaylorWilesSystems.Ov a P) : (l : Zb) ∈ P := by
  have h : ((l : ℕ) : 𝓞 L) ∈ P.under (𝓞 L) := hov.2 ▸ ha
  rw [Ideal.under, Ideal.mem_comap, map_natCast] at h
  exact h

theorem boxI_aut (hC : FramedDeformation.CrystallineBox.CrystallineAnyWeight) {L : Fld} [NumberField L] [IsCMField L] {l : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ)
    (E₀ : Fld) (N B' : ℕ) (c : ℤ) (hN : 1 < N) (a : Pl L) (ha : a ∈ UnitaryTraceFormula.ovP L l) (S : Finset (Pl L))
    (x : GPt l ι E₀ N S) (P : Ideal Zb) (e : ℤ) (σ : Rep N (Ol l)) (hx : IsRegAlgConjSelfDualCuspidalPoint ι False B' a x) (hov : TameTaylorWilesSystems.Ov a P)
    (he : |e| ≤ c) (hσ : IsRep (AutomorphyLiftingStatement.loc L P) σ)
    (hg : ∀ g ∈ AutomorphyLiftingStatement.loc L P, (AutomorphyLiftingStatement.gen σ g).val = eps l g ^ e • (AutomorphyLiftingStatement.gen x.r g).val) :
    AutomorphyLifting.X.IsCrystallineWeightsIn N (-(B' : ℤ) - c) (B' + N + c) L P σ := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  obtain ⟨Q, wt, hR, hCoh, hSphIn, hlv, _, hbd, hfr⟩ := hx
  let v : UnitarySimilitudeShimura.Over L a := ⟨P, hov.1, hov.2.symm⟩
  have hsph : (Q.loc a).Sph := by
    have h := hlv
    rw [HasIwahoriOrHyperspecialFixedVector, iwahoriOrHyperspecialLevel₂, if_neg not_false] at h
    exact h
  have hev : ∀ᶠ w in Filter.cofinite, ∀ v : UnitarySimilitudeShimura.Over L w,
      UnitarySimilitudeShimura.HasFrobeniusCharpoly ι L v.P x.r (UnitaryTraceFormula.NormalizedHeckePolynomial (n + 1) w (AutomorphicTensorProduct.sat (Q.loc w))) :=
    Filter.eventually_cofinite.2 (S.finite_toSet.subset fun w hw => by_contra fun hS => hw (hfr w hS))
  have hbox := hC L l ι n Q wt x.r (by omega) hR hCoh.2.2 x.at'.1 x.at'.2.1 hev a v ha hsph
  have h1 := boxI_of_boxW (B := (B' : ℤ)) (fun τ i => by exact_mod_cast hbd τ i) hbox
  have h2 := EichlerShimuraIwahori.crystallineBox_cyclotomicTwist e hσ hg h1
  have e1 := abs_le.1 he
  refine EichlerShimuraIwahori.crystallineBox_mono ?_ ?_ h2 <;> push_cast <;> linarith [e1.1, e1.2]

theorem boxS_aut (hB : SemistableCompatibility.T.IwahoriCuspFormGaloisRep) {L : Fld} [NumberField L] [IsCMField L] {l : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ)
    (E₀ : Fld) (N B' : ℕ) (c : ℤ) (hN : 1 < N) (hGF : NonPolarizableAndCovers.IsGoodField L l ι N)
    (hdeg : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → N ≤ PerfectRingCohomology.deg l L P) (a : Pl L) (ha : a ∈ UnitaryTraceFormula.ovP L l)
    (S : Finset (Pl L)) (x : GPt l ι E₀ N S) (P : Ideal Zb) (e : ℤ) (σ : Rep N (Ol l)) (hx : IsRegAlgConjSelfDualCuspidalPoint ι True B' a x)
    (hov : TameTaylorWilesSystems.Ov a P) (he : |e| ≤ c) (hσ : IsRep (AutomorphyLiftingStatement.loc L P) σ)
    (hg : ∀ g ∈ AutomorphyLiftingStatement.loc L P, (AutomorphyLiftingStatement.gen σ g).val = eps l g ^ e • (AutomorphyLiftingStatement.gen x.r g).val) :
    SemistableCompatibility.IsSemistableWeightsInRange N (-(B' : ℤ) - c) (B' + N + c) L P σ := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  obtain ⟨Q, wt, hR, hCoh, hSphIn, hlv, _, hbd, hfr⟩ := hx
  let v : UnitarySimilitudeShimura.Over L a := ⟨P, hov.1, hov.2.symm⟩
  have hiw : AutomorphicRepresentationsGL.Fixes (Q.loc a) (AutomorphicRepresentationsGL.Iw a (n + 1)) := by
    have h := hlv
    rw [HasIwahoriOrHyperspecialFixedVector, iwahoriOrHyperspecialLevel₂, if_pos trivial] at h
    exact h
  have hev : ∀ᶠ w in Filter.cofinite, ∀ v : UnitarySimilitudeShimura.Over L w,
      UnitarySimilitudeShimura.HasFrobeniusCharpoly ι L v.P x.r (UnitaryTraceFormula.NormalizedHeckePolynomial (n + 1) w (AutomorphicTensorProduct.sat (Q.loc w))) :=
    Filter.eventually_cofinite.2 (S.finite_toSet.subset fun w hw => by_contra fun hS => hw (hfr w hS))
  have hbox := hB L l ι n Q wt x.r a v (-(B' : ℤ)) (B' + (n + 1 : ℕ)) (by omega) hGF hCoh hSphIn
    ⟨x.at'.1, x.at'.2.1, hev⟩ ha (hdeg P hov.1 (natCast_mem_of_liesOver₂ ha hov)) hiw
    (fun τ i => by have := abs_le.1 (hbd τ i); constructor <;> push_cast <;> linarith [this.1, this.2])
  have h2 := EichlerShimuraIwahori.semistableBox_cyclotomicTwist e hσ hg hbox
  have e1 := abs_le.1 he
  refine EichlerShimuraIwahori.semistableBox_mono ?_ ?_ h2 <;> push_cast <;> linarith [e1.1, e1.2]

theorem degreeShifting_trace_of_charpoly {L : Fld} [NumberField L] [IsCMField L] {l m : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ}
    {wt : (L →+* ℂ) → Fin m → ℤ} {J : LvJ L m} {S : Finset (Pl L)} {E₀ : Fld} {𝒯 : TorsionLocalCondition l (Fin m)}
    {R' : Rep m (Ol l)} (hm : 0 < m) (H : NormFunctor.DegreeShiftingWithHeckePolynomials ι wt J S E₀ 𝒯 R') : NormFunctor.DegreeShiftingLocalGlobal₂ ι wt J S E₀ 𝒯 R' := by
  intro M u hh δ₀ h1 h2 h3 h4 h5 h6
  obtain ⟨E₂, h', Kn, c₀, a1, a2, a3, a4, H2⟩ := H M u hh δ₀ h1 h2 h3 h4 h5 h6
  refine ⟨E₂, h', Kn, c₀, a1, a2, a3, a4, ?_⟩
  intro c hc E hE fdE hR V _ _ ρC d W θ' T q ιq hwt' hlat hTV hout
  obtain ⟨s, N₁, cg, ε', Kf, hε', H3⟩ := H2 c hc E hE fdE hR V ρC d W θ' T q ιq hwt' hlat hTV hout
  refine ⟨s, N₁, cg, ε', Kf, hε', fun n b Q Y hbn hQ hφ hTw => ?_⟩
  obtain ⟨g, 𝔍, hd⟩ := H3 n b Q Y hbn hQ hφ hTw
  exact ⟨g, 𝔍, NormFunctor.DegreeShiftingLevelRestriction.degreeShiftingLevel_of_charpoly hm W θ' T _ R' N₁ cg ε' Kf _ _ b Q Y g 𝔍 Set.subset_union_left hd⟩

end NormFunctor.CrystallineLocalBoxes

end
end
section

open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open WeightedShifting
open scoped Classical
set_option linter.unusedVariables false

noncomputable section
namespace NormFunctor.InitialPointLevel

theorem seed_of {L : Fld} [NumberField L] [IsCMField L] {l m : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ) (iw : Prop) (A : ℕ)
    (wt : (L →+* ℂ) → Fin m → ℤ) (J : LvJ L m) (S : Finset (Pl L)) (E₀ : Fld) (R' : Rep m (Ol l))
    (π' : AutomorphicRepresentationsGL.Cusp L (Fin m)) (hm : 1 < m) (hwt : ∀ τ i, |wt τ i| ≤ A) (hF : AdmissibleFieldData l m L E₀ S) (hJ : IsHyperspecialOutsideLevel l J S)
    (hJl : ∀ w ∈ UnitaryTraceFormula.ovP L l, J w = iwahoriOrHyperspecialLevel₂ iw m w) (hWt : π'.Wt wt) (hAtt : AutomorphyLifting.E.IsAttachedHalfExponent π' ι (AutomorphyLifting.E.hf m) R')
    (hirr : Submodule.span (Ql l) ((fun g => (AutomorphyLiftingStatement.gen R' g).val) '' FramedDeformation.CyclotomicTowerGroup l L) = ⊤) (hprin : IsPrincipalCongruenceLevel l J)
    (hfix : ∀ w, ∃ y : (π'.loc w).Y, y ≠ 0 ∧ ∀ z ∈ J w, (π'.loc w).π z y = y)
    (hfrob : ∀ w ∉ S, ∀ P, TameTaylorWilesSystems.Ov w P → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι L P R' (UnitaryTraceFormula.NormalizedHeckePolynomial m w (AutomorphicTensorProduct.sat (π'.loc w)))) :
    InitialGaloisDatum ι iw A wt J S E₀ R' π' where
  one := hm
  bd := hwt
  fld := hF
  good := hJ
  atl := hJl
  wt := hWt
  rep := hAtt.1
  irr := hirr
  isPrincipalCongruenceLevel₂ := hprin
  sph := fun w hw => by
    have h := hfix w
    rw [hJ.off w hw] at h
    exact h
  frob := hfrob

theorem localLevel_false_eq_integralGL {L : Fld} [NumberField L] (m : ℕ) (w : Pl L) : iwahoriOrHyperspecialLevel₂ False m w = SymplecticTransfer.IntegralGLSubgroup w (Fin m) := by
  rw [iwahoriOrHyperspecialLevel₂, if_neg not_false]

theorem localLevel_true_eq_iwahori {L : Fld} [NumberField L] (m : ℕ) (w : Pl L) : iwahoriOrHyperspecialLevel₂ True m w = AutomorphicRepresentationsGL.Iw w m := by
  rw [iwahoriOrHyperspecialLevel₂, if_pos trivial]

end NormFunctor.InitialPointLevel

namespace WeightedShifting
open NormFunctor.InitialPointLevel NormFunctor.CrystallineLocalBoxes

theorem dslgcofp_holds : CrystallineCompatibilityOfShifting := by
  intro hD hC m A
  obtain ⟨B', hB'⟩ := hD m A
  refine ⟨(-(B' : ℤ) - ((B' : ℤ) + m)), ((B' : ℤ) + ((2 * m : ℕ) : ℤ) + ((B' : ℤ) + m)), by omega, ?_⟩
  intro L _ _ l _ ι wt J S E₀ R' π' hm hz hwt hF hJ hJl hWt hCsd hAtt hirr hprin hfix hfrob
  exact hB' False L l ι wt J S E₀ R' π' (fun n k P σ => AutomorphyLifting.X.IsCrystallineWeightsIn n (-(B' : ℤ) - ((B' : ℤ) + m)) ((B' : ℤ) + ((2 * m : ℕ) : ℤ) + ((B' : ℤ) + m)) k P σ) hz
    (seed_of ι False A wt J S E₀ R' π' hm hwt hF hJ (fun w hw => (hJl w hw).trans (localLevel_false_eq_integralGL m w).symm) hWt hAtt hirr
      hprin hfix hfrob)
    (fun a ha S' x P e σ hx hov he hσ hg => boxI_aut hC ι E₀ (2 * m) B' ((B' : ℤ) + m) (by omega) a ha S' x P e σ hx hov
      he hσ hg)

theorem dslgsofp_holds : CompatibilityInstanceOfShifting := by
  intro hD hB hG m A
  obtain ⟨B', hB'⟩ := hD m A
  refine ⟨(-(B' : ℤ) - ((B' : ℤ) + m)), ((B' : ℤ) + ((2 * m : ℕ) : ℤ) + ((B' : ℤ) + m)), by omega, ?_⟩
  intro L _ _ l _ ι wt J S E₀ R' π' hm hz hwt hF hJ hdeg hJl hWt hCsd hAtt hirr hprin hfix hfrob
  have hGF := (hG L m l ι E₀ S hm hF).2 hdeg
  exact degreeShifting_trace_of_charpoly (by omega) (hB' True L l ι wt J S E₀ R' π' (fun n k P σ => SemistableCompatibility.IsSemistableWeightsInRange n (-(B' : ℤ) - ((B' : ℤ) + m)) ((B' : ℤ) + ((2 * m : ℕ) : ℤ) + ((B' : ℤ) + m)) k P σ) hz
    (seed_of ι True A wt J S E₀ R' π' hm hwt hF hJ (fun w hw => (hJl w hw).trans (localLevel_true_eq_iwahori m w).symm) hWt hAtt hirr
      hprin hfix hfrob)
    (fun a ha S' x P e σ hx hov he hσ hg => boxS_aut hB ι E₀ (2 * m) B' ((B' : ℤ) + m) (by omega) hGF hdeg a ha S' x P e
      σ hx hov he hσ hg))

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
open NormFunctor (TaylorWilesLevelData LvJ levelAwayFromPrime levelArithmeticSubgroup arithmeticSubgroupEmbedding sphericalHeckeMultiset IxS TwOf placesOverSplitPrimes heckeComparisonPlaces₂ AnnihilatesLatticeCohomology IntegersModPrimePow LatOf IsHyperspecialOutsideLevel AdmissibleFieldData IsPrincipalCongruenceLevel IsHeckeEigenvalueOfRep TorsionRepOfLevel TorsionLocalCondition mkT incO elementarySymmetricValue Cmn)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section

theorem WeightedShifting.localBoxExists_holds : WeightedShifting.GEx := by
  intro L _ _ m l _ E J S E₀ q n Q Y hm _ _ hfld _ A B' ℓ S' cv hℓ hsp _ _ _ hcv _
  have hE : ∀ v, NormFunctor.CoefficientPolynomialSubring.InE E (cv v : Ol l) := fun v => (Subring.mem_inf.1 (hcv v)).1
  obtain ⟨t, htm, htv⟩ := NormFunctor.CoefficientPolynomialSubring.exists_of_mem (NormFunctor.GenericElementVariables.genAll_mem (m := m) (S := S') (ℓ := ℓ) (A := A) (B' := B')
    Y.w cv hE)
  have hrange : ↑t.vars ⊆ Set.range (Sum.inl : WeightedShifting.IxG m S' → WeightedShifting.TaylorWilesVariableIndexGL m q S') :=
    htv.trans (Set.image_subset_range _ _)
  obtain ⟨p, rfl⟩ := exists_rename_eq_of_vars_subset_range t _ Sum.inl_injective hrange
  obtain ⟨D, hD, r, ⟨g, rfl⟩, e⟩ := NormFunctor.ClearingDenominators.clear Y hm S' p
  refine ⟨g, rename Sum.inl p, ⟨D, hD⟩, 1, htm, fun z hz => ?_, ?_⟩
  · obtain ⟨z', hz', e'⟩ := htv hz
    cases Sum.inl_injective e'
    exact NormFunctor.CompletelySplitPlaces.splitE_of hfld.bl.1 hℓ hsp _ hz'
  · simpa using e.symm
end
end
section
open AdelicSymplecticBasics (Pl)

theorem WeightedShifting.pulll_holds : WeightedShifting.HeckePullbackFormalProperties := by
  intro L _ _ m l _ E J S E₀ q n Q Y hm hfd hg hf htw S₁
  exact ⟨fun I A _ x hu hk => NormFunctor.DegreeShiftingRanges.part_one Y E₀ S₁ I A x hu hk,
    fun t ht hw => NormFunctor.DegreeShiftingRanges.part_two Y S₁ t ht⟩
end
