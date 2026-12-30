import Gln.Reciprocity.RegularWeight.AutomorphicForms.Transfer.SymmetricPowerStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.NonSolubleDescent.ProductFunctionOperator
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.SatakeFrobeniusTraces
import Gln.Functoriality.SmallRank.AutomorphicForms.ArthurClozel.StrongLifting
import Gln.Functoriality.SmallRank.LFunctions.AutomorphicLFunctions.AlgebraicProperties
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.Main
section

open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false

noncomputable section
namespace DeRhamReciprocity.F.ConjugateSelfDualIffPolarised
variable {n : ℕ} {K : Fld} [NumberField K]

theorem ofUnitaryCuspForm_inj {π π' : Cusp K (Fin n)} (hn : 0 < n) (u : π.Unitary) (u' : π'.Unitary)
    (h : RegularReciprocity.ofUnitaryCuspForm π hn u = RegularReciprocity.ofUnitaryCuspForm π' hn u') : π = π' := by
  unfold RegularReciprocity.ofUnitaryCuspForm at h
  cases h
  rfl

theorem sat_pt (π : Cusp K (Fin n)) (hn : 0 < n) (u : π.Unitary) (P : Ideal Zb) (hP : P.IsMaximal) :
    RegularReciprocity.World.satI (W := RegularReciprocity.W0) {RegularReciprocity.ofUnitaryCuspForm π hn u} P = AutomorphicTensorProduct.sat (π.loc (PolarisedDeformation.mm2.pv K P hP)) :=
  FormConversionSatake.sat_ofUnitaryCuspForm π hn u P hP

theorem eventually_cofinite_conjPlace [IsCMField K] {Q : AutomorphicTensorProduct.Pl K → Prop} (h : ∀ᶠ v in cofinite, Q v) :
    ∀ᶠ v in cofinite, Q (AutomorphicTensorProduct.cv v) := by
  have inj : Function.Injective (AutomorphicTensorProduct.cv (k := K)) := fun a b e => by rw [← AutomorphicTensorProduct.conjPlace_conjPlace₂ a, e, AutomorphicTensorProduct.conjPlace_conjPlace₂]
  rw [Filter.eventually_cofinite] at h ⊢
  exact Set.Finite.preimage inj.injOn h

theorem eventually_satake_conj_eq (I : AutomorphicTensorProduct.In) [IsCMField K] (π : Cusp K (Fin n)) (hn : 0 < n) :
    ∀ᶠ v in cofinite, AutomorphicTensorProduct.sat ((π.cj (AutomorphicRepresentationsGL.cc0 K)).loc v) = AutomorphicTensorProduct.sat (π.loc (AutomorphicTensorProduct.cv v)) := by
  have h := NonSolubleDescent.SatakeConjugation.sat_cj' I (AutomorphicRepresentationsGL.cc0 K) (AutomorphicTensorProduct.cf π hn)
  filter_upwards [eventually_cofinite_conjPlace h] with v hv
  rw [ComplexConjugationPlaces.placeMap_complexConj_eq_conjPlace, AutomorphicTensorProduct.conjPlace_conjPlace₂] at hv
  exact hv

theorem pol_of (I : AutomorphicTensorProduct.In) [IsCMField K] (hF : PolarisedDeformation.Fd K) (π : Cusp K (Fin n)) (hn : 0 < n) (u : π.Unitary)
    (h : π.cj (AutomorphicRepresentationsGL.cc0 K) = π.dual) : RegularReciprocity.World.IsConjugateSelfDualTwist (W := RegularReciprocity.W0) {RegularReciprocity.ofUnitaryCuspForm π hn u} 1 := by
  intro c hc
  have e : ∀ᶠ v in cofinite, AutomorphicTensorProduct.sat (π.loc (AutomorphicTensorProduct.cv v)) = (AutomorphicTensorProduct.sat (π.loc v)).map (·⁻¹) := by
    filter_upwards [eventually_satake_conj_eq I π hn, NonSolubleDescent.SatakeConjugation.sat_dual' I π hn] with v a b
    rw [← a, h, b]
  obtain ⟨B, hB⟩ := LocalLanglandsCorrespondence.pg.off_of_ev e
  refine ⟨B, fun P hP o f _ => ?_⟩
  rw [sat_pt π hn u (c • P) (WeilDeligneTheory.max_smul c hP), sat_pt π hn u P hP, ← ComplexConjugationPlaces.conjPlace_place_eq hF hc P hP, hB P hP o]
  simp

theorem conjSelfDual_of_polarised₃ (I : AutomorphicTensorProduct.In) [IsCMField K] (hF : PolarisedDeformation.Fd K) (hsmo : RegularReciprocity.World.StrongMultiplicityOneLaw RegularReciprocity.W0) (hN : RegularReciprocity.Nice K) (π : Cusp K (Fin n))
    (hn : 0 < n) (u : π.Unitary) (h : RegularReciprocity.World.IsConjugateSelfDualTwist (W := RegularReciprocity.W0) {RegularReciprocity.ofUnitaryCuspForm π hn u} 1) :
    π.cj (AutomorphicRepresentationsGL.cc0 K) = π.dual := by
  let φ : Qb →+* ℂ := (IsAlgClosed.lift : Qb →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨c, hc⟩ := CharactersWithLocalConditions.exists_conj φ
  have hcc : RegularReciprocity.St.IsComplexConjugationElement c := ⟨φ, hc⟩
  obtain ⟨B, hB⟩ := h c hcc
  have e : ∀ᶠ v in cofinite, AutomorphicTensorProduct.sat (π.loc (AutomorphicTensorProduct.cv v)) = (AutomorphicTensorProduct.sat (π.loc v)).map (·⁻¹) := by
    refine LocalLanglandsCorrespondence.pg.ev_of_off (B := B) fun P hP o => ?_
    have := hP
    obtain ⟨f, hf⟩ := CharactersWithLocalConditions.exists_frob K P
    have := hB P hP o f hf
    beta_reduce at this
    rw [sat_pt π hn u (c • P) (WeilDeligneTheory.max_smul c hP), sat_pt π hn u P hP, ← ComplexConjugationPlaces.conjPlace_place_eq hF hcc P hP] at this
    rw [this]
    simp
  have e2 : ∀ᶠ v in cofinite, AutomorphicTensorProduct.sat ((π.cj (AutomorphicRepresentationsGL.cc0 K)).loc v) = AutomorphicTensorProduct.sat (π.dual.loc v) := by
    filter_upwards [eventually_satake_conj_eq I π hn, NonSolubleDescent.SatakeConjugation.sat_dual' I π hn, e] with v a b d
    rw [a, b, d]
  obtain ⟨B2, hB2⟩ := LocalLanglandsCorrespondence.pg.off_of_ev e2
  have := hsmo K hN {RegularReciprocity.ofUnitaryCuspForm _ hn (AutomorphicRepresentationsGL.ArthurClozelStrongLifting.unitary_cj_of_unitary u (AutomorphicRepresentationsGL.cc0 K))} {RegularReciprocity.ofUnitaryCuspForm _ hn u.dual} ⟨B2, fun P hP o => by
    beta_reduce
    rw [sat_pt _ hn _ P hP, sat_pt _ hn _ P hP]; exact hB2 P hP o⟩
  exact ofUnitaryCuspForm_inj hn _ _ (Multiset.singleton_inj.1 this)

theorem conjugateSelfDual_iff_polarized (I : AutomorphicTensorProduct.In) (hF : PolarisedDeformation.Fd K) (hN : RegularReciprocity.Nice K) (hsmo : RegularReciprocity.World.StrongMultiplicityOneLaw RegularReciprocity.W0) (π : Cusp K (Fin n)) (hn : 0 < n)
    (u : π.Unitary) : PolarisedDeformation.IsUnitaryConjSelfDual π ↔ RegularReciprocity.World.IsConjugateSelfDualTwist (W := RegularReciprocity.W0) {RegularReciprocity.ofUnitaryCuspForm π hn u} 1 := by
  have := ComplexConjugationPlaces.cmf hF hN
  constructor
  · rintro ⟨-, _, h⟩
    exact pol_of I hF π hn u h
  · intro h
    exact ⟨u, inferInstance, conjSelfDual_of_polarised₃ I hF hsmo hN π hn u h⟩

end DeRhamReciprocity.F.ConjugateSelfDualIffPolarised
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField

noncomputable section
namespace DeRhamReciprocity.F

theorem automorphicNotionsComparison_holds : AutomorphicNotionsComparison := by
  intro hL p n _ ι K _ hN
  refine ⟨fun s hs => FormConversionRank.ofUnitaryCuspForm_surj s hs, fun π hn u => ⟨rfl, fun P => FormConversionRank.sph_iff π hn u P,
    fun φ => FormConversionRank.inf_eq π hn u φ, fun hF => ConjugateSelfDualIffPolarised.conjugateSelfDual_iff_polarized CyclicBaseChange.Top.inn hF hN hL.smo π hn u,
    fun e r => FormConversionSatake.attached_iff_isRep_unramified_matches hL.bas hN π hn u ι e r⟩⟩

end DeRhamReciprocity.F

end
end
