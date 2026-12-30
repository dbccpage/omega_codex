import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Nonpolarised.SymmetricPowerTensor
import Gln.Functoriality.SmallRank.Statements.CMFields.EllipticCurveModularity
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.Main
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.TorsionFields
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N
namespace EllipticIrreducibleAutomorphy
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F

def EllipticCohomologyIrreducible₂ : Prop := ∀ (p : ℕ) [Fact p.Prime] (M : Fld) [NumberField M] (U : Set (Ideal Zb))
  (W : WeierstrassCurve Qb) e (ρ : Rep 2 ℤ_[p]), Fd M → IsInvariantPlaceSetAwayFromP p M U → U.Nonempty → CurveWithPrescribedPoles.IsCurveWithJPolesAt p M U W →
  EllipticTateModule.Tate M W e ρ → Irr (Gal M) (gen (EllipticTateModule.du ρ))

theorem eAut_of (hV : ModularityOverCMFields.Main) (hB : EllipticTateModule.T.MinimalModelComparison) (hX : EllipticTateModule.T.TateModuleExistence) (hT : EllipticTateModule.T.TateModuleGoodReduction) (hG : EllipticTateModule.T.GoodReductionBasics) (hL : RegularReciprocity.W0.Laws)
    (hC : RegularReciprocity.W0.Cusp) (hM : RegularReciprocity.W0.GaloisRepOfForms False) (hBG : BrG) (hBA : AutomorphicNotionsComparison) (hI : EllipticCohomologyIrreducible₂) : CurveWithPrescribedPoles.EllipticModularitySphericalOverP := by
  intro p _ ι M _ U W e ρ hFd hU hne hW hρ
  have hIr := hI p M U W e ρ hFd hU hne hW hρ
  obtain ⟨⟨_, hcm⟩, -⟩ := (hBG p 2 M hW.ovr.fd).2.2.1 hFd
  have : IsCMField M := hcm
  have hc : RegularReciprocity.St.IsTotallyRealOrCM M := Or.inr hcm
  have hN : RegularReciprocity.Nice M := ⟨inferInstance, hc⟩
  have : (DualTateModuleCharpoly.curveCondition hW.ovr).IsElliptic := ⟨isUnit_iff_ne_zero.2 (DualTateModuleCharpoly.crv_discriminant_ne_zero hW.ovr)⟩
  obtain ⟨hrep, hunr⟩ := DualTateModuleGoodPlaces.isRep_and_unramified_ae_dual_tateModule hX hT hG hW.ovr hρ
  obtain ⟨hmod, -⟩ := hV M (DualTateModuleCharpoly.curveCondition hW.ovr)
  rcases hmod with ⟨f, hn, hinf, hsat⟩ | ⟨f, f', hn, hn', hinf, hsat⟩
  · obtain ⟨π0, hrk, hsp, hin⟩ := hL.down M f.n f.φ hc f.pos f.cusp
    rw [hn] at hrk
    have hgood : ∀ (P : Ideal Zb) (a : ℤ), P.IsMaximal → EllipticTateModule.GoodAt M W P a → ∃ α β : ℂ, RegularReciprocity.W0.sph π0 P ∧
        RegularReciprocity.W0.sat π0 P = {α, β} ∧ α * β = 1 ∧ ((Real.sqrt (EllipticTateModule.normOfPlaceUnder M P) : ℝ) : ℂ) * (α + β) = a := by
      intro P a hP ha
      obtain ⟨g, ea, eq⟩ := DualTateModuleGoodPlaces.goodAt_trace_and_residueCard_eq hB hG hW.ovr P hP a ha
      obtain ⟨α, β, hs, ab, tr⟩ := hsat _ g
      obtain ⟨h1, h2⟩ := hsp P _ _ hP rfl hs
      refine ⟨α, β, h1, h2, ab, ?_⟩
      rw [eq, ← ea]; exact tr
    have hmt : RegularReciprocity.World.FrobeniusSatakeMatch ι ({π0} : RegularReciprocity.W0.I M) 1 (gen (EllipticTateModule.du ρ)) :=
      DualTateModuleGoodPlaces.matches_dual_tateModule_of_satakePairs ι _ hX hT hG hW.ovr hρ (fun P a hP _ ha => by
        obtain ⟨α, β, -, h2, ab, tr⟩ := hgood P a hP ha
        exact ⟨α, β, by simp [RegularReciprocity.World.satI, h2], ab, tr⟩)
    obtain ⟨π, hn2, u, hπ⟩ := (hBA hL p 2 ι M hN).1 π0 hrk
    obtain ⟨-, hsph, hinf2, -, hatt⟩ := (hBA hL p 2 ι M hN).2 π hn2 u
    refine ⟨π, ⟨u, False.elim, (hatt 1 (EllipticTateModule.du ρ)).2 ⟨hrep, hunr, by rw [← hπ]; exact hmt⟩,
      fun _ => ⟨by simp, by simp⟩, fun j => ?_⟩, fun P hP hpP => ?_⟩
    · rw [hinf2, ← hπ, hin (ι.toRingHom.comp j) _ (hinf _)]
      simp; norm_num
    · rw [hsph, ← hπ]
      obtain ⟨a, ha⟩ := hW.ord P hP hpP
      obtain ⟨α, β, h1, -⟩ := hgood P a hP ha
      exact h1
  · exfalso
    obtain ⟨χ, -, hs1, hi1⟩ := hL.down M f.n f.φ hc f.pos f.cusp
    obtain ⟨χ', -, hs2, hi2⟩ := hL.down M f'.n f'.φ hc f'.pos f'.cusp
    have hinfA : ∀ j, RegularReciprocity.World.isobaricInfinityType ({χ, χ'} : RegularReciprocity.W0.I M) j = {1 / 2, -1 / 2} := by
      intro j
      obtain ⟨s, t, h1, h2, h3⟩ := hinf (j.comp (algebraMap M Qb))
      rw [← h3]
      simp [RegularReciprocity.World.isobaricInfinityType, hi1 _ _ h1, hi2 _ _ h2]
    have hAlg : RegularReciprocity.World.Alg ({χ, χ'} : RegularReciprocity.W0.I M) 1 := by
      intro j z hz
      rw [hinfA] at hz
      simp at hz
      rcases hz with rfl | rfl
      · exact ⟨0, by norm_num⟩
      · exact ⟨1, by norm_num⟩
    have hReg : RegularReciprocity.World.Reg ({χ, χ'} : RegularReciprocity.W0.I M) := by
      intro j; rw [hinfA]; simp; norm_num
    have hmt : RegularReciprocity.World.FrobeniusSatakeMatch ι ({χ, χ'} : RegularReciprocity.W0.I M) 1 (gen (EllipticTateModule.du ρ)) :=
      DualTateModuleGoodPlaces.matches_dual_tateModule_of_satakePairs ι _ hX hT hG hW.ovr hρ (fun P a hP _ ha => by
        obtain ⟨g, ea, eq⟩ := DualTateModuleGoodPlaces.goodAt_trace_and_residueCard_eq hB hG hW.ovr P hP a ha
        obtain ⟨α, β, h1, h2, ab, tr⟩ := hsat _ g
        refine ⟨α, β, ?_, ab, by rw [eq, ← ea]; exact tr⟩
        simp [RegularReciprocity.World.satI, (hs1 P _ _ hP rfl h1).2, (hs2 P _ _ hP rfl h2).2])
    have hb := (hBG p 2 M hW.ovr.fd).1 (EllipticTateModule.du ρ)
    obtain ⟨π, hπ⟩ := (hC p ι False hM M {χ, χ'} 1 hN hAlg hReg (fun h => h.elim)).2 2 (gen (EllipticTateModule.du ρ)) two_pos
      (hb.1.1 hrep) (hb.2.1.1 hunr) (hb.2.2.1.1 hIr) hmt
    have := congrArg Multiset.card hπ
    simp at this

end EllipticIrreducibleAutomorphy
end DeRhamReciprocity.N
end
end
section

open scoped Classical

namespace DeRhamReciprocity.N
namespace EllipticAutomorphyAssembly
open DeRhamReciprocity.F

theorem eAut_holds (hV : ModularityOverCMFields.Main) (hL : RegularReciprocity.W0.Laws) (hC : RegularReciprocity.W0.Cusp) (hM : RegularReciprocity.W0.GaloisRepOfForms False) (hBG : BrG) (hBA : AutomorphicNotionsComparison)
    (hI : EllipticIrreducibleAutomorphy.EllipticCohomologyIrreducible₂) : CurveWithPrescribedPoles.EllipticModularitySphericalOverP :=
  EllipticIrreducibleAutomorphy.eAut_of hV EllipticTateModule.br EllipticTateModule.L.existenceProperty EllipticTateModule.L.tateModuleGoodReduction₂ EllipticTateModule.L.goodReductionBasics₂ hL hC hM hBG hBA hI

theorem existsEllipticBlockOverCMField_of_modularity (hV : ModularityOverCMFields.Main) (hL : RegularReciprocity.W0.Laws) (hC : RegularReciprocity.W0.Cusp) (hM : RegularReciprocity.W0.GaloisRepOfForms False) (hBG : BrG)
    (hBA : AutomorphicNotionsComparison) (hCr : CurveWithPrescribedPoles.ExistsCurveWithJPoles) (hB : CurveWithPrescribedPoles.EllipticBigImage₂) (hN : CurveWithPrescribedPoles.ENz) (hP : CurveWithPrescribedPoles.EllipticPurityWeightOne) (hR : CurveWithPrescribedPoles.EllipticCrystallineOverP)
    (hI : EllipticIrreducibleAutomorphy.EllipticCohomologyIrreducible₂) : ExistsEllipticBlockOverCMField :=
  CurveWithPrescribedPoles.existsEllipticBlockOverCMField_of EllipticTateModule.L.existenceProperty hCr (eAut_holds hV hL hC hM hBG hBA hI) hB hN hP hR

end EllipticAutomorphyAssembly
end DeRhamReciprocity.N

end
