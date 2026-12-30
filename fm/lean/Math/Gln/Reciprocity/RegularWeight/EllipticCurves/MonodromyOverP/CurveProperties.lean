import Gln.Reciprocity.RegularWeight.EllipticCurves.MonodromyOverP.Statements
import Gln.Reciprocity.RegularWeight.EllipticCurves.CMBase.FrobeniusPurity
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CrystallinePotentialAutomorphy.StrongIrreducibility
import Gln.Reciprocity.RegularWeight.EllipticCurves.CMBase.Automorphy
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Nonpolarised.ModularityTheorems
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Transfer.SymmetricPowerStatements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Transfer.ConjugateSelfDuality

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace SemistableCompatibility.I
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.N DeRhamReciprocity.F DeRhamReciprocity.N.TateModuleNonzeroMonodromy DeRhamReciprocity.N.EllipticBigImage DeRhamReciprocity.N.EllipticFrobeniusPurity

theorem curveMonodromyAwayFromP_holds : T.CurveMonodromyAwayFromP := by
  intro p _ M _ U W e ρ _ _ hW hρ P hP hp
  constructor
  · intro hN
    by_contra hU
    exact not_nz TotallyRealModularity.potentiallyGoodReduction_holds EllipticTateModule.L.tateModuleGoodReduction₂ hW.ovr hρ hP hp (by_contra fun t => hU ((hW.mul P hP).1 t)) hN
  · intro hU
    exact nz_of_mul TotallyRealModularity.mulZ hW.ovr hρ hP hp fun t => ((hW.mul P hP).2 hU) t

theorem ellipticPureOffP_of : T.EllipticPureOffP := by
  intro p _ ι M _ U W e ρ _ _ hW hρ P hP hp
  have fL : FrL := fun _ _ _ hk hP h => LocalLiftingRing.B.frob_loc hk hP h
  have eF : EzF := fun p _ _ _ _ hk hP hp h => TotallyRealModularity.ResidualImagePowerSums.ez_eq_qP_of_isFrob (l := p) hk hP hp h
  by_cases hj : TotallyRealModularity.IsJIntegralAt W P
  · obtain ⟨K, hMK, hK, a, ha⟩ := exists_goodAt_of_jInvariant_integral TotallyRealModularity.potentiallyGoodReduction_holds hW.ovr hP hj
    refine ⟨K, hMK, hK, fun φ hφ α hα => ⟨0, by norm_num, ?_, fun _ => rfl⟩⟩
    rw [norm_sq_frobenius_eigenvalue_of_good_reduction EllipticTateModule.L.tateModuleGoodReduction₂ EllipticTateModule.L.goodReductionBasics₂ ι (curve_definedOver_mono hW.ovr hMK hK) (tate_mono hρ hMK) hP hp ha φ hφ α hα, residueCard_agree]
    norm_num
    rw [Real.rpow_neg_one]
  · have hnz := nz_of_mul TotallyRealModularity.mulZ hW.ovr hρ hP hp hj
    obtain ⟨N, hMN, hN, hr⟩ := frobenius_eigenvalue_eq_one_or_inv_qP TotallyRealModularity.mulZ fL eF ι hW.ovr hρ hP hp hj
    refine ⟨N, hMN, hN, fun φ hφ α hα => ?_⟩
    rw [residueCard_agree]
    rcases hr φ hφ α hα with t | t
    · refine ⟨1, by norm_num, ?_, fun hn => absurd hnz hn⟩
      rw [t]; norm_num
    · refine ⟨-1, by norm_num, ?_, fun hn => absurd hnz hn⟩
      have t2 := congrArg (fun z : ℂ => ‖z‖) t
      simp only [norm_mul, Complex.norm_natCast, norm_one] at t2
      have hq : ((EllipticTateModule.normOfPlaceUnder N P : ℕ) : ℝ) ≠ 0 := fun h0 => by rw [h0, zero_mul] at t2; exact zero_ne_one t2
      rw [eq_inv_of_mul_eq_one_right t2]
      norm_num

namespace EllipticCurveProperties
def CurveStrongIrreducibility : Prop := ∀ (p : ℕ) [Fact p.Prime] (M : Fld) [NumberField M] (U : Set (Ideal Zb))
  (W : WeierstrassCurve Qb) e (ρ : Rep 2 ℤ_[p]), Fd M → IsStableFinitePlaceSet M U → (∃ P ∈ U, (p : Zb) ∉ P) → IsMultiplicativeOrdinaryCurve p M U W →
  EllipticTateModule.Tate M W e ρ → StrIrr M (EllipticTateModule.du ρ)
end EllipticCurveProperties

theorem curveBigImage_of_strongIrreducibility (hI : EllipticCurveProperties.CurveStrongIrreducibility) : T.CurveBigImage := by
  intro p _ M _ U W e ρ hM hU hne hW hρ
  have ovr := hW.ovr
  have := ovr.fd
  obtain ⟨hfd, hgo, -⟩ := (EllipticTateModule.L.existenceProperty M W ovr).2.2.2.1 (p ^ 1) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  obtain ⟨-, hrep, htf, -⟩ := ((EllipticTateModule.L.existenceProperty M W ovr).2.2.2.2 p).2 e ρ hρ
  obtain ⟨P, hPU, hp⟩ := hne
  have hP := hU.max P hPU
  have eI : EzI := fun p _ _ hP hp _ hg => TotallyRealModularity.FrobeniusRootsBaseChange.cyclotomicCharacter_inertia_eq_one (l := p) hP hp hg
  refine ⟨le_rfl, EllipticTateModule.tf M W (p ^ 1), hgo.1, hfd, ?_, ?_⟩
  · exact AdjointUnipotentIrreducibility.adjointUnipotentIrreducible_holds p _ _ (gen_hom hrep.1 hgo.1) (hI p M U W e ρ hM hU ⟨P, hPU, hp⟩ hW hρ _ hgo.1 hfd)
      (uni TotallyRealModularity.mulZ eI ovr hρ hP hp (fun t => ((hW.mul P hP).2 hPU) t) _ hgo.1 hfd)
  · intro g hg
    refine ⟨1, ?_⟩
    rw [reduction_dual_eq_one ((htf 1 g (gal_anti hgo.1 hg)).1 hg), Units.val_one, Matrix.charpoly_one, map_one]
    simp

open AutomorphicRepresentationsGL (Cusp) in
theorem curveModularity_of_strongIrreducibility (hL : RegularReciprocity.W0.Laws) (hC : RegularReciprocity.W0.Cusp) (hM : RegularReciprocity.W0.GaloisRepOfForms False) (hI : EllipticCurveProperties.CurveStrongIrreducibility) : T.CurveModularitySphericalOverP := by
  intro p _ ι M _ U W e ρ hFd hU hne hW hρ
  have hIr : Irr (Gal M) (gen (EllipticTateModule.du ρ)) := hI p M U W e ρ hFd hU hne hW hρ M le_rfl hW.ovr.fd
  have hBG := galoisNotionsComparison_holds
  have hBA := automorphicNotionsComparison_holds
  have hB := EllipticTateModule.br
  have hX := EllipticTateModule.L.existenceProperty
  have hT := EllipticTateModule.L.tateModuleGoodReduction₂
  have hG := EllipticTateModule.L.goodReductionBasics₂
  obtain ⟨⟨_, hcm⟩, -⟩ := (hBG p 2 M hW.ovr.fd).2.2.1 hFd
  have : IsCMField M := hcm
  have hc : RegularReciprocity.St.IsTotallyRealOrCM M := Or.inr hcm
  have hN : RegularReciprocity.Nice M := ⟨inferInstance, hc⟩
  have : (DualTateModuleCharpoly.curveCondition hW.ovr).IsElliptic := ⟨isUnit_iff_ne_zero.2 (DualTateModuleCharpoly.crv_discriminant_ne_zero hW.ovr)⟩
  obtain ⟨hrep, hunr⟩ := DualTateModuleGoodPlaces.isRep_and_unramified_ae_dual_tateModule hX hT hG hW.ovr hρ
  obtain ⟨hmod, -⟩ := CrystallinePotDiagonalizableInputs.vaMain M (DualTateModuleCharpoly.curveCondition hW.ovr)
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
      fun _ => ⟨by simp, by simp⟩, fun j => ?_⟩, fun P hP hpP hPU => ?_⟩
    · rw [hinf2, ← hπ, hin (ι.toRingHom.comp j) _ (hinf _)]
      simp; norm_num
    · rw [hsph, ← hπ]
      obtain ⟨a, ha, -⟩ := hW.ord P hP hpP hPU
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

end SemistableCompatibility.I
